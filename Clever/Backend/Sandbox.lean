import Clever.Backend.C
import Clever.Core.Caps

/-!
# Clever.Backend.Sandbox — the kernel enforces `main`'s capabilities (`--sandbox`)

Clever already decides by typing which capabilities a program can use (SPEC-v3 §4.4, §4.5):
code that is not passed `Fs` performs no file operation, transitively. `main(io: Io)` receives
every standard capability, but the members it can reach are known statically: every host
call of a capability member is a call of its runtime symbol (`clever_fs_*`, `clever_net_*`,
...) in the program's Flow code, and code that no path from `main` reaches is not in the
build (`Backend.C.dropUnreachable`). So the set of capabilities the build *can exercise* is
the set of classes whose symbols occur in it (`capsOf`), and the kernel may deny the rest.

`clever c F --exe --sandbox` (and `clever build --sandbox`, or `sandbox = true` in a
`[[bin]]`) prints `clv_install_sandbox()` into the executable and calls it first in `main`,
before any Clever code runs. It is fail-closed: if the kernel sandbox cannot be installed the
process prints why and exits with status 70.

* **macOS** (`__APPLE__`): a Seatbelt profile, applied with `sandbox_init(profile, 0, &err)`:
  `(deny default)`; with `Fs`, read and write under the real path of the run's `Fs` root
  (`$CLEVER_ROOT`, default `.`: the directory `runtime/clever_io.c` confines `Fs` to), whose
  descriptor the runtime opens before `sandbox_init` (as Landlock is given a descriptor), so a
  root reached through a symlink (`/tmp`, `$TMPDIR`) works; with
  `Net`, `network*` and what name resolution reads. Nothing else: no other file, no
  `process-fork` or `process-exec` (Clever has no capability that starts a process), no
  `network*` without `Net`. Measured on macOS 27.3 (tests/sandbox/run.sh): `open` outside the
  root, `bind`, `connect` and `sendto` without `Net`, and `fork` fail with `EPERM`. Seatbelt
  does not mediate `socket()` itself for `AF_INET`: the call returns a descriptor that cannot
  be bound, connected or sent from.
* **Linux** (`__linux__`): Landlock (every file access right of the running ABI handled; with
  `Fs` allowed beneath the root, and read access to the resolver's files with `Net`; without
  `Net` on ABI ≥ 4 TCP bind and connect handled and so denied), `PR_SET_NO_NEW_PRIVS`, and a
  seccomp-bpf filter: `execve`/`execveat`, `fork`/`vfork` and a `clone` without
  `CLONE_THREAD` fail with `EPERM` (`clone3` with `ENOSYS`, so the C library falls back to
  `clone` for threads), and without `Net` `socket` of anything but `AF_UNIX` fails with `EPERM`.
  Landlock unavailable (a kernel before 5.13, or disabled) is a failure, not a warning.
* elsewhere: the build runs only to say that there is no kernel sandbox, and exits 70.

`@sandbox(read = ["/etc", "/proc"])` (issue #57) adds read-only paths: beneath each, reading
(macOS `file-read*`, for the path as written and for its real path, since Seatbelt matches
resolved paths and `/etc` is `/private/etc`; Linux Landlock `READ_FILE`, and `READ_DIR` on a
directory) and nothing else, no write, create, remove, truncate or rename. A path that does
not exist where the program runs (`/proc` on macOS) allows nothing. Writing stays confined to
the `Fs` root, so a `read` path inside the root cannot be read-only (Landlock rights only add
up, and one rule serves both kernels): the executable exits 70 then, as it does for
`CLEVER_ROOT=/`. A root inside a `read` path (`read = ["/"]`) is fine: the root stays
writable, the rest read-only. Like `connect` and `listen`, the key belongs to the program's
`@sandbox`, which always installs the sandbox; a key left out allows nothing (no TCP with
`@sandbox(read = [..])` alone).

`Clock`, `Rng` (`arc4random_buf` / `getentropy`, no file), `In`, `Out` (the inherited standard
descriptors) and the arguments and environment need no permission and get none.
-/

namespace Clever.Backend.Sandbox

open Clever.Flow

/-- The standard capabilities a build can exercise. -/
structure Caps where
  fs : Bool := false
  net : Bool := false
  rng : Bool := false
  inp : Bool := false
  clock : Bool := false
  jit : Bool := false
  deriving Repr, BEq, Inhabited

def Caps.names (c : Caps) : List String :=
  (if c.fs then ["Fs"] else []) ++ (if c.net then ["Net"] else []) ++
  (if c.rng then ["Rng"] else []) ++ (if c.inp then ["In"] else []) ++
  (if c.clock then ["Clock"] else []) ++ (if c.jit then ["Jit"] else []) ++ ["Out"]

/-- The host symbols a call reaches in the build (the extern calls of every function that
remains after `dropUnreachable`), grouped into capability classes. -/
def capsOf (m : Module) : Caps := Id.run do
  let live := Backend.C.dropUnreachable m
  let names := (Backend.C.flatInsts (live.funcs.flatMap (·.body))).filterMap fun
    | .call .extern _ n _ => some n
    | _ => none
  let mut c : Caps := {}
  for n in names do
    if n.startsWith "clever_fs_" then c := { c with fs := true }
    else if n.startsWith "clever_net_" then c := { c with net := true }
    else if n.startsWith "clever_io_random" then c := { c with rng := true }
    else if n.startsWith "clever_io_read" then c := { c with inp := true }
    else if n.startsWith "clever_io_clock" || n.startsWith "clever_io_wall" then c := { c with clock := true }
    else if n.startsWith "clever_jit_" then c := { c with jit := true }
  return c

/-- Check authority before dead code elimination. World substitution has already
replaced the Jit parameter by its model, even if the program never uses it. -/
def checkEntry (core : Core.Program) (main : Core.Func) : Except String Unit := do
  if Core.Caps.receivesWorld core main "Jit" then
    throw "--sandbox: main cannot receive Jit, even when unused (native code bypasses the sandbox)"

/-- The paths of `@sandbox(read = [..])`. -/
def readPaths (net : Option Core.NetPolicy) : List String := (net.map (·.read)).getD []

/-- The Seatbelt profile as `clv_install_sandbox` builds it, with `ROOT` standing for the real
path of the `Fs` root (`--print-sandbox`, the trust report). -/
def seatbeltProfile (c : Caps) (net : Option Core.NetPolicy := none) : String :=
  "(version 1)\n(deny default)\n" ++
  "(allow sysctl-read (sysctl-name \"hw.optional.arm.FEAT_DIT\"))\n" ++
  "(deny dynamic-code-generation)\n" ++
  String.join ((readPaths net).map fun p => readRule p ++ "\n") ++
  (if c.fs then "(allow file-read* file-write* (subpath \"ROOT\"))\n" else "") ++
  (if c.net then (netRulesFor net).replace ")(" ")\n(" ++ "\n" else "")
where
  /-- `@sandbox(read = [..])`: reading beneath `p`, no `file-write*` (the executable adds the
  real path too when `p` is reached through a symlink, as `/etc` is on macOS). -/
  readRule (p : String) : String := s!"(allow file-read* (subpath \"{p}\"))"
  /-- `Net` with no `@sandbox`: all of the network. -/
  netRules : String := "(allow network*)(allow system-socket)" ++ dnsRules
  /-- `Net` with `@sandbox(connect = [..], listen = [..])`: TCP to and on those ports only. -/
  netRulesFor : Option Core.NetPolicy → String
    | none => netRules
    | some p => "(allow system-socket)" ++
        String.join (p.connect.map fun n => s!"(allow network-outbound (remote tcp \"*:{n}\"))") ++
        String.join (p.listen.map fun n =>
          s!"(allow network-bind (local tcp \"*:{n}\"))(allow network-inbound (local tcp \"*:{n}\"))") ++
        dnsRules
  /-- What name resolution needs: mDNSResponder (the system resolver) and its files. -/
  dnsRules : String :=
    "(allow mach-lookup (global-name \"com.apple.dnssd.service\"))" ++
    -- the resolver reaches /var/run/mDNSResponder and /etc/hosts through the /var and /etc
    -- symlinks: without their metadata getaddrinfo fails (EPERM) and only numeric hosts work
    "(allow file-read-metadata (literal \"/var\") (literal \"/etc\"))" ++
    "(allow network-outbound (literal \"/private/var/run/mDNSResponder\"))" ++
    "(allow file-read* (literal \"/private/etc/hosts\") (literal \"/private/etc/services\") " ++
    "(literal \"/private/etc/resolv.conf\") (literal \"/private/var/run/resolv.conf\"))"

/-- The Seatbelt profile for `cleverlibc` (`sysio_sandbox` of its Darwin module): the text
before and after the real path of the `Fs` root, which the executable asks the kernel for when
it starts. Without `Fs` the first part is all of it. -/
def seatbeltParts (c : Caps) : String × String :=
  let flat := (seatbeltProfile c).replace "\n" ""
  match flat.splitOn "ROOT" with
  | [a, b] => (a, b)
  | _ => (flat, "")

#guard (seatbeltParts { net := true }).2 == ""
#guard let (a, b) := seatbeltParts { fs := true, net := true }
  a.endsWith "(allow file-read* file-write* (subpath \"" && b.startsWith "\"))(allow network*)" &&
    a.utf8ByteSize + b.utf8ByteSize + 1024 < 16384

/-- A C string literal of `s` (the profile rules contain only `"` and printable ASCII). -/
def cStr (s : String) : String := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

/-- A C initializer of strings, ended by a null pointer. -/
def strList (ss : List String) : String := ", ".intercalate (ss.map cStr ++ ["0"])

/-- A C initializer of TCP ports, ended by 0. -/
def portList (ns : List Nat) : String := ", ".intercalate (ns.map toString ++ ["0"])

/-- The C of `clv_install_sandbox()` for the capabilities `c` (module doc). -/
def installLines (c : Caps) (net : Option Core.NetPolicy := none) : List String := [
  "",
  s!"/* clever --sandbox: the kernel enforces the capabilities this build can exercise: {", ".intercalate c.names}",
  "   (Clever/Backend/Sandbox.lean). Fail-closed: no sandbox, no run (exit 70). */",
  "#include <errno.h>",
  "#include <limits.h>",
  "#include <stdio.h>",
  "#include <stdlib.h>",
  "#include <string.h>",
  "#include <unistd.h>",
  s!"#define CLV_SB_FS {if c.fs then 1 else 0}",
  s!"#define CLV_SB_NET {if c.net then 1 else 0}",
  s!"#define CLV_SB_PORTS {if c.net && net.isSome then 1 else 0}",
  s!"#define CLV_SB_READ {if (readPaths net).isEmpty then 0 else 1}",
  "#if CLV_SB_READ",
  s!"static const char *const clv_sb_read_paths[] = \{{strList (readPaths net)}};",
  "#endif",
  "static __attribute__((noreturn, cold, unused)) void clv_sandbox_fail(const char *what, const char *why) {",
  "  fprintf(stderr, \"clever: --sandbox: %s%s%s; not running without the kernel sandbox\\n\", what, why ? \": \" : \"\", why ? why : \"\");",
  "  fflush(stderr);",
  "  _exit(70);",
  "}",
  "#if CLV_SB_READ && CLV_SB_FS",
  "/* @sandbox(read = [..]) beneath the Fs root, which is writable, cannot be read-only (Landlock",
  "   rights add up; one rule for both kernels): no run. `real` is the read path's real path. */",
  "static void clv_sb_read_outside_root(const char *real) {",
  "  const char *r = getenv(\"CLEVER_ROOT\");",
  "  if (!r || !*r) r = \".\";",
  "  char root[PATH_MAX];",
  "  if (!realpath(r, root)) clv_sandbox_fail(\"cannot resolve the Fs root\", r);",
  "  size_t n = strlen(root);",
  "  if (strcmp(root, \"/\") == 0 || (strncmp(real, root, n) == 0 && (real[n] == 0 || real[n] == '/')))",
  "    clv_sandbox_fail(\"a read-only path of @sandbox(read = [..]) is inside the writable Fs root ($CLEVER_ROOT)\", real);",
  "}",
  "#endif",
  "#if defined(__APPLE__)",
  "extern int sandbox_init(const char *profile, uint64_t flags, char **errorbuf);",
  "static char clv_sb_prof[8192];",
  "static size_t clv_sb_len;",
  "static void clv_sb_add(const char *s) {",
  "  size_t l = strlen(s);",
  "  if (clv_sb_len + l >= sizeof clv_sb_prof) clv_sandbox_fail(\"the Seatbelt profile is too long\", 0);",
  "  memcpy(clv_sb_prof + clv_sb_len, s, l);",
  "  clv_sb_len += l;",
  "  clv_sb_prof[clv_sb_len] = 0;",
  "}",
  "#if CLV_SB_READ",
  "#include <sys/stat.h>",
  "static void clv_sb_read_rule(const char *p) {",
  "  clv_sb_add(\"(allow file-read* (subpath \\\"\");",
  "  clv_sb_add(p);",
  "  clv_sb_add(\"\\\"))\");",
  "}",
  "/* the path as written reaches its real path through symlinks (/tmp, /etc, /var): opening",
  "   through one reads its metadata, so each symlink on the way may be read (only itself) */",
  "static void clv_sb_read_links(const char *p) {",
  "  char pre[PATH_MAX];",
  "  size_t n = strlen(p);",
  "  if (n >= sizeof pre) return;",
  "  for (size_t i = 1; i <= n; i++) {",
  "    if (p[i] != '/' && p[i] != 0) continue;",
  "    memcpy(pre, p, i);",
  "    pre[i] = 0;",
  "    struct stat st;",
  "    if (lstat(pre, &st) == 0 && S_ISLNK(st.st_mode)) {",
  "      clv_sb_add(\"(allow file-read-metadata (literal \\\"\");",
  "      clv_sb_add(pre);",
  "      clv_sb_add(\"\\\"))\");",
  "    }",
  "  }",
  "}",
  "#endif",
  "static void clv_install_sandbox(void) {",
  "  clv_sb_add(\"(version 1)(deny default)(allow sysctl-read (sysctl-name \\\"hw.optional.arm.FEAT_DIT\\\"))\");",
  "  clv_sb_add(\"(deny dynamic-code-generation)\");",
  "#if CLV_SB_READ",
  "  /* @sandbox(read = [..]): read-only beneath each path, as written and by its real path",
  "     (Seatbelt matches the resolved path: /etc is /private/etc); a path that does not exist",
  "     (/proc on macOS) allows nothing. No file-write* rule names them. */",
  "  for (size_t i = 0; clv_sb_read_paths[i]; i++) {",
  "    const char *p = clv_sb_read_paths[i];",
  "    char real[PATH_MAX];",
  "    if (!realpath(p, real)) continue;",
  "    if (strchr(real, '\"') || strchr(real, '\\\\')) clv_sandbox_fail(\"a read-only path's real path has a quote or a backslash\", real);",
  "#if CLV_SB_FS",
  "    clv_sb_read_outside_root(real);",
  "#endif",
  "    clv_sb_read_rule(p);",
  "    if (strcmp(real, p) != 0) { clv_sb_read_rule(real); clv_sb_read_links(p); }",
  "  }",
  "#endif",
  "#if CLV_SB_FS",
  "  {",
  "    const char *r = getenv(\"CLEVER_ROOT\");",
  "    if (!r || !*r) r = \".\";",
  "    char real[PATH_MAX];",
  "    if (!realpath(r, real)) clv_sandbox_fail(\"cannot resolve the Fs root\", r);",
  "    if (strchr(real, '\"') || strchr(real, '\\\\')) clv_sandbox_fail(\"the Fs root's path has a quote or a backslash\", real);",
  "    clv_sb_add(\"(allow file-read* file-write* (subpath \\\"\");",
  "    clv_sb_add(real);",
  "    clv_sb_add(\"\\\"))\");",
  "    /* the runtime's root descriptor is opened now, by the path as given: under (deny default)",
  "       a root reached through a symlink (/tmp, $TMPDIR) cannot be resolved any more, and every",
  "       Fs operation would fail. Later operations are openat() beneath this descriptor. */",
  "    if (clv_fs_init_root() != 0) clv_sandbox_fail(\"cannot open the Fs root\", r);",
  "  }",
  "#endif",
  "#if CLV_SB_NET",
  s!"  clv_sb_add({cStr (seatbeltProfile.netRulesFor net)});",
  "#endif",
  "  char *err = 0;",
  "  if (sandbox_init(clv_sb_prof, 0, &err) != 0) clv_sandbox_fail(\"sandbox_init failed\", err ? err : \"no reason given\");",
  "}",
  "#elif defined(__linux__)",
  "#include <fcntl.h>",
  "#include <stddef.h>",
  "#include <sys/prctl.h>",
  "#include <sys/stat.h>",
  "#include <sys/syscall.h>",
  "/* Landlock (no <linux/landlock.h> needed): the syscalls have the same numbers on every",
  "   architecture; the access rights by ABI version (1: 13 rights, 2: REFER, 3: TRUNCATE,",
  "   5: IOCTL_DEV; 4: TCP bind and connect) */",
  "struct clv_ll_ruleset_attr { uint64_t handled_access_fs; uint64_t handled_access_net; };",
  "struct clv_ll_path_beneath { uint64_t allowed_access; int32_t parent_fd; } __attribute__((packed));",
  "struct clv_ll_net_port { uint64_t allowed_access; uint64_t port; };",
  "#define CLV_LL_CREATE 444",
  "#define CLV_LL_ADD 445",
  "#define CLV_LL_RESTRICT 446",
  "static void clv_ll_allow(int rs, const char *path, uint64_t rights, int must) {",
  "  int fd = open(path, O_PATH | O_CLOEXEC);",
  "  if (fd < 0) { if (must) clv_sandbox_fail(\"cannot open a path to allow\", path); return; }",
  "  struct clv_ll_path_beneath pb = { rights, fd };",
  "  if (syscall(CLV_LL_ADD, rs, 1 /* LANDLOCK_RULE_PATH_BENEATH */, &pb, 0) != 0) clv_sandbox_fail(\"landlock_add_rule failed\", strerror(errno));",
  "  close(fd);",
  "}",
  "static __attribute__((unused)) void clv_ll_port(int rs, uint64_t port, uint64_t rights) {",
  "  struct clv_ll_net_port np = { rights, port };",
  "  if (syscall(CLV_LL_ADD, rs, 2 /* LANDLOCK_RULE_NET_PORT */, &np, 0) != 0) clv_sandbox_fail(\"landlock_add_rule (port) failed\", strerror(errno));",
  "}",
  "/* seccomp-bpf, without <linux/filter.h>: classic BPF over struct seccomp_data */",
  "struct clv_bpf { uint16_t code; uint8_t jt, jf; uint32_t k; };",
  "struct clv_bpf_prog { unsigned short len; struct clv_bpf *filter; };",
  "#define CLV_LD_W_ABS 0x20",
  "#define CLV_JEQ_K 0x15",
  "#define CLV_JGE_K 0x35",
  "#define CLV_JSET_K 0x45",
  "#define CLV_RET_K 0x06",
  "#define CLV_SECCOMP_RET_ALLOW 0x7fff0000u",
  "#define CLV_SECCOMP_RET_ERRNO 0x00050000u",
  "#define CLV_SECCOMP_RET_KILL 0x80000000u",
  "#if defined(__x86_64__)",
  "#define CLV_AUDIT_ARCH 0xc000003eu",
  "#define CLV_SYS_pkey_mprotect 329",
  "#elif defined(__aarch64__)",
  "#define CLV_AUDIT_ARCH 0xc00000b7u",
  "#define CLV_SYS_pkey_mprotect 288",
  "#endif",
  "static void clv_install_sandbox(void) {",
  "  long abi = syscall(CLV_LL_CREATE, NULL, 0, 1u /* LANDLOCK_CREATE_RULESET_VERSION */);",
  "  if (abi < 1) clv_sandbox_fail(\"Landlock is not available on this kernel\", strerror(errno));",
  "  uint64_t fs = (1ull << 13) - 1;",
  "  if (abi >= 2) fs |= 1ull << 13;",
  "  if (abi >= 3) fs |= 1ull << 14;",
  "  if (abi >= 5) fs |= 1ull << 15;",
  "#if CLV_SB_PORTS",
  "  if (abi < 4) clv_sandbox_fail(\"@sandbox ports need Landlock ABI 4 (Linux 6.7)\", 0);",
  "#endif",
  "  struct clv_ll_ruleset_attr attr = { fs, ((!CLV_SB_NET || CLV_SB_PORTS) && abi >= 4) ? 3u : 0u };",
  "  size_t asz = abi >= 4 ? sizeof attr : offsetof(struct clv_ll_ruleset_attr, handled_access_net);",
  "  int rs = (int)syscall(CLV_LL_CREATE, &attr, asz, 0);",
  "  if (rs < 0) clv_sandbox_fail(\"landlock_create_ruleset failed\", strerror(errno));",
  "#if CLV_SB_FS",
  "  {",
  "    const char *r = getenv(\"CLEVER_ROOT\");",
  "    if (!r || !*r) r = \".\";",
  "    clv_ll_allow(rs, r, fs & ~1ull /* everything but EXECUTE */, 1);",
  "  }",
  "#endif",
  "#if CLV_SB_READ",
  "  /* @sandbox(read = [..]): READ_FILE (and READ_DIR on a directory) beneath each path; no",
  "     write, remove, make, truncate or refer right. A path that does not exist allows nothing. */",
  "  for (size_t i = 0; clv_sb_read_paths[i]; i++) {",
  "    const char *p = clv_sb_read_paths[i];",
  "    char real[PATH_MAX];",
  "    if (!realpath(p, real)) continue;",
  "#if CLV_SB_FS",
  "    clv_sb_read_outside_root(real);",
  "#endif",
  "    struct stat st;",
  "    if (stat(real, &st) != 0) continue;",
  "    clv_ll_allow(rs, real, S_ISDIR(st.st_mode) ? (1ull << 2 | 1ull << 3) /* READ_FILE | READ_DIR */ : 1ull << 2, 0);",
  "  }",
  "#endif",
  "#if CLV_SB_NET",
  "  { static const char *const rd[] = {\"/etc/hosts\", \"/etc/resolv.conf\", \"/etc/nsswitch.conf\", \"/etc/services\", \"/etc/gai.conf\"};",
  "    for (size_t i = 0; i < sizeof rd / sizeof rd[0]; i++) clv_ll_allow(rs, rd[i], 1ull << 2 /* READ_FILE */, 0); }",
  "#endif",
  "#if CLV_SB_PORTS",
  s!"  \{ static const uint64_t cp[] = \{{portList ((net.map (·.connect)).getD [])}}, lp[] = \{{portList ((net.map (·.listen)).getD [])}};",
  "    for (size_t i = 0; cp[i]; i++) clv_ll_port(rs, cp[i], 2u /* CONNECT_TCP */);",
  "    for (size_t i = 0; lp[i]; i++) clv_ll_port(rs, lp[i], 1u /* BIND_TCP */); }",
  "#endif",
  "  if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) clv_sandbox_fail(\"PR_SET_NO_NEW_PRIVS failed\", strerror(errno));",
  "  if (syscall(CLV_LL_RESTRICT, rs, 0) != 0) clv_sandbox_fail(\"landlock_restrict_self failed\", strerror(errno));",
  "  close(rs);",
  "#if defined(CLV_AUDIT_ARCH)",
  "  struct clv_bpf f[] = {",
  "    { CLV_LD_W_ABS, 0, 0, 4 },                                   /* arch */",
  "    { CLV_JEQ_K, 1, 0, CLV_AUDIT_ARCH },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_KILL },",
  "    { CLV_LD_W_ABS, 0, 0, 0 },                                   /* nr */",
  "#if defined(__x86_64__)",
  "    /* x32 calls share the audit arch and set bit 30: none of the numbers below match them */",
  "    { CLV_JGE_K, 0, 1, 0x40000000u }, { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "#endif",
  "    { CLV_JEQ_K, 0, 1, SYS_execve }, { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "    { CLV_JEQ_K, 0, 1, SYS_execveat }, { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "#if defined(SYS_fork)",
  "    { CLV_JEQ_K, 0, 1, SYS_fork }, { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "#endif",
  "#if defined(SYS_vfork)",
  "    { CLV_JEQ_K, 0, 1, SYS_vfork }, { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "#endif",
  "#if defined(SYS_clone3)",
  "    { CLV_JEQ_K, 0, 1, SYS_clone3 }, { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | ENOSYS },",
  "#endif",
  "    { CLV_JEQ_K, 0, 4, SYS_clone },",
  "    { CLV_LD_W_ABS, 0, 0, 16 },                                  /* args[0] (flags), low word */",
  "    { CLV_JSET_K, 1, 0, 0x00010000u /* CLONE_THREAD */ },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ALLOW },",
  "#if !CLV_SB_NET",
  "    { CLV_JEQ_K, 0, 4, SYS_socket },",
  "    { CLV_LD_W_ABS, 0, 0, 16 },                                  /* args[0] (domain) */",
  "    { CLV_JEQ_K, 1, 0, 1 /* AF_UNIX */ },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ALLOW },",
  "#endif",
  "#if defined(SYS_mmap)",
  "    { CLV_JEQ_K, 0, 4, SYS_mmap },",
  "    { CLV_LD_W_ABS, 0, 0, 32 },                                  /* args[2] (prot), low word */",
  "    { CLV_JSET_K, 0, 1, 4 /* PROT_EXEC */ },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ALLOW },",
  "#endif",
  "#if defined(SYS_mprotect)",
  "    { CLV_JEQ_K, 0, 4, SYS_mprotect },",
  "    { CLV_LD_W_ABS, 0, 0, 32 },                                  /* args[2] (prot), low word */",
  "    { CLV_JSET_K, 0, 1, 4 /* PROT_EXEC */ },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ALLOW },",
  "#endif",
  "    /* the other ways to executable memory. io_uring runs operations no filter sees. The",
  "       last two have one number on every architecture and may be missing from old headers. */",
  "#if defined(SYS_shmat)",
  "    { CLV_JEQ_K, 0, 4, SYS_shmat },",
  "    { CLV_LD_W_ABS, 0, 0, 32 },                                  /* args[2] (shmflg), low word */",
  "    { CLV_JSET_K, 0, 1, 0x8000 /* SHM_EXEC */ },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ALLOW },",
  "#endif",
  "    { CLV_JEQ_K, 0, 1, CLV_SYS_pkey_mprotect }, { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "    { CLV_JEQ_K, 0, 1, 425 /* io_uring_setup */ }, { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ERRNO | EPERM },",
  "    { CLV_RET_K, 0, 0, CLV_SECCOMP_RET_ALLOW },",
  "  };",
  "  struct clv_bpf_prog prog = { (unsigned short)(sizeof f / sizeof f[0]), f };",
  "  if (prctl(PR_SET_SECCOMP, 2 /* SECCOMP_MODE_FILTER */, &prog, 0, 0) != 0) clv_sandbox_fail(\"seccomp filter failed\", strerror(errno));",
  "#else",
  "  clv_sandbox_fail(\"no seccomp filter for this architecture\", 0);",
  "#endif",
  "}",
  "#else",
  "static void clv_install_sandbox(void) { clv_sandbox_fail(\"no kernel sandbox on this platform\", 0); }",
  "#endif",
  ""]

/-- What `--print-sandbox` prints. -/
def describe (c : Caps) (net : Option Core.NetPolicy := none) : String :=
  s!"capabilities this build can exercise (host calls reachable from main): {", ".intercalate c.names}\n" ++
  (match net with
   | some p => s!"@sandbox: TCP connect to ports {p.connect}, bind and accept on ports {p.listen}, read-only paths {p.read}\n"
   | none => "") ++
  "macOS Seatbelt profile (ROOT = realpath($CLEVER_ROOT), default `.`):\n" ++ seatbeltProfile c net ++
  "Linux: Landlock handles every file right of the running ABI" ++
  (if c.fs then ", allows them (but EXECUTE) beneath $CLEVER_ROOT" else ", allows none") ++
  (match readPaths net with
   | [] => ""
   | ps => s!"; READ_FILE and READ_DIR only beneath {ps} (a path inside $CLEVER_ROOT: exit 70)") ++
  (if c.net then
     (match net with
      | some p => s!"; resolver files readable; TCP connect only to {p.connect}, bind only on {p.listen} (Landlock ABI >= 4, else exit 70); UDP not restricted"
      | none => "; resolver files readable; TCP not restricted")
   else "; TCP bind/connect denied (ABI >= 4)") ++
  "; no_new_privs; seccomp: execve, execveat, fork, vfork, clone without CLONE_THREAD -> EPERM, clone3 -> ENOSYS" ++
  (if c.net then "" else ", socket(non-AF_UNIX) -> EPERM") ++
  ", mmap/mprotect(PROT_EXEC), shmat(SHM_EXEC), pkey_mprotect, io_uring_setup -> EPERM\n"


end Clever.Backend.Sandbox
