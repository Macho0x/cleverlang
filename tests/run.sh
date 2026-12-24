#!/usr/bin/env bash
# Differential tests: every tests/cases/*.clvr, examples/*.clvr, lib/crypto/*.clvr (known
# answers in tests/crypto/, see tests/crypto/README.md) and fixed fuzz regression
# (tests/fuzz/regressions/*.clvr not listed in its OPEN file) through the interpreter
# (`clever run`), the C path (`clever c` + clang + generated driver), the wasm path
# (`clever wasm`, the LLVM route, + Node), the JS printer (`clever js` + Node, SPEC-v3 §11.2) and the
# Lean model (`clever lean --calls` + `lake env lean`),
# compared with the .expect / .err files, the Poseidon2 reference vectors and the Rust
# oracle. Prints a table; exits nonzero on any mismatch.
#
# The checks before the differential run are sections (one `@@` block each below), run in
# parallel by tools/run_sections.py together with the differential run: grouped output, a
# timing line per section, the first failure repeated at the end (tests/README.md, "Tiers").
#
#   tests/run.sh                      # the fast tier (the default, and the only run a
#                                     # merge to main waits for): every program on the
#                                     # interpreter, C, wasm and JS, the std laws and
#                                     # every section that takes seconds. Budget: 5 minutes.
#   tests/run.sh --tier full          # everything, later: the other targets (interp-spec,
#                                     # the Lean model), the C variants, and the sections
#                                     # marked `tier: full` below. Run it when you choose
#                                     # to (before a release, after a batch of merges).
#   tests/run.sh --jobs 10            # the cap on child processes of the whole run (default
#                                     # 10): the differential run and every section share
#                                     # it; sections run --section-jobs at a time (4)
#   tests/run.sh goldilocks u128      # only programs whose name contains these
#   tests/run.sh --targets interp     # one target (interp,c,wasm,js,lean)
#   tests/run.sh -v                   # list every failing call
#   tests/run.sh --no-opt             # c / wasm without the Flow optimizer
#   tests/run.sh --interp-max-perms 10   # longer Poseidon2 chains in the interpreter too
#
# Environment: CC (default clang), NODE (default node), LAKE (default lake), CLEVER_CC
# (clang with wasm32 for wasm; default: Homebrew LLVM),
# SKIP_BUILD=1 to reuse the binary.
# Generated files go to out/difftest/ (out/difftest-noopt/ with --no-opt).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

tier=fast
section_jobs=4
jobs=10
budget=300   # seconds the fast tier may take; over it the run says so
dt_user=()
kat_flags=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --tier) tier=$2; shift 2 ;;
    --tier=*) tier=${1#--tier=}; shift ;;
    --jobs) jobs=$2; shift 2 ;;
    --jobs=*) jobs=${1#--jobs=}; shift ;;
    --section-jobs) section_jobs=$2; shift 2 ;;
    --base) base=$2; shift 2 ;;
    --no-opt) kat_flags+=(--no-opt); dt_user+=("$1"); shift ;;
    *) dt_user+=("$1"); shift ;;
  esac
done
case "$tier" in
  fast|full) ;;
  quick|land) echo "tests/run.sh: --tier $tier is now the fast tier"; tier=fast ;;
  *) echo "tests/run.sh: --tier is fast or full, not $tier" >&2; exit 2 ;;
esac
base=${base:-main}
# the differential run: the fast tier is every program on interp, C, wasm and JS, one C build
# each, whatever changed; the caller's own arguments (--targets, names) come after and win
if [[ $tier == fast ]]; then
  dt_args=(--tier fast --targets interp,c,wasm,js --no-cache)
else
  dt_args=(--tier full --base "$base")
fi
dt_args+=(--jobs "$jobs" ${dt_user[@]+"${dt_user[@]}"})

if [[ "${SKIP_BUILD:-0}" != 1 ]]; then
  echo "== lake build clever"
  lake build clever 2>&1 | tail -n 3
fi
# the Lean unit tests that run code, compiled (`lake env lean --run` interprets the compiler)
lake build test-sched test-optimize test-linear test-validate test-native 2>&1 | tail -n 1

# every optimized build in the suite is translation-validated strictly: a function the
# validator rejects is a compile error (SPEC-v3 §6.12)
export CLEVER_TV=${CLEVER_TV:-strict}

# the arguments reach the section scripts through the environment, quoted
DT_ARGS=$(printf '%q ' "${dt_args[@]}")
KAT_FLAGS=$(printf '%q ' ${kat_flags[@]+"${kat_flags[@]}"})
export DT_ARGS KAT_FLAGS

start=$(date +%s)
set +e
python3 tools/run_sections.py --jobs "$section_jobs" --cores "$jobs" --tier "$tier" <<'SECTIONS'
@@ differential run
inputs: *
weight: 1000
eval "set -- $DT_ARGS"
python3 tools/difftest.py --slowest 15 "$@"

@@ heap poison: no program reads heap bytes it never wrote (SPEC-v3 §2.4, "Uninitialized capacity")
tier: full
inputs: runtime/ Clever/Flow/Heap.lean Clever/Flow/Lower.lean Clever/Flow/Interp.lean Clever/Backend/C.lean Clever/Backend/Js.lean tools/difftest.py lib/std/ tests/heap/poison/ tests/cases/heap_* tests/cases/std_* tests/cases/unsafe_* tests/cases/hashmap_* tests/cases/mem_limit_* tests/cases/loop_buf_len.* tests/cases/bytes_* tests/cases/*string* tests/cases/*json* tests/cases/vec_* tests/cases/view_* tests/cases/sl_*
weight: 400
# every unwritten byte of a block from `hrealloc` (spare capacity, growth) is 0xA5 on c, wasm
# and js, and zero in the interpreter: a program that reads one prints something else.
# First the oracle itself: unsafe reads of unwritten bytes along each allocator path must
# show 0xA5 on every target.
tests/heap/poison/run.sh
python3 tools/difftest.py --poison --targets interp,c,wasm,js \
  heap_ std_ unsafe_ hashmap_ mem_limit_ loop_buf_len bytes_ string json vec_ view_ sl_

@@ consistency of generated test data
inputs: runtime/ lib/std/ Clever/Cli/Runtime.lean tools/check_poseidon2_consts.py tools/gen_case_expects.py tools/gen_lean_keywords.lean tests/models/ tests/hw/ examples/ tests/crypto/ lib/crypto/ tests/vectors/ tests/cases/
python3 tools/check_poseidon2_consts.py
python3 tools/gen_case_expects.py --check
lake env lean --run tools/gen_lean_keywords.lean --check
python3 tests/models/goldilocks_ref.py expect | diff -q - examples/goldilocks.expect >/dev/null \
  || { echo "examples/goldilocks.expect is out of date (tests/models/goldilocks_ref.py expect)"; exit 1; }
python3 tests/models/u128_ref.py | diff -q - examples/u128.expect >/dev/null \
  || { echo "examples/u128.expect is out of date (tests/models/u128_ref.py)"; exit 1; }
python3 tests/models/poseidon2_ref.py expect | diff -q - examples/poseidon2.expect >/dev/null \
  || { echo "examples/poseidon2.expect is out of date (tests/models/poseidon2_ref.py expect)"; exit 1; }
python3 tests/models/poseidon2_ref.py expect-lazy | diff -q - examples/poseidon2_lazy.expect >/dev/null \
  || { echo "examples/poseidon2_lazy.expect is out of date (tests/models/poseidon2_ref.py expect-lazy)"; exit 1; }
python3 tests/models/poseidon2_ref.py check >/dev/null \
  || { echo "tests/models/poseidon2_ref.py disagrees with tests/vectors/poseidon2_perm_vectors.txt"; exit 1; }
# `clever runtime DIR` writes every runtime file and all of package std, as they are now
# (not driver_stdin.c, natir_jit.c, clever_llvm_ffi.c and clever_exit.c, which lakefile.toml
# links into the compiler itself)
rt=$(mktemp -d)
.lake/build/bin/clever runtime "$rt" >/dev/null
stale=$(diff -rq "$rt/std" lib/std; for f in runtime/*.[chm] runtime/*.mjs; do [[ $f == runtime/driver_stdin.c || $f == runtime/natir_jit.c || $f == runtime/clever_llvm_ffi.c || $f == runtime/clever_exit.c ]] || cmp -s "$f" "$rt/${f#runtime/}" || echo "$f"; done)
rm -rf "$rt"
[[ -z "$stale" ]] || { echo "clever runtime is out of date (Clever/Cli/Runtime.lean): $stale"; exit 1; }
python3 tests/models/mont_ref.py | diff -q - examples/mont.expect >/dev/null \
  || { echo "examples/mont.expect is out of date (tests/models/mont_ref.py)"; exit 1; }
python3 tests/models/contracts_ref.py | diff -q - examples/goldilocks_contracts.expect >/dev/null \
  || { echo "examples/goldilocks_contracts.expect is out of date (tests/models/contracts_ref.py)"; exit 1; }
python3 tests/models/par_hash_ref.py | diff -q - examples/par_hash.expect >/dev/null \
  || { echo "examples/par_hash.expect is out of date (tests/models/par_hash_ref.py)"; exit 1; }

@@ crypto known-answer expectations: tests/models/crypto/*_ref.py
tier: full
inputs: tests/crypto/ tests/models/ tests/vectors/crypto/ lib/crypto/
for ref in tests/models/crypto/*_ref.py; do
  name=$(basename "$ref" _ref.py)
  python3 "$ref" expect | diff -q - "tests/crypto/$name.expect" >/dev/null \
    || { echo "tests/crypto/$name.expect is out of date ($ref expect)"; exit 1; }
  python3 "$ref" native | diff -q - "tests/crypto/$name.native.expect" >/dev/null \
    || { echo "tests/crypto/$name.native.expect is out of date ($ref native)"; exit 1; }
done
# the constant tables of ed25519.clvr are the ones the Python model computes
python3 tests/models/crypto/ed25519_ref.py consts \
  | diff -q - <(sed -n '/^\/\/ BEGIN CONSTANTS/,/^\/\/ END CONSTANTS$/p' lib/crypto/src/ec/ed25519.clvr) >/dev/null \
  || { echo "the CONSTANTS block of lib/crypto/src/ec/ed25519.clvr is out of date (tests/models/crypto/ed25519_ref.py consts)"; exit 1; }
# the K and IV tables of sha256.clvr and sha512.clvr are the FIPS 180-4 ones
python3 tests/models/crypto/sha256_ref.py consts && python3 tests/models/crypto/sha512_ref.py consts || exit 1
# the IV and SIGMA tables of blake2b.clvr are RFC 7693's
python3 tests/models/crypto/blake2b_ref.py consts || exit 1

@@ assembly expectations (tests/asm/*.toml)
inputs: tools/check_asm.py tests/asm/ tests/cases/ tests/layout/layout.clvr
python3 tools/check_asm.py

@@ tbl16 with secret operands: values, branches and addresses of every lowering (tests/sec/check_tbl16.py)
inputs: tests/sec/check_tbl16.py tests/cases/sec_tbl16.clvr tests/cases/vec_tbl16.clvr Clever/Prim/Vec.lean Clever/Flow/Scalarize.lean Clever/Backend/WasmDirect.lean Clever/Backend/C.lean
python3 tests/sec/check_tbl16.py

@@ secret data: labels leave the code alone, the checker's unit tests, barriers (tests/sec)
tier: full
inputs: tests/sec/ tests/cases/sec_basic.clvr tests/cases/sec_agg.clvr tests/cases/sec_tbl16.clvr Clever/Tests/Secrecy.lean
SKIP_BUILD=1 SKIP_TBL16=1 tests/sec/run.sh

@@ tbl16 and eor3: proven laws (tests/cases/vec_tbl16.clvr)
tier: full
inputs: tests/cases/vec_tbl16.clvr Clever/Prim/Vec.lean Clever/Backend/LeanModel.lean Clever/Kernel/ Clever/Proof/
out=$(.lake/build/bin/clever prove tests/cases/vec_tbl16.clvr) || { echo "$out"; exit 1; }
[[ $(grep -c '^proven' <<<"$out") == 6 ]] || { echo "$out"; echo "expected 6 proven laws"; exit 1; }

@@ code layout: branch hints, cold and inlined functions, tail calls 10^8 deep (SPEC-v3 §6.13)
inputs: tests/layout/ tests/cases/layout_hints.clvr tests/cases/shared_locked_alias.clvr Clever/Flow/TailCall.lean Clever/Flow/TailRec.lean Clever/Backend/C.lean
tests/layout/run.sh

@@ wasm --direct: every vector and scalar operation is well-typed and right (tests/wasm_direct)
inputs: tests/wasm_direct/ tests/cases/vec_lanemask_u64.clvr tests/cases/sec_tbl16.clvr Clever/Backend/ Clever/Tests/WasmCheck.lean
lake env lean Clever/Tests/WasmCheck.lean || exit 1
python3 tests/wasm_direct/check.py || exit 1
python3 tests/wasm_direct/gen.py --quick

@@ vector multiply and compaction: values, native instructions and secret operands (tests/vec)
inputs: tests/vec/ tests/sec/check_tbl16.py Clever/Prim/Vec.lean Clever/Core/Secrecy.lean Clever/Flow/Scalarize.lean Clever/Backend/WasmIsel.lean
tests/vec/run.sh

@@ method names: a method may have any name, in every position (tests/names)
inputs: tests/names/ Clever/Core/
python3 tests/names/check.py

@@ hardware intrinsics: prelude checks, instruction = reference (tests/hw)
inputs: Clever/Tests/Hw.lean tests/hw/ tests/models/crypto/aes_model.py tests/models/crypto/keccak_ref.py
lake env lean Clever/Tests/Hw.lean
python3 tests/hw/check.py
python3 tests/hw/keccak.py

@@ CUDA host fences: where the host waits for queued launches (SPEC-v3 §5.12)
inputs: Clever/Tests/GpuFence.lean Clever/Flow/GpuFence.lean
lake env lean Clever/Tests/GpuFence.lean

@@ native alternatives: the pair's rules, which target calls which body (SPEC-v1 §8.5)
inputs: Clever/Tests/Native.lean Clever/Core/Native.lean Clever/Prelude/text.clvr
.lake/build/bin/test-native | tail -n 1

@@ Flow optimizer: interval samples, promotion, the wasm steps (docs/guides/OPTIMIZER.md)
inputs: Clever/Tests/Optimize.lean Clever/Tests/PrimBounds.lean
.lake/build/bin/test-optimize | tail -n 1
lake env lean Clever/Tests/PrimBounds.lean

@@ translation validation of the optimizer: accepted and rejected rewrites, axiom audit (SPEC-v3 §6.12)
inputs: Clever/Tests/Validate.lean Clever/Flow/Validate.lean Clever/Flow/ValidateRules.lean Clever/Flow/ValidateProofs.lean Clever/Prim/BoundsProofs.lean proofs/validate_audit.lean
.lake/build/bin/test-validate | tail -n 1
lake env lean --run proofs/validate_audit.lean | tail -n 1

@@ linear fact engine: certificates, fact rules, removals (SPEC-v2 §1.12)
inputs: Clever/Tests/Linear.lean
.lake/build/bin/test-linear | tail -n 1

@@ while loops: the Lean model's fuel is never exhausted (SPEC-v2 §5.4)
inputs: Clever/Tests/LoopsProofs.lean
lake env lean Clever/Tests/LoopsProofs.lean

@@ signed overflow tests and view checks: proofs (SPEC-v2 §2.5, §4.6)
tier: full
inputs: Clever/Tests/SignedProofs.lean Clever/Tests/ViewsProofs.lean
exclusive: yes
lake env lean Clever/Tests/SignedProofs.lean &
p=$!
lake env lean Clever/Tests/ViewsProofs.lean
wait $p

@@ Gate 0 metatheory model: build and axiom audit (docs/spec/GATE0.md)
inputs: proofs/gate0/ docs/spec/GATE0.md
proofs/gate0/check.sh --no-mutants | tail -n 1

@@ Map/Set model: the map laws proven, axiom audit (SPEC-v3 §2.9, §2.10)
inputs: Clever/Model/ proofs/map_model_audit.lean
lake env lean --run proofs/map_model_audit.lean | tail -n 1

@@ Eq.lawful and the Eq laws of derived impls proven in the Lean model, mutants (SPEC-v3 §3.4)
tier: full
inputs: proofs/eq_lawful.py tests/cases/derive_eq_lawful.clvr Clever/Core/Derive.lean Clever/Prelude/ord.clvr Clever/Backend/LeanModel.lean Clever/Proof/
python3 proofs/eq_lawful.py

@@ Lean model: names, type order, par for in generics, laws of other files (SPEC-v3 §3.8, §8.9)
inputs: tests/leanmodel/names.py tests/leanmodel/packages.sh tests/leanmodel/packages/ Clever/Backend/LeanModel.lean Clever/Core/ParOutline.lean Clever/Core/Derive.lean Clever/Pkg/
python3 tests/leanmodel/names.py --fast &
p=$!
tests/leanmodel/packages.sh --fast
wait $p

@@ Lean model: every word in every position that declares a name (SPEC-v3 §3.8)
tier: full
inputs: tests/leanmodel/names.py Clever/Backend/LeanModel.lean Clever/Backend/LeanKeywords.lean
weight: 900
python3 tests/leanmodel/names.py

@@ clever prove of package files: laws of other files' impls, record order, par for (SPEC-v3 §3.4, §8.1)
tier: full
inputs: tests/leanmodel/packages.sh tests/leanmodel/packages/ Clever/Backend/LeanModel.lean Clever/Pkg/ Clever/Core/Derive.lean Clever/Core/ParOutline.lean Clever/Proof/
tests/leanmodel/packages.sh

@@ scheduler: validator cases, interpreter agreement, every suite function (SPEC-v2 §6.6)
tier: full
inputs: Clever/Tests/Sched.lean tests/sched/
.lake/build/bin/test-sched | tail -n 1

@@ SHA-2 known answers on C and wasm: full NIST files, Monte Carlo (tests/crypto)
inputs: tests/crypto/ lib/crypto/ ref/
eval "set -- $KAT_FLAGS"
python3 tests/crypto/sha2_kat.py "$@"

@@ canonical layout: `clever fmt --check`, goldens, perturbations (SPEC-v3 §7.5)
tier: full
inputs: tests/fmt/ examples/ lib/ tests/cases/
tests/fmt/run.sh

@@ debug information: clever c|wasm|js -g, lldb, source maps, the -g differential run (SPEC-v3 §6.6)
tier: full
inputs: tests/debug/ Clever/Backend/C.lean Clever/Backend/Js.lean Clever/Flow/Lower.lean Clever/Driver.lean Main.lean
weight: 150
tests/debug/run.sh </dev/null

@@ clever lsp: a scripted JSON-RPC session (SPEC-v3 §7.6)
inputs: tests/lsp/
tests/lsp/run.sh

@@ VS Code extension: grammar against the lexer, tokenization snapshots (editors/vscode; skipped without node)
inputs: editors/vscode/ Clever/Syntax/
editors/vscode/test.sh

@@ law-quality tools: clever laws --explain/--vacuity/--cex (SPEC-v3 §7.7)
inputs: tests/laws/
tests/laws/run.sh

@@ clever test over heap values: Bytes, String, heap records, recursive enums (SPEC-v3 §2.12, §7.2)
inputs: tests/tools/ Clever/Tools/ Clever/Flow/Interp.lean
tests/tools/run.sh heap

@@ clever test with @derive(Arbitrary), value classes with requires, Map and Set laws (SPEC-v3 §7.2)
inputs: tests/tools/ Clever/Tools/ Clever/Core/Derive.lean
tests/tools/run.sh arbitrary

@@ clever mutate: mutants decided by proof, strong and weak laws (SPEC-v1 §11.2)
inputs: tests/tools/ Clever/Tools/ Clever/Proof/ Clever/Kernel/
tests/tools/run.sh prove-mutate

@@ clever gate: one failing program per check, the receipt and its schema (SPEC-v3 §6.14)
inputs: tests/tools/ Clever/Tools/ Clever/Cli/Gate.lean Clever/Trust/ Clever/Backend/
tests/tools/run.sh gate

@@ CleverScript: clever script, --test, promote (SPEC-v3 §7.1)
inputs: tests/script/
tests/script/run.sh

@@ macros: generate, F.gen.clvr, clever gen --update (SPEC-v3 §7.4)
inputs: tests/macro/
tests/macro/run.sh

@@ trap sites: `clever checks --input` (SPEC-v3 §1.2), always-failing checks (SPEC-v1 §12.1)
inputs: tests/checks/
tests/checks/run.sh

@@ stack checks of recursive functions: native trap, --trap=return, threads, wasm, JS (SPEC-v3 §2.5)
inputs: tests/stack/ Clever/Flow/CallGraph.lean Clever/Backend/C.lean runtime/clever_rt.c runtime/clever_rt.mjs
python3 tests/stack/check.py

@@ abstract stack limit: `clever c --check-stack` report and exit codes (SPEC-v3 §2.5)
inputs: tests/stack/ tests/cases/stack_limit.clvr tests/cases/err_stack_limit_chain.clvr tests/cases/err_stack_limit_zero.clvr Clever/Core/StackCost.lean
tests/stack/check_stack.sh

@@ stack costs against the emitted code: inlined arrays, temporaries, small threads (SPEC-v3 §2.5)
inputs: tests/stack/ Clever/Core/StackCost.lean Clever/Flow/StackSlots.lean Clever/Flow/Optimize.lean Clever/Backend/C.lean Clever/Backend/LLVM.lean runtime/clever_rt.c
python3 tests/stack/frames.py

@@ effect inference: `clever check --effects` (SPEC-v3 §4.3)
inputs: tests/effects/ tests/cases/
tests/effects/check.sh

@@ capabilities in host mode: --caps=host against a C and a JS storage (SPEC-v3 §4.6)
inputs: tests/caps/ tests/cases/
tests/caps/run.sh

@@ variadic C externs: @variadic(N) prototypes and promotions, run natively (issue #57)
inputs: tests/variadic/ Clever/Backend/C.lean Clever/Flow/Lower.lean
tests/variadic/run.sh

@@ direct LLVM: a cold build on 1, 2 and 4 threads ends
inputs: tests/llvm/ Clever/Cli/LLVM.lean Clever/Backend/LLVM/ Clever/Par.lean
tests/llvm/cold_threads.sh

@@ x86 SIMD next to the heap and host imports named free and malloc, with gcc and clang
inputs: tests/gcc/ Clever/Backend/C.lean Clever/Prim/Vec.lean Clever/Prim/Hw.lean
tests/gcc/run.sh

@@ hosts that keep serving: --trap=return, clv_reset, wasm --heap=host (SPEC-v3 §2.4)
inputs: tests/heap/
tests/heap/reset/run.sh

@@ --sandbox: the kernel enforces main's reachable capabilities (macOS Seatbelt; Backend/Sandbox.lean)
inputs: tests/sandbox/ Clever/Backend/Sandbox.lean runtime/clever_io.c runtime/clever_sys.c lib/std/src/sys/ Clever/Prelude/System.lean
tests/sandbox/run.sh

@@ generic code shares borrowed heap values: keyList, toBuf, lambdas, ASan+UBSan, clv_heap_used == 0 (SPEC-v3 §2.13)
inputs: tests/heap/ tests/cases/heap_generic_borrow_share.clvr Clever/Core/Mono.lean lib/std/src/collections/hashmap.clvr
tests/heap/borrow_share/run.sh

@@ scoped arenas: ASan+UBSan, clv_heap_used == 0, out of memory inside arenas then clv_reset on C and wasm (SPEC-v3 §2.6)
inputs: tests/heap/ tests/cases/heap_arena.clvr tests/cases/mem_limit_arena.clvr runtime/clever_arena.h runtime/clever_heap.h runtime/clever_heap_host.h
tests/heap/arena/run.sh

@@ heap values in fixed arrays, == on heap records, signed and Ord map keys: ASan+UBSan, clv_heap_used == 0 (SPEC-v3 §2.2, §2.3, §2.13)
inputs: tests/heap/collections/ tests/cases/heap_arrays.* tests/cases/heap_record_eq.* tests/cases/heap_map_keys.* Clever/Core/Types.lean Clever/Core/MapGen.lean Clever/Flow/Lower.lean
tests/heap/collections/run.sh

@@ C and Rust call Clever: clever header, clever rust (SPEC-v3 §4.8)
inputs: tests/interop/ tests/heap/
tests/interop/run.sh

@@ main(io: Io): interpreter, native and wasm hosts, the end-to-end example (SPEC-v3 §4.5)
inputs: tests/io/ runtime/clever_io.c runtime/clever_sys.c lib/std/src/sys/ Clever/Prelude/System.lean Clever/Prelude/io.clvr lib/std/src/io/io.clvr lib/std/src/log/log.clvr lib/std/src/path/path.clvr
tests/io/run.sh

@@ targetOs()/targetArch(): this machine's, wasm's and JS's answers, one branch compiled (SPEC-v3 §7.3)
inputs: tests/platform/ tests/io/main.mjs Clever/Core/Platform.lean Clever/Core/Elab.lean Clever/Driver.lean
tests/platform/run.sh

@@ mapped files: every host and sanitizer build (SPEC-v3 §4.13, tests/io/mapfile.sh)
tier: full
inputs: tests/io/ runtime/ Clever/Prelude/io.clvr
bash tests/io/mapfile.sh

@@ concurrency: deterministic simulation, seeds replayed natively, parallel let under TSan (SPEC-v3 §10)
tier: full
inputs: tests/sim/ tests/cases/
tests/sim/run.sh

@@ async runtime: extern models, non-blocking Net and Fs, 1,024 TCP connections, ASan/UBSan/TSan (tests/io/async_runtime.sh)
tier: full
inputs: tests/io/ tests/caps/extern_models_host.clvr runtime/ Clever/Prelude/io.clvr lib/std/src/async/async.clvr
bash tests/io/async_runtime.sh

@@ freestanding C and drivers: no libc, no heap, no traps, MMIO laws, device emulators (tests/drivers)
tier: full
inputs: tests/drivers/ examples/drivers/ Clever/Prelude/mmio.clvr lib/std/src/mem/dma.clvr Clever/Backend/C.lean
bash tests/drivers/run.sh

@@ thread runtime: par for, nested fork-join, work stealing, TSan (SPEC-v1 §10.7, SPEC-v3 §10.9)
tier: full
inputs: tests/par/ runtime/ examples/par_hash.clvr tests/cases/conc_nested.clvr
tests/par/run.sh

@@ packages: imports, visibility, lock, update review, fetch, hermetic builds (SPEC-v3 §8)
tier: full
inputs: tests/packages/ lib/
tests/packages/run.sh

@@ content-hash cache of clever c and clever check: hits, invalidation, cached = uncached output (SPEC-v3 §6.5)
tier: full
inputs: tests/buildcache/ Clever/Build/Cache.lean Clever/Hash/ Clever/Proof/DepKey.lean Main.lean
weight: 400
tests/buildcache/run.sh

@@ trust reports, content hashes, legalization lemmas (SPEC-v3 §6)
tier: full
inputs: tests/trust/ tests/cases/ examples/ lib/
tests/trust/check.sh

@@ Clever kernel: metatheory axioms, kernel-proven laws, false laws, certificates, fromCore vs interpreter (SPEC-v3 §9)
tier: full
inputs: tests/kernel/ tests/cases/ tests/crypto/ examples/ lib/ proofs/
tests/kernel/run.sh | grep -E '^(ok|FAIL|KERNEL)'

@@ contracts end to end: clever prove (cached results need no Lean), --use-proofs (SPEC-v1 §6.7, §11.4)
inputs: tests/contracts/ examples/goldilocks_contracts.clvr examples/goldilocks_contracts.expect
tests/contracts/run.sh

@@ proof soundness: circular and forged proofs, keys, the proof cache's keys (SPEC-v1 §11.4)
tier: full
inputs: tests/proof/ Clever/Proof/ Clever/Kernel/ Clever/Backend/LeanModel.lean tools/proof_audit.lean
tests/proof/soundness.sh

@@ proof cache: edits that hit and miss, damaged and forged entries, the shared directory (SPEC-v1 §11.4)
tier: full
inputs: tests/proof/cache.py tests/proof/cache/ Clever/Proof/ Clever/Hash/ Clever/Kernel/
python3 tests/proof/cache.py | tail -n 1

@@ proof cache: the laws Lean proves (SPEC-v1 §11.4)
tier: full
inputs: tests/proof/cache.py tests/proof/cache/ Clever/Proof/ Clever/Backend/LeanModel.lean
python3 tests/proof/cache.py --lean | tail -n 1

@@ clever prove scope: the target's own laws by default, the prelude's and dependencies' with --all-deps (issue #55)
tier: full
inputs: tests/prove_scope/ Clever/Proof/Prove.lean Clever/Cli/Core.lean
weight: 400
tests/prove_scope/run.sh

@@ clever c --exe: the intermediate C in a temporary directory, kept with --keep-c (issue #55)
inputs: tests/keep_c/ tests/stack/exe.clvr tests/io/mapfile.clvr Main.lean Clever/Cli/Opts.lean
tests/keep_c/run.sh

@@ native executables: direct LLVM and cleverlibc by default, C where asked for or needed
inputs: tests/cases/w4_llvm_default.sh tests/buildsys/ tests/sandbox/ Main.lean Clever/Cli/ Clever/Pkg/Build.lean Clever/Backend/LLVM/ Clever/Backend/Sandbox.lean lib/std/src/sys/
tests/cases/w4_llvm_default.sh | tail -n 1

@@ pinned performance expectations: static trap sites, check counts (SPEC-v2 §7.5)
inputs: tools/perf_expect.py tests/perf/ tests/tools/ bench/crypto/ lib/
python3 tools/perf_expect.py --kinds static,count

@@ compile cost: a &mut record lent through a deep, wide helper chain stays within time and RSS budgets (tests/compile_cost)
inputs: tests/compile_cost/ Clever/Flow/Lower.lean
python3 tests/compile_cost/run.py

@@ GPU graphics stages, workgroup memory, and binding reflection
inputs: tests/gpu/ Clever/Gpu/ Clever/Backend/GpuReflection.lean Clever/Syntax/Parser.lean Clever/Driver.lean
python3 tests/gpu/stages.py

@@ Native SPIR-V shaders and hardware ray queries
inputs: tests/gpu/ Clever/Gpu/ Clever/Backend/SPIRV/ Clever/Backend/SPIRV.lean Clever/Backend/GpuReflection.lean Clever/Driver.lean Main.lean
python3 tests/gpu/spirv_ray.py

@@ CleverFX v3 ray queries, constant buffers and bindless tables (Metal and SPIR-V)
inputs: tests/gpu/ Clever/Gpu/ Clever/Backend/SPIRV/ Clever/Backend/SPIRV.lean Clever/Backend/GpuReflection.lean Clever/Syntax/ Clever/Driver.lean Main.lean
python3 tests/gpu/cfx3_features.py

@@ JS target: typed API, w32 legalization in the interpreter, clever wgsl (SPEC-v3 §11)
inputs: tests/js/ tests/cases/ examples/
tests/js/run.sh

@@ unsafe code: memory model, permission tokens, Buf<U8> refinement (SPEC-v3 §11.4)
inputs: tests/unsafe/
tests/unsafe/check.sh

@@ standard library laws: clever test of every law in lib/std (SPEC-v3 §17)
inputs: lib/std/ tests/std/ tests/models/mathref.py tests/models/floattext_tables.py tests/models/utf8_dfa.py tests/cases/std_json.clvr Clever/Prelude/json.clvr Clever/Prelude/text.clvr
tests/std/run.sh

@@ standard library proofs: clever prove of hash.clvr and hashmap.clvr (SPEC-v3 §17.11)
tier: full
inputs: lib/std/src/hash/hash.clvr lib/std/src/collections/hashmap.clvr tests/std/run.sh Clever/Proof/
tests/std/run.sh --proofs

@@ scoreboard rows: every bench/scoreboard.py row names an existing export (docs/perf/SCOREBOARD.md)
inputs: bench/scoreboard.py bench/scoreboard/ bench/crypto/ examples/ lib/
python3 bench/scoreboard.py --check
SECTIONS
status=$?
set -e
wall=$(( $(date +%s) - start ))
echo "tests/run.sh --tier $tier: $( ((status == 0)) && echo PASS || echo FAIL ) in ${wall}s wall (--jobs $jobs)"
if [[ $tier == fast ]] && (( wall > budget )); then
  echo "OVER BUDGET: the fast tier took ${wall}s, its budget is ${budget}s. Mark the slowest section above \`tier: full\` or make it faster."
fi
exit $status
