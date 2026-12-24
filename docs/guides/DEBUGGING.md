# Debugging Clever programs

This page covers the compiler's error messages and how to debug a compiled program at
the level of its `.clvr` lines. The specification is SPEC-v3 §6.6 (debug information) and
§7.10 (diagnostics).

## Error messages

`clever check F.clvr` (and every command that compiles) reports **every** error the lexer,
the parser and the elaborator find, one per line, sorted by position, at most 25:

```
prog.clvr:4:15: unknown name `missing`
prog.clvr:9:22: type mismatch: expected U64, found U32
  help: convert it with `.toU64()` (every U32 fits in U64)
prog.clvr:11:27: unknown type `Pont`
  help: did you mean `Point`?
```

- A syntax error skips the rest of its statement (or declaration) and parsing goes on. A
  file with syntax errors reports only those: it is not type-checked.
- A type error drops its statement and elaboration goes on. A name the failed statement
  binds is "poisoned": the statements that use it are dropped too, without an error of their
  own, so one mistake gives one message.
- The later checks (ownership, moves, effects, secrecy, ...) run only on a program with no
  error so far, and each stops at its first.
- `help:` lines suggest a fix: a name spelled alike, the conversion between two integer
  types, the `import` for a name that a library package declares, what Clever writes for a
  construct of another language (`fn`, `struct`, `let`, `x++`, `as`, `c ? a : b`). The table
  of help lines is in SPEC-v3 §7.10.

`clever lsp` publishes the same errors to the editor, each underlining the token it names.

## Native code: `clever c -g`

```
clever c -g prog.clvr --exe -o prog     # a debug executable of main(io: Io)
clever c -g prog.clvr -o prog.c         # or just the C, to build yourself with -g
```

`-g` puts a `#line N "prog.clvr"` before every line of C that a statement of the program
produces, turns the Flow optimizer off (each statement keeps its own code), and with `--exe`
compiles with `-g -O0`. Clang's DWARF then maps the machine code to `.clvr` lines:

```
$ lldb ./prog
(lldb) b prog.clvr:6              # break at a line of the Clever source
(lldb) run
(lldb) next                      # step one Clever statement
(lldb) frame variable            # the locals
(uint64_t) v1_acc = 0
(uint64_t) v2_i = 1
(lldb) bt                        # frames name prog.clvr lines
```

- **Locals** are C variables named `v<N>_<name>`: `v1_acc` is the Clever `acc`. A
  shadowed name has a second id (`v4_x` and `v9_x`). Temporaries the compiler made are
  `v<N>_t`. Records and arrays are byte buffers of the Flow layout (SPEC-v1 §1.3).
- **Functions** are C functions `clv_f<k>_<name>` (an `export fun` keeps its own name);
  `b clv_f0_sumTo` stops at its first statement. `main(io: Io)` is `clever_main`.
- **Traps** are `__builtin_trap()` at the statement that checks: a debugger stops on
  the Clever line of the overflow, the out-of-bounds index or the division by zero.
- Code that is no statement's (function prologues, the runtime) maps back to the C file,
  which `-g --exe` keeps beside the executable (`prog.c`; without `-g`, `--exe` removes it
  unless `--keep-c` is given).
- gdb reads the same DWARF (tested with lldb only).

## WebAssembly: `clever wasm -g`

The module is built from the same `#line` C, with `-g -O1`: it has DWARF sections
(`.debug_line`, `.debug_info`, ...) and a `name` section, so stack traces name the
functions, and a DWARF-aware debugger (Chrome DevTools with the C/C++ DWARF extension,
lldb's wasm support) shows `.clvr` lines. (`-O1` rather than `-O0`: unoptimized wasm32
code uses much more of the shadow stack, and deep recursion overflowed it.) Its frames are
still larger than an optimized build's, so a module with recursive functions gets a shadow stack of
at least 1 MiB instead of 64 KiB, and its memory starts that much larger. A recursion that is
too deep for it traps, as without `-g`.

## JavaScript: `clever js -g`

The module ends in an inline source map (`//# sourceMappingURL=data:...`) that maps
every line of each statement's JS to its `.clvr` line. Node shows it with
`--enable-source-maps`:

```
$ node --enable-source-maps run.mjs
CleverTrap: trap: division by zero
    at f1_boom (/path/to/trap.clvr:10:1)
```

Browsers' devtools read the same map. Only lines are mapped (every column is 1).

## What is tested

`tests/debug/run.sh` (a `tests/run.sh` section): the `#line` directives; a `-g` executable
prints what `clever run` prints; under lldb a breakpoint at a line, two `next`s through a
loop, the locals before and after an iteration, the backtrace and a trap's line; the JS
trap's stack trace; the wasm DWARF and names; and the whole differential run built with
`-g` (`tools/difftest.py --debug-info`: C, wasm, JS) gives the same answers.

## Not built

- Clever names for locals and functions in the debug information (the C names above),
  and pretty-printers for records, enums and `Bytes`.
- Column information (`#line` has none; the source map maps column 1).
- `-g` with the Flow optimizer on, and `clever profile` attribution by line (§6.6).
