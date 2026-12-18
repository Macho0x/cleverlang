# Proof status

Every `law` in the repository and how it is discharged. This is the ledger that
`proofs/check.sh` compares with the models; the summary is [docs/verification.md](../verification.md). Two checkers exist (SPEC-v3 §9):

* **proven**: `proof by lean: …`, Lean tactic text checked by Lean's kernel against the
  generated Lean model (`clever lean`, core Lean 4.34, no Mathlib);
* **kernel**: a Clever proof (`proof by bv`, or a script of the tactics of SPEC-v3 §9.3:
  `rewrite`, `simp`, `use`, `cases`, `induction`, `decide`, ...), checked by Clever's own
  kernel (`Clever/Kernel/`): the claim is translated from the elaborated Core with every call
  unfolded; `bv` bit-blasts it, CaDiCaL refutes its negation and the kernel checks the LRAT
  certificate with Lean's verified checker; the other rules (laws used as lemmas,
  instantiation, rewriting, case splits, induction over a word, evaluation) are proved sound
  in Lean. `clever prove` reports `proven (clever kernel)`. The Lean model states these laws
  as the axioms `kernel.L` (they are not Lean proofs); a Lean proof may use them, and
  `clever prove` then requires the kernel to have proved each one it uses.

  **What a kernel law is about.** For a law over words and Booleans (the word kernel), the
  translation from Core is proven (`Clever/Kernel/FromCoreSound.lean`: `law_valid`,
  `ensures_valid`): a valid kernel claim is true in `CoreSem`, the total semantics of scalar
  Core (`Clever/Kernel/CoreSem.lean`), for every argument, traps included. `CoreSem` itself is
  tested against the interpreter (`clever kernel diff`), not proven. For a law over data (the
  data kernel, message `script (data)` / `auto (data)`) the translation `Rec/FromCore.lean`
  is tested (`clever kernel rec-diff`), not proven. `clever prove F --via lean` proves the
  kernel laws of `F` a second time in Lean, against the model, and fails if Lean refutes one
  (SPEC-v3 §9.7, K4).

A law with no `proof by` is emitted as `theorem … := by sorry`; `proofs/check.sh` allows that only for
laws listed here as **sorry**.

`proofs/check.sh` keeps the first table honest: it fails if the model's set of `sorry` laws
differs from the rows marked **sorry** below, if `clever prove` does not report every
**kernel** row `proven (clever kernel)`, if a law has no row, or if a proved law depends on any
axiom other than `propext`, `Classical.choice`, `Quot.sound` and the `kernel.L` of **kernel**
rows (so: no `sorryAx`, and no `bv_decide`/native-code axioms). The workflow is in `proofs/README.md`.

Notation: p = 2^64 - 2^32 + 1 (`P`). "canonical" means `< p`. Laws whose claim is
`a >= P || b >= P || …` require the claim (including "does not trap") only for canonical
a, b, because `||` short-circuits in Clever and in the model.

## `examples/goldilocks_laws.clvr` (field code copied verbatim from `examples/goldilocks.clvr`)

| law | status | statement | method |
|---|---|---|---|
| `canon_lt` | **kernel** | `canon(x) < P` for every U64 x | `bv` |
| `canon_idem` | **kernel** | `canon(canon(x)) == canon(x)` for every U64 x | `bv` |
| `mulHi_spec` | **kernel** | `mulHi(a, b) == (a * b) >> 64` in U128, i.e. ⌊a·b / 2^64⌋ over Nat, every a, b | `bv` |
| `add_spec` | **kernel** | canonical a, b: `add(a, b) == (a + b) mod p` over Nat, and `add` does not trap | `bv` |
| `add_lt` | **kernel** | canonical a, b: `add(a, b) < P` | `bv` |
| `sub_spec` | **kernel** | canonical a, b: `sub(a, b) == (a + (p - b)) mod p` over Nat, and `sub` does not trap | `bv` |
| `sub_lt` | **kernel** | canonical a, b: `sub(a, b) < P` | `bv` |
| `reduce128_spec` | proven | every lo, hi: `reduce128(lo, hi) == (hi · 2^64 + lo) mod p`, and it does not trap | split + Nat translation + `omega`, with 2^96 ≡ -1 folded by an explicit quotient |
| `mul_spec` | proven | every a, b (canonical or not): `mul(a, b) == (a * b) mod p` over Nat, no trap | `reduce128_spec` + `mulHi` / low-word recombination (`omega`) |
| `mul_lt` | **kernel** | every a, b: `mul(a, b) < P` | `bv` |

Eight are proven by the Clever kernel (`bv`) and two by Lean (`reduce128_spec`, `mul_spec`:
their 128-bit reduction mod p is out of reach of bit-blasting, CaDiCaL does not refute
`reduce128_spec` in 10 minutes). Before SPEC-v3 §9 all ten had Lean proofs (in git
history); the kernel now proves the same eight statements. The model checks in about 3 s and
the kernel laws in about 3 s (`proofs/check.sh`).

Notes on what is and is not claimed:

* `add` and `sub` are only specified for canonical inputs. That is not a weakness of the
  proof: for non-canonical inputs `add` really traps (`add(2^64-1, 2^64-1)`: the carry branch
  overflows the checked `+`), which `examples/goldilocks_laws.expect` checks (interpreter and
  Lean model; the file has no exports, so C and wasm do not run it).
* `mul` / `reduce128` are proven for **all** U64 inputs, which is stronger than the
  canonical-input statement that was asked for.
* "over Nat" is stated in U128 inside the Clever law (Clever has no Nat type). No U128
  operand in these laws can wrap (a + b, a + (p - b) and a · b are all < 2^128), and the
  proofs translate both sides to `Nat` with `BitVec.toNat`, so the theorems Lean checks are
  the Nat statements. For `sub` the Nat form is `(a + (p - b)) mod p`, the truncation-free
  way to write `(a - b) mod p`.
* The laws are about the model emitted by `Clever/Backend/LeanModel.lean`. That the model
  means the same as the interpreter, and that the C / wasm backends agree with the
  interpreter, is checked by differential tests (`tests/run.sh`, which also runs this file
  through all targets), not proven.
* `exp7` and `pow` have no laws yet.

## `examples/poseidon2_lazy.clvr` (noncanonical Goldilocks Poseidon2; laws in the source)

The kernel keeps any U64 as a representative of its residue mod p and canonicalizes only at the
exports. These laws are stated next to the code that ships (no copy) and proved against the
model `clever lean` emits for the file. "≡" below means equal mod p, stated in the law as
`f(..).toU128() % P.toU128() == exact % P.toU128()`, where the exact side cannot wrap in U128.

| law | status | statement | method |
|---|---|---|---|
| `canon_spec` | proven | every word x: `canon(x) == x mod p` (so canonical), no trap | split + `omega` |
| `addRaw_spec` | proven | every a, b: `addRaw(a, b) ≡ a + b` | carry cases to Nat, `omega` with an explicit multiple of p |
| `addRoundConstant_spec` | proven | every a, canonical b: `addRoundConstant(a, b) ≡ a + b` | as `addRaw` (one carry fix suffices because b < p) |
| `addReduced_spec` | proven | if a ≡ w and w + b fits in U128, then `addRaw(a, b) ≡ w + b` | `addRaw_spec`, `Nat.mod_add_mod` |
| `reduceRaw_spec` | proven | every lo, hi: `reduceRaw(lo, hi) ≡ hi · 2^64 + lo` | split hi = 2^32·q + r, borrow/carry cases, `omega` with witness q·(2^32+1) + r ± 1 |
| `mulRaw_spec` | proven | every a, b: `mulRaw(a, b) ≡ a · b` | `reduceRaw_spec` + hi:lo of the exact product |
| `exp7Raw_spec` | proven | every x: `exp7Raw(x) ≡ x^7`, the right side computed as seven exact products each reduced mod p | `mulRaw_spec` + `Nat.mul_mod` |
| `reduceSmall_spec` | proven | every lo and hi < 2^32: `reduceSmall(lo, hi) ≡ hi · 2^64 + lo` | hi · 2^64 ≡ hi · (2^32 - 1), one carry case, `omega` |
| `reduceWS_spec` | proven | every v < 2^96: `reduceWS(v) ≡ v` | `reduceSmall_spec` on the two halves |
| `reduceW_spec` | proven | every 128-bit v: `reduceW(v) ≡ v` | `reduceRaw_spec` on the two halves |
| `mat4_bound` | proven | every x0..x3: each output of the 4x4 block M4 is at most 7 · (2^64 - 1) (its sums do not wrap) | to Nat, `omega` |
| `extLane_spec` | proven | y, c < 2^70, every a: `y + c + a` does not wrap and `extLane(y, c, a) ≡ y + c + a` | `reduceWS_spec` |
| `extLane_constant_placement` | proven | y, c < 2^70: `extLane(y, c, a) ≡ addRaw(extLane(y, c, 0), a)` | `extLane_spec`, `addReduced_spec` |
| `extLinearAdd_spec` | proven | every state s, constants a and lane i < 12: lane i of `extLinearAdd` ≡ lane i of M_E s + a, M_E = circ(2 M4, M4, M4) as in the Poseidon2 paper | the twelve lanes as `extLane` of exact M4 sums (`mat4_bound`, `extLane_spec`), then a linear identity per lane (`grind`) |
| `intLane_spec` | proven | d < p, base < 2^70, every x: `d · x + base` does not wrap and `intLane(x, d, base) ≡ d · x + base` | `reduceW_spec` |
| `intLane0_spec` | proven | rest < 2^70, every y, rc: `(DIAG[0] + 1) · y + rest + rc` does not wrap and `intLane0(y, rest, rc) ≡` it | `reduceWS_spec` for rest + rc, `reduceW_spec` for the sum |
| `intLane0_constant_placement` | proven | rest < 2^70: `intLane0(y, rest, rc) ≡ addRaw(intLane0(y, rest, 0), rc)` | `intLane0_spec` for exactness, then `addReduced_spec` |
| `intRound_lanes` | proven | every s, y, rc and lane i < 12: lane 0 of `intRound` is `intLane0(y, rest, rc)`, lane i ≥ 1 is `intLane(s[i], DIAG[i], rest + y)`, rest the sum of lanes 1..11 | the twelve writes, case by case |
| `restSum_spec` | proven | every s, y: rest ≤ 11 · (2^64 - 1) and the sum y + s1 + ... + s11 of the specification equals rest + y | to Nat, `omega` |
| `diag_lt` | proven | every `DIAG[i]` is < p | `decide` per lane |
| `intRound_spec` | proven | every s, S-box output y, rc and lane i < 12: lane i of `intRound` ≡ DIAG[i] · t_i + (t_0 + ... + t_11) (+ rc on lane 0), t = (y, s1, ..., s11), and that value does not wrap | `intRound_lanes`, `restSum_spec`, `diag_lt`, `intLane_spec`, `intLane0_spec`; lane 0 uses (DIAG[0] + 1) · y = DIAG[0] · y + y |
| `row_spec` | proven | r < 4 and i < 12: `row(t, r)[i] == t[12*r+i]`, with neither read trapping | induction on the write loop, checked index arithmetic |
| `round_constants_lt` | proven | every entry in the emitted initial, internal and terminal tables is < p | `decide` on table entries, then index membership |

The linear layers sum each lane exactly in U128 and reduce once; the laws from `reduceSmall_spec`
on carry the bounds that make this sound (no U128 sum wraps, the small reduction only sees
values below 2^96). With `exp7Raw_spec` (the S-box) and `addRoundConstant_spec` they cover
the arithmetic in `permuteLazy`.

None uses `sorry`; all depend only on `propext`, `Classical.choice`, `Quot.sound`. The model
checks in about 10 s and 1 GB. Nine mutants (canon with `>`, addRaw without its second carry,
reduceRaw without its borrow fix or its 2^96 term, exp7Raw computing x^6, reduceSmall without its
carry fix, a wrong M4 coefficient, the external layer using the wrong column sum, intRound
missing y in the base of lanes 1..11) each break a proof (`proofs/check.sh`).
`Clever/Tests/LazyFieldProofs.lean` proves the same contracts on hand-written Nat models
(including `exp7Raw_correct : exp7Raw x ≡ x^7`), and `Clever/Tests/LazyFieldConstants.lean`
proves every round constant is < p (the precondition of `addRoundConstant_spec`).

The placement laws give the same residue with the next constant fused or added after
reduction. The lazy bounds start with arbitrary U64 words, so they include every canonical
input. `proofs/check_poseidon2_loops.sh` checks the emitted models and axiom use, including
`Poseidon2.loopSimulation`. That lemma lifts a relation preserved by one pair of successful
loop steps to two completed loops with shifted indices.

**The whole permutation is proven** (2026-11-22, `proofs/poseidon2_loops.lean`, checked by
`proofs/check_poseidon2_loops.sh` against the models of both files):

| theorem | status | statement | method |
|---|---|---|---|
| `Poseidon2.permute_equiv` | proven | for every canonical state `s` (all lanes < p), `Canonical.permute s` (`examples/poseidon2.clvr`) and `Lazy.permuteLazy s` both succeed through all 4 + 22 + 4 rounds, the canonical result is canonical, and every lane of the lazy result is congruent mod p to the canonical lane (so `canon` of it, what `perm_chain_out_fast` returns, is the canonical lane) | `loopSimulation` with `stepE` (initial rounds 0..2 against lazy 1..3, terminal likewise) and `stepI` (internal 0..20 against lazy 1..21), the phase boundaries applied directly; axioms `propext`, `Classical.choice`, `Quot.sound` |
| `Poseidon2.stepE`, `Poseidon2.stepI` | proven | the step theorems: if the canonical state is normalized and the lazy state projects to it plus the current round's constants, both round bodies succeed, the new canonical state is normalized and the new lazy state projects to it plus the next round's constants | `stepE_core` / `stepI_core`: the canonical round (exact) and the lazy lane laws below |
| `c_add`, `c_reduce128`, `c_mul`, `c_exp7` | proven | the canonical field code of `examples/poseidon2.clvr` is `x mod p` and does not trap (on canonical inputs for `add`; `reduce128` is the proof of `reduce128_spec` in `examples/goldilocks_laws.clvr`, the same FIELD code) | carry cases, `omega` |
| `c_extLinear`, `c_intLinear`, `c_extRound`, `c_intRound` | proven | the canonical layers are M_E = circ(2 M4, M4, M4) and M_I = diag(DIAG) + 1 mod p, lane by lane, and the rounds add the constants and apply x^7 | `mat4` per block, the lane loops by induction (`c_lane_loop`, `c_fold_add`), a linear identity per lane (`omega`) |
| `lz_ext`, `lz_int`, `lz_exp7`, `lz_arc`, `lz_row` | proven | the lazy layers in numbers: lane k of `extLinearAdd s a` ≡ (M_E s)_k + a_k, of `intRound s y rc` ≡ (M_I t)_k (+ rc on lane 0) with t = (y, s1..s11), `exp7Raw x` ≡ x^7, `addRoundConstant a b` ≡ a + b (b < p), `row t r` is row r | from the lazy laws above (`extLinearAdd_spec`, `intRound_spec`, `exp7Raw_spec`, `addRoundConstant_spec`, `row_spec`); `meCoef` evaluated by `decide` |

The phase boundaries: the fourth initial round pairs with the lazy S-box and M_E carrying the
first internal constant in lane 0; the last internal round with the lazy round whose next
constant is 0, followed by the separate `addRoundConstant` of the first terminal constants;
the last terminal round with the lazy S-box and M_E with zero constants. The proof file checks
in about 15 s.

The direct model proofs check with Lean's kernel. They are a separate Lean file, not law
text: the `clever prove --via lean` audit rejects automatically generated equation
declarations such as `Model.loopNat.eq_def` and `Model.meCoef.eq_1`, which the loop proofs
need, so `permute_equiv` is checked by `proofs/check_poseidon2_loops.sh` (Lean's kernel and the
axiom audit), not by `clever prove`. Not proven: that the C, wasm and JS backends compute
the models (tested: the canonical and lazy code are checked against the recorded vectors).

## `lib/crypto/sha256.clvr` and `lib/crypto/sha512.clvr` (SHA-2, laws in the source)

Each file has the compression function twice: `specCompress`, written from FIPS 180-4 as
printed (64- or 80-word schedule, working variables that shift, `specCh` / `specMaj` /
`specBigSigma*` / `specSmallSigma*` with rotations spelled as two shifts), and `compress`,
the one that ships (16-word rolling schedule, renamed variables, cheaper `ch` / `maj`,
`rotr`), plus `compressHw`, the one the exports use since the hardware intrinsics landed
(SPEC-v1 §8: the same compression function built from `sha256Rounds4` / `sha256Sched4` or
`sha512Rounds2` / `sha512Sched2`, which are the Arm SHA2 / SHA512 instructions on a C target
that has them and their reference bodies in `Clever/Prelude/hw.clvr` everywhere else; the
scalar `compress` stays as the portable reference, exported as `sha256_portable` /
`sha512_portable`). The laws tie each optimized piece to its specification-style
definition for all inputs. The same ten laws exist in both files (32-bit words in one,
64-bit in the other).

| law | status | statement | method |
|---|---|---|---|
| `ch_spec` | **kernel** | `ch(x, y, z) == specCh(x, y, z)`: `z ^ (x & (y ^ z))` is `(x & y) ^ (~x & z)` | `bv` |
| `maj_spec` | **kernel** | `maj(x, y, z) == specMaj(x, y, z)`: `(x & y) \| (z & (x \| y))` is `(x & y) ^ (x & z) ^ (y & z)` | `bv` |
| `bigSigma0_spec`, `bigSigma1_spec` | **kernel** | Σ0, Σ1 written with `rotr` equal (4.4), (4.5) / (4.10), (4.11) written with shifts | `bv` |
| `smallSigma0_spec`, `smallSigma1_spec` | **kernel** | σ0, σ1 likewise, (4.6), (4.7) / (4.12), (4.13) | `bv` |
| `schedule_spec` | **kernel** | the rolling-window schedule word equals `σ1(W[t-2]) + W[t-7] + σ0(W[t-15]) + W[t-16]` | `bv` (operands of `+%` put in one order first) |
| `round.ensures.0` | proven | `round(a..h, kw)` returns `(d + T1, T1 + T2)` with `T1`, `T2` of §6.2.2 / §6.4.2 step 3 built from the `spec*` functions: the two values the standard assigns to `e` and `a` | Lean: the `ch`, `maj`, Σ facts re-proved inside the proof (bit cases, `rfl`), then rewriting |
| `compress_spec` | proven | every output word of `compress(st, blk)` equals that of `specCompress(st, blk)`, for every state and block | Lean, uses `round.ensures.0` and `schedule_spec` (kernel): both loops as folds, the specification's schedule written once per word (`foldNat_writeOnce`), each pass of eight renamed rounds simulating eight shifting rounds with the window holding W[8i-16 .. 8i+7] mod 16 (`foldNat_sim`), every pass checked symbolically (below) |
| `compressHw_spec` | proven | every output word of `compressHw(st, blk)` equals that of `compress(st, blk)`, the intrinsics being their reference bodies | Lean, uses `compress_spec` and the kernel laws for Σ / σ: the hardware path equals `specCompress` as a function; each pass of four `sha256Rounds4` (eight `sha512Rounds2`) simulates sixteen rounds, the 4 (8) message vectors holding W[16i .. 16i+15]; the block's bytes load as `loadBe32`/`loadBe64`, the vector stores are the eight additions (below) |

Per file, seven laws are proven by the Clever kernel, `round.ensures.0`, `compress_spec` and
`compressHw_spec` by Lean, using only `propext`, `Classical.choice`, `Quot.sound` and the kernel
laws `schedule_spec`, `bigSigma*_spec`, `smallSigma*_spec` (`clever prove`'s audit; no
`bv_decide`, no native code). No law of either file is `sorry`. `python3 tests/crypto/sha2_proofs.py`
(also run by `proofs/check.sh`) checks these statuses and that fourteen planted one-token bugs per
file each break a proof: a wrong operator in `ch` or `maj`, a wrong rotation or shift count in
each Σ / σ, the wrong window word in `schedule`, `T2` for `T1` in `round`, three in the loop
structure of `compress` that no per-piece law sees (a wrong window index in the schedule step, the
schedule starting a pass late, a round fed the wrong constant), and three in the hardware path
(a constant block of the wrong rounds, a schedule intrinsic fed the wrong vector, a state half
added to the wrong vector).

`compressHw_spec` is the same kind of proof: `sha256CompressHw` (`sha512CompressHw`) equals
`specCompress` as a function, so with `compress_spec` it equals `compress`. Its four (five)
passes are related to the specification's rounds by `foldNat_sim`, sixteen rounds per pass, the
invariant being that the message vectors hold the specification's words W[16i .. 16i+15]; one
`sha256Rounds4` is four rounds and one `sha512Rounds2` two (`hwSha*Round` is the specification's
`T1`/`T2`, the Σ laws from the kernel), a `sha256Sched4`/`sha512Sched2` lane is `specSchedule`
of the window, `Vec.loadBe` of the block is `loadBe32`/`loadBe64` of its bytes, and the vector
stores into the chaining value are the specification's eight additions. The model checks the
SHA-256 file in about 45 s and the SHA-512 file in about 3 min.

`compress_spec` is a whole-algorithm proof: `compress` and `specCompress` are equal as functions
(`compress st blk = specCompress st blk`), from which the per-word law follows. The model's loops
are folds (`loopNat_yield`, `foldNat` in the model prelude, SPEC-v3 §9.7); the specification's
64- or 80-word schedule is characterised by `foldNat_writeOnce` (word t is `specSchedule` of the
words below it, the first sixteen are the block's); `foldNat_sim` relates the eight or ten passes
of `compress` to the rounds of the specification, eight per pass, with the invariant that the
16-word window holds the specification's words W[8i-16 .. 8i+7] at their index mod 16. Each pass
is then checked on symbolic working variables and a symbolic schedule: the window update gives
the next eight words, the eight renamed rounds give what eight shifting rounds give. The model
checks in about 45 s (SHA-256) and 75 s (SHA-512), most of it Lean's kernel.

What is and is not claimed:

* **No trap.** `compress`, `specCompress` and every helper are modelled as pure functions
  (no `Except` in their Lean type): the elaborator's range analysis removed every check, so
  for these functions "does not trap" is a property of the model's type, not a separate
  law. The rules of that analysis are proven sound in Lean (`Clever/Core/RangeProofs.lean`,
  see *Compiler proofs* below); what remains trusted is listed there (chiefly that the
  evaluator fragment the proofs use transcribes `Eval.evalE`, and that Elab attaches
  intervals only to fresh immutable bindings).
* **The hardware path is proven only through the intrinsics' reference bodies**
  (`compressHw_spec` is about the model, in which `sha256Rounds4` .. `sha512Sched2` are the
  bodies in `Clever/Prelude/hw.clvr`). That the Arm instruction computes the reference body is
  **assumed** and listed by `clever trust` (SPEC-v1 §8.4); it is tested: the NIST vectors run
  through `sha256` / `sha512` (the hardware path) next to `*_portable` and `*_spec` on every
  backend, and on arm64 C once with the instructions and once with `-DCLEVER_NO_HW`
  (tests/crypto/sha2_kat.py); and each intrinsic's instruction is compared with its reference
  body and an independent Python model on 10,000 random inputs (tests/hw/check.py).
* **Not proven: that the specification-style code is FIPS 180-4.** It is written to be read
  against the standard, and it is tested against the NIST CAVP vectors (ShortMsg, LongMsg,
  Monte Carlo) and Python's hashlib. The `K` and `IV` tables are checked against values
  computed from the primes (`tools/crypto/sha2_expect.py --consts`).
* **Not proven: padding and the streaming functions** (`finish`, `sha*_update`,
  `sha*_final`). Tested: every message is hashed one-shot and through five different ways
  of cutting it into `update` calls, and the context bytes after each step are compared
  with an independent Python model.
* Compiler and backend correctness, as everywhere in this file, is tested, not proven, except
  for the parts *Compiler proofs* below lists.

## `lib/crypto/mlkem768.clvr` (ML-KEM-768 field arithmetic and compression, laws in the source)

The reductions and the compression functions of ML-KEM-768 (q = 3329) are stated for every
input in their range. Five are proven by the Clever kernel (`bv`); `fqShoup_spec` and
`fqMontRed_spec` (whose products CaDiCaL does not refute in 60 s) by translating the words to
`Nat` (`toNat` lemmas) and `omega`, with the products of two variables and the quotients
named explicitly where `omega` needs them.

| law | status | statement | method |
|---|---|---|---|
| `fqCsub_spec` | **kernel** | `fqCsub(x) == x % q` for every `x < 2q` (the masked conditional subtraction) | `bv` |
| `fqBarrett_spec` | **kernel** | `fqBarrett(x) == x % q` for every 16-bit `x` | `bv` |
| `fqShoup_spec` | proven | for every 16-bit `a`, every `w < q` and `ws = floor(w 2^16 / q)`: `fqShoup(a, w, ws) < 2q` and `fqShoup(a, w, ws) == a w (mod q)` | Shoup's bound: `2^16 (a w - t q) = q (a ws mod 2^16) + a (w 2^16 mod q) < 2^17 q` |
| `fqMontRed_spec` | proven | for every `x < 2^16 q`: `fqMontRed(x) < 2q` and `fqMontRed(x) 2^16 == x (mod q)` | `x + m q` is divisible by `2^16` because `q * 3327 = -1 (mod 2^16)` |
| `compress10_spec`, `compress4_spec`, `compress1_spec` | **kernel** | for every `x < q`: the multiply-shift computes `Compress_d(x) = floor((2^(d+1) x + q) / 2q) mod 2^d` (FIPS 203 §4.2.1), d = 10, 4, 1 | `bv` |

The Lean proofs use only `propext`, `Classical.choice` and `Quot.sound` (`clever prove`'s
audit). `python3 tests/crypto/sha2_proofs.py mlkem768` (run by `proofs/check.sh`) checks
the statuses and that seven planted bugs (the wrong constant in `fqCsub`, `fqShoup`,
`fqBarrett` and `fqMontRed`, an off-by-one rounding constant or multiplier in each
compression) each break a proof.

Not proven: the NTTs, the lazy-reduction bounds between butterflies, decompression, the
byte encodings and the KEM itself. These are tested: `tests/models/crypto/mlkem768_ref.py`, a
textbook FIPS 203 model that reproduces all 80 NIST ACVP ML-KEM-768 vectors, supplies the
expected values for every backend. Secret-dependent values across the field reductions, NTTs,
noise sampling, compression, and KEM keygen/encaps/decaps are now typed with `Secret<..>`
and verified constant-time by `clever secrets` (with explicit `declassify` only at public
ciphertext/encapsulation-key/rejection-bit boundaries).

## `Eq.lawful` and the `Eq` laws (SPEC-v3 §3.4; every program with `Eq` impls)

The `Eq` trait (`Clever/Prelude/ord.clvr`) states `reflexive`, `symmetric` and `transitive` for
every impl. Which impls prove them:

| impls | `Eq.lawful<T>` | `reflexive`, `symmetric`, `transitive` | method |
|---|---|---|---|
| `Bool`, `U8` .. `U128` | not stated | **kernel** | `bv` (`law .. proof by bv` in the impl) |
| `I8` .. `I128` | proven | proven | `clever_eq_laws` (`law .. proof by lean:` in the impl) |
| derived (`@derive(Eq)`) on a non-generic record or enum whose fields are integers, `Bool` or such types | proven | proven | the impl's laws get `proof by lean: clever_eq_laws` from `Core.Derive` |
| derived on a generic, recursive or other type; written by hand | not stated | tested (`clever test`) | |
| `String`, `Bytes` (`Clever/Prelude/ord_text.clvr`) | not stated | **proven** (2026-11-22, `proof by lean: clever_text_laws` in the impls; `clever prove` reports all six of each `proven`, axioms `propext`, `Classical.choice`, `Quot.sound`, for example in `clever prove lib/std/hash.clvr`: 94 of 94). Also tested (`tests/std/run.sh`, 60 generated inputs each, and every law on strings of up to 3 letters of "ab", equal about 1 pair in 9: `tiny_text_eq_ord`, `tiny_bytes_eq_ord` in `tests/cases/std_collections.clvr`) | Lean, against the model: the model's `==` of the bytes (the word loop of `Core.Elab.bufCompareSyntax`: little-endian words, then the overlapping last word, or a byte loop below 8 bytes) is `.ok (decide (clvText a = clvText b))` and its `compareTo` (big-endian words, then bytes, then the lengths) the lexicographic order `clvLex` of the bytes (`clvTextEq_spec`, `clvTextCmp_spec` in `preludeText` of `Clever/Backend/LeanModel.lean`); `clvText a` is the first `size mod 2^64` bytes, as the model's lengths are `UInt64.ofNat size`. `clever_text_laws` rewrites the impls' `eq` and `compare` with these facts (each impl's body is, by `rfl`, the definition the fact is about, so a change in the lowering makes the proof fail) and closes each law with a fact about lists (`clvLex_eq_iff`, `clvLex_swap`, `clvLex_trans`). Not claimed: that the C, wasm and JS lowerings of `==` and `compareTo` match the model (tested) |

`Eq.lawful<T>` is stated by the Lean model, not in Clever: `∀ a b, Eq.eq<T>(a, b) = .ok (decide (a = b))`,
i.e. `eq` does not trap and is equality (Lean's `LawfulBEq`). The model proves it by splitting
`a` and `b` into constructors, unfolding `eq` and rewriting the fields' own `Eq.lawful`;
`clever_eq_laws` (a tactic of the model prelude) proves the three laws from it. `clever prove`
reports both as `proven` (Lean, axiom audit: propext and Quot.sound only).
`python3 proofs/eq_lawful.py` (run by `proofs/check.sh` and by `tests/run.sh`) checks the
statuses on `tests/cases/derive_eq_lawful.clvr` (records, an enum with a record payload, a
record nesting both, an empty record, the signed impls) and plants three one-token bugs in a
hand-written impl that claims the same proofs (an equality that ignores a field, a `!=`, an
`||`): each makes a law fail. Not claimed: that `Core.Derive` writes the `eq` it documents
(the proofs are about the `eq` it wrote, whatever it is), and the `Ord` laws of derived and
hand-written impls (tested).

The `Ord` laws (`consistent`, `antisymmetric`, `leTransitive`, `Clever/Prelude/ord.clvr`) of the
prelude impls for `Bool`, `U8` .. `U128` and `I8` .. `I128` are **kernel** (`law .. proof by
simp` in the impl, the data kernel: `compare` returns the enum `Ordering`; 33 laws, tested
only before 2026-11-15). `clever prove` reports them `proven (clever kernel)` in every program
that includes the prelude (`tests/kernel/data.clvr` is one). The `Ord` laws of `String` and
`Bytes` (`compare` over the built-in `compareTo`) are **proven** in the Lean model since
2026-11-22 (`clever_text_laws`, the row above): every program that names `String` or `Bytes` as
a type argument includes them, and `clever prove` lists the six laws of each as `proven` (12 in
all, for example in `clever prove lib/std/hash.clvr`; until 2026-11-22 they were `unproven`); they
and the three `Eq` laws are also tested by `tests/std/run.sh` since 2026-11-17 (until then the
prelude's comment called them tested, but no test named them).

## Imperative and heap code (`tests/kernel/imperative.clvr`, data kernel, SPEC-v3 §9.7)

`&mut` parameters by state passing, early `return`, loops, arrays and `Bytes` as lists, in
the data kernel (`proof by` scripts, `clever prove` reports `proven (clever kernel)`):

| law | status | statement | method |
|---|---|---|---|
| `bumpAdds` | **kernel** | a `&mut` update and the result of the same call | `simp` |
| `twoWrap` | **kernel** | two `&mut` values (a word and a `Buf`) and a `Bool` result | `simp` |
| `clampLe` | **kernel** | an early `return` bounds the result | `simp` |
| `sumKnown`, `whileKnown`, `firstKnown`, `breakKnown` | **kernel** | a `for` over `b.len`, a `while` with a measure, `return` inside a loop, `break`: closed claims | `decide` |
| `idxSmall` | **kernel** | an index below the length of an array literal | `simp` |
| `loadKnown` | **kernel** | `loadLe16` of two bytes | `decide` |
| `pushLen` | **kernel** | `push` adds one to the length, every `Bytes` | `induction b; simp` |

Planted and refused in the same file: `bumpForgot`, `clampLt`, `whileWrong`, `firstWrong`,
`idxAll` (index 4 of four traps), `loadPast` (a load past the end traps), `pushSame`, and `ifCondTraps`, `ifCondTrapsStmt`, `ifCondTrapsRet` (an `if` whose branches agree still traps in its condition: a fault of the translation, fixed).

**Tested, not proven** (they translate: the heap laws of `lib/std` except the float ones):
the tested laws of `lib/std` (the section `lib/std` below has each one). Each runs a loop over a
run-time bound; loop `invariant`s exist since 2026-11-15 (SPEC-v3 §9.7) and prove `lib/std`'s
searches, but none has been written for these loops yet. `lib/std/json.clvr`'s laws read `F64`.
(The 15 laws of `apps/kv` were in this list too; `apps/kv` moved to its own repository
on 2026-12-03.)

## `lib/std` (the standard library, SPEC-v3 §17; laws in the source)

Every law of every module, with the verdict `clever prove lib/std/<module>.clvr` gives on this
tree (2026-11-17), and the important properties that have no law yet. Status words:
**kernel** = `proven (clever kernel)`; proven = Lean, against the model of this exact source;
tested = `clever test` on generated inputs (`tests/std/run.sh`, 60 per law) and, for most,
chosen inputs on every target (`tests/cases/std_*`); **unstated** = no law exists. `tests/std/run.sh`
fails if a law of `hash`, `hashmap`, `collections`, `strings` or `time` that has a `proof by` is not
reported proven. Like every row in this file, a proof is about the Lean model or the kernel's
translation of the Core (the data kernel's translation is tested, `clever kernel rec-diff`);
Lower and the C, wasm and JS backends are tested.

Summary (laws in the module; the prelude's `Eq`/`Ord` laws and loop invariants not counted):

| module | laws | kernel | Lean | tested | before 2026-11-17 |
|---|---|---|---|---|---|
| `hash.clvr` | 11 | 9 | 2 | 0 | the same |
| `hashmap.clvr` | 33 (+5 in `tests/cases/std_hashmap.clvr`) | 30 | 2 | 6 | 16 kernel, of which 3 checked the wrong table |
| `collections.clvr` | 17 | 2 | 0 | 15 | 4 tested |
| `strings.clvr` | 43 | 14 | 0 | 29 | 2 kernel, 9 tested |
| `base64.clvr` | 5 | 2 | 0 | 3 | 3 tested |
| `time.clvr` | 2 | 0 | 1 | 1 | 2 tested |
| `json.clvr` | 2 (+4 derived `Codec<Json>` laws in `tests/cases/std_json.clvr`) | 0 | 0 | 6 | the same |
| `math.clvr` | 4 | 0 | 0 | 4 | the same |
| `path.clvr` | 8 | 0 | 0 | 8 | the same |
| `io.clvr` | 5 | 0 | 0 | 5 | the same |
| `log.clvr` | 1 | 0 | 0 | 1 | the same |
| `floattext.clvr`, `bignum.clvr`, `algebra.clvr`, `unsafe_buf.clvr` | 0 | | | | |

### `hash.clvr`

| law | status | statement | method |
|---|---|---|---|
| `hash_xs32_inv`, `hash_xs29_inv`, `hash_xs29_inv2` | **kernel** | the xorshift steps of the finalizer and their inverses undo each other | `bv` |
| `hash_mul_inv`, `hash_mul_inv2` | proven | `*% M` and `*% M⁻¹` undo each other | Lean: `UInt64.mul_assoc`, `M · M⁻¹ = 1` by `decide` |
| `hash_fin_inv`, `hash_fin_inv2` | **kernel** | `hashUnfin ∘ hashFin = id = hashFin ∘ hashUnfin`: the finalizer is a bijection of `U64` | script: `rewrite` with the five laws above |
| `sip_round_spec0` .. `sip_round_spec3` | **kernel** | the closed-form SipRound equals the paper's round, word by word | `bv` |

Tested: SipHash-1-3 and -2-4 against the 64 published vectors each, streaming too; the byte
stream of every `Hash` impl and of derived impls (`tests/cases/std_hash`, every target).
**Unstated:** that `Hash` agrees with `Eq` (equal keys hash equally; for the built-in impls it
holds by construction, a derived impl hashes the fields `Eq` compares), which `HashMap`'s
correctness needs; SipHash's pseudorandomness (a cryptographic assumption, not a theorem);
`FoldHasher`'s distribution.

### `hashmap.clvr`

| law | status | statement | method |
|---|---|---|---|
| `match_byte_spec`, `match_empty_spec`, `match_empty_or_deleted_spec`, `match_full_spec` | **kernel** | each SWAR word match equals its bytewise specification (`match_empty_spec` for words of valid control bytes) | `bv` |
| `group_match_byte_bits`, `_empty_bits`, `_free_bits`, `_full_bits`, `group_match_byte_spec`, `_empty_spec`, `_free_spec`, `_full_spec` | **kernel** | each 16-slot group match (reference, two words) sets only slot bits 4k+3, and slot k's bit exactly when its control byte `ctrlPos(k)` qualifies (`_empty_spec` for valid control bytes) | `bv`, per slot (`k` a variable) |
| `ctrl_pos_group`, `ctrl_pos_distinct`, `lowest_slot_first`, `ctrl_byte_read` | **kernel** | `ctrlPos` stays in the group and is injective; `lowestSlot` is the first set slot; `ctrlByte` reads byte j | `bv` |
| `tri_distinct_pow2`, `tri_distinct_pow2_18` | **kernel** | the triangular probe offsets are distinct modulo 2^k for k ≤ 16 / k ≤ 18 | `bv` |
| `group_native_ref` | tested | the `@native` `Vec<U8, 16>` group matches equal the reference | `clever test` |
| `hash_tag_full`, `hash_split`, `hash_group_range`, `hash_group_tag_free` | **kernel** | H2 is a full control byte; H2 and the low 57 bits give the hash back; H1 is in the table and independent of the tag for up to 2^57 groups | `bv` |
| `set_ctrl_byte` | **kernel** | writing a control byte changes that byte only | `bv` |
| `probe_covers_1`, `_2`, `_4`, `_8`, `_16`, `_32` | **kernel** | `probeNext` visits every group of a table of 1 .. 32 groups in that many steps, from every first group | `decide` (evaluation) |
| `probe_closed` | proven | every k ≤ 57, g0, s ≥ 1: `probeNext` from (g0 + T(s-1)) mod 2^k at step s gives (g0 + T(s)) mod 2^k, T(s) = s(s+1)/2 | Lean: words to `Nat`, `Nat.mod_mul_right_div_self`, `omega` |
| `probe_distinct` | proven | every k ≤ 57, g0 and i ≠ j < 2^k: (g0 + T(i)) mod 2^k ≠ (g0 + T(j)) mod 2^k | Lean: 2^(k+1) divides (i-j)(i+j+1), one factor is odd and below 2^(k+1) (`Nat.Coprime.dvd_of_dvd_mul_left`) |
| `tri_distinct_16` | **kernel** | T(i) mod 2^16 distinct for i < 2^16 | `bv` (300 s budget); implied by `probe_distinct` |
| `hm_model`, `hm_get_after_set`, `hm_get_after_remove`, `hm_len_new_key`, `hm_iter_once` | tested | the table built by sets and removes holds the `Map` built by the same operations; get after set/remove; len; iteration visits each key once (in `tests/cases/std_hashmap.clvr`) | `clever test` |

**Fixed 2026-11-17.** `probe_covers_1`, `_2` and `_4` evaluated `probeCovers(g0, 16)`, a table
of 16 groups, so tables of 1, 2 and 4 groups were not checked although SPEC-v3 §17.11 said
so; they now evaluate 1, 2 and 4 groups (still proven). Before `probe_closed` and
`probe_distinct`, coverage was checked for tables up to 32 groups only (plus the bare
triangular numbers for 2^16).

**By hand (not checked):** from the two laws to "every probe loop visits every group": the
loops start at `g0 = hashGroup(h, 2^k) < 2^k` and apply `probeNext` at step = 1, 2, .., so by
induction on s with `probe_closed` the group after s steps is (g0 + T(s)) mod 2^k; by
`probe_distinct` the first 2^k groups are distinct, so they are all of them (a finite set of
2^k distinct values below 2^k). A mutant `probeNext` adding `step + 1` breaks `probe_closed`,
and a mutant T(s) = s(s+2)/2 breaks both.
**Unstated:** that a probe ends (an EMPTY slot exists: the 7/8 load bound) and that `grow`
keeps every entry (both tested by `hm_model` across resizes).

### `collections.clvr`

| law | status | statement | method |
|---|---|---|---|
| `lower_bound_spec` | **kernel** (2026-11-22) | every `b: Buf<U64>` (sorted or not) and x: `b.lowerBound(x) <= b.len` | `simp`, with the loop's `invariant` (`Buf$lowerBound<U64>.invariant.0`, **kernel**) |
| `binary_search_spec` | **kernel** (2026-11-22) | every `b: Buf<U64>`, x: `binarySearch(x)` is the `lowerBound` index when the element there is x, else null (and then that index is `len` or holds another value) | `simp [lower_bound_spec]`: the data kernel keeps `lowerBound` opaque and rewrites its call with `lower_bound_spec` (opaque `Rec` rewriting) instead of unrolling the loop, which is what refused it on 2026-11-17 ("no progress after 200 steps") |
| `sort_sorted_permutation`, `sort_unstable_sorted_permutation` | tested | both sorts give a sorted permutation (counted with a `Map`) | |
| `dedup_strict` | tested | dedup of a sorted buffer is strictly increasing with the same values | |
| `heap_order` | tested | popping a `MinHeap` gives the values in ascending order | |

The search proofs are about the `U64` instances; the generic code is the same for every
`T: Ord`, but each instance is its own Core function and its own proof, and only `U64`'s is
made. That the bounds split a sorted buffer around x (the usual definition of the bounds) is
tested (`bounds_split`), not proven: the branch's boundary laws were of the old `lo`/`hi` loop and
were not carried over (SPEC-v3, 2026-11-17), and there is no `upper_bound_spec` beyond the loop
invariant `Buf$upperBound<U64>.invariant.0` (**kernel**). Where the two search laws are checked:
`clever prove lib/std/collections.clvr` does not reach the kernel on this branch, because the
module's Lean model does not check (the `.mono` proofs of the sorting networks `net13` and `net9`,
added with the unstable sort's networks, time out even at 10x the heartbeats; a compiler bug, not
a law), so `tests/kernel/std_search.clvr` states the same two laws about std's own
`Buf$lowerBound<U64>` / `Buf$binarySearch<U64>` (a program that imports `std` and instantiates
only the searches) and `tests/kernel/run.sh` requires both `proven (clever kernel)`,
`binary_search_spec` using `lower_bound_spec` (about 50 s). The
`invariant` annotations leave the emitted C byte-identical (checked with `clever c` on a
program calling all three searches). `clever prove lib/std/collections.clvr` took about 160 s
on 2026-11-17 (before that it did not finish in 600 s, because the data kernel translated the
tested sort laws too; fixed in `Proof/Prove.lean`: the kernel's signature holds only the laws
it can use); since the sorting networks it stops at the model check above.
**Unstated:** sort stability (tested by `tests/cases/std_collections`'s stability witness,
no law); the `Deque` (tested against Python's `deque`); `isSorted`, `contains`, `indexOf`,
`reverse`, `retain`.

### `strings.clvr`

| law | status | statement | method |
|---|---|---|---|
| `utf8_roundtrip` | **kernel** | every `U32` c: a scalar value encodes and `utf8DecodeAt` gives c and the sequence length back; a non-scalar is refused and nothing is written | `cases c < 128; cases c < 2048; cases c < 65536; simp` |
| `utf8_encodes_table` | **kernel** | every c, bytes b0..b3, n: `utf8Encode` writes exactly b0..b(n-1) iff `utf8TableSays`, RFC 3629's table written out with no buffer, says so. `utf8TableSays` uses the same shifts and masks as `utf8Encode`, so what this adds over `utf8_roundtrip` is mainly that the bytes are written where and as the table says; that it is RFC 3629's table was checked by reading, not proven. `clever test` of this law is vacuous (random bytes almost never form an encoding, so both sides are false): a wrong mask in the 3-byte case passes 556 generated inputs and is refused only by the proof | the same script |
| `utf8_decode_canonical` | **kernel** (2026-11-22) | whatever `utf8DecodeAt` decodes from 4 bytes is the encoding of what it returns (it accepts no overlong form, surrogate or value above U+10FFFF) | one law per class of lead byte, each within `simp`'s step budget: `utf8_dec_ascii`, `utf8_dec_invalid`, `utf8_dec_2`, `utf8_dec_3`, and for four bytes `utf8_dec_4_bad2` / `utf8_dec_4_bad3` / `utf8_dec_4_cont` combined into `utf8_dec_4` (all **kernel**). Each splits on the lead byte (the length becomes a constant) and on the continuation bytes (the decoder's loop unrolls), and rewrites the encoder with `utf8_encodes_table` (`simp [utf8_encodes_table]`), so what is left is words only and the solver closes it; each reads `if (class) C else true`, the form in which `simp` applies a lemma once its premise follows from the case hypotheses, which is how `utf8_dec_4` and `utf8_decode_canonical` combine them (`use` the class laws, split on the lead byte, `simp`). Until 2026-11-22 tested only: one script for all classes exceeded the 1500-step budget, and without `utf8_encodes_table` the encoder's tests of the decoded value exceed the size the solver is asked about |
| `is_eight_digits_spec` | **kernel** | `isEightDigits(x)` holds iff all 8 bytes of `x` are ASCII digits `'0'..'9'` | `bv` |
| `not_digit_mask_spec` | **kernel** | `notDigit(w ^ 0x3030303030303030) & 0x8080808080808080` sets bit 7 at the first non-digit byte (and is 0 iff all 8 bytes are ASCII digits) | `bv` |
| `four_value_spec` | **kernel** | for four decimal digits `d0..d3 < 10`, SWAR `fourValue` computes `1000·d0 + 100·d1 + 10·d2 + d3` | `bv` |
| `radix_roundtrip`, `radix_roundtrip_signed` | tested | `parseU64(x.toStringRadix(b), b) == Ok(x)` for every base, and the signed one | |
| `f64_roundtrip`, `f32_roundtrip` | tested | `parseF64(x.toStr())` gives x's bits (floats are outside the kernel fragment) | |
| `split_join`, `trim_idempotent`, `replace_self`, `find_finds` | tested | `s.split(t).join(t) == s`, `trim` idempotent, `replace(a, a)` changes nothing, `find` finds the first occurrence | |

What the UTF-8 proofs give: `utf8Encode` is the table of RFC 3629 §3 (the table in
`utf8TableSays` is read against the RFC, not proven to be it), and decoding inverts it on
every scalar value, and (`utf8_decode_canonical`) whatever the decoder accepts is an encoding.
**Not proven:** that
`utf8ErrorAt` and the built-in validation of `String` (§2.2) accept exactly the concatenations
of encodings, and `fromUtf8Lossy`'s maximal subparts (tested against Python's codec).

### `time.clvr`

| law | status | statement | method |
|---|---|---|---|
| `unix_roundtrip` | proven (2026-11-22; tested before) | every `t: I64`: for s = t % 2^40 (below 2^40 seconds either side of 1970, about 35 000 years), `dateTimeOfUnix(s, 0)` gives s back under `toUnix`, a month in 1..12 and a day in 1..`daysInMonth(year, month)`, and no checked operation of either traps | Lean against the model (`proof by lean` in the law, about 20 s). Each checked `I64` operation (Hinnant's `civil_from_days` and `days_from_civil`, the seconds of the day; about 45) is a step lemma that gives the result word by linear facts about its value: no overflow, and a quotient by its two bounds, never by `/`. The calendar is pure `Int` arithmetic, proven once at the top by peeling one division at a time (`Nat.div_eq_of_lt_le`-style bounds), so no `omega` call sees a division: `eraB` (in an era of 400 years the year of era is 0..399 and the day of year 0..365, 365 only in a leap year), `monthB` (the months of a March-based year and their lengths), `invB` (`days_from_civil` inverts it) and `dayB` (the day is within `daysInMonth`, leap years by explicit witnesses of divisibility). No day is enumerated |
| `iso_roundtrip` | tested | calendar → RFC 3339 text → calendar is the identity for years 0000..9999 with nanoseconds | the round trip reads and writes `Bytes` (the text) |

### The other modules

| module | laws | status | why not proven |
|---|---|---|---|
| `json.clvr` | `json_normal_form`, `json_string_roundtrip`; derived `Codec<Json>.roundtrip`, `.canonical` for two records | tested | numbers are `F64`; the parser is recursive over text |
| `math.clvr` | `floor_bounds`, `round_nearest`, `sin_cos`, `atan2_quadrant` | tested | floats are outside the kernel fragment; the error bounds are measured (`tests/models/mathref.py`), not proven |
| `path.clvr` | 8 laws (`normalize` idempotent and clean, join/parent/name, stem/extension, components) | tested | loops over bytes without invariants |
| `io.clvr` | 5 laws (`io_lines_concat`, `io_exact_rest`, `io_writer_concat`, `io_write_all`, `io_lines_seeded`: buffered reading and writing in any chunking give the bytes back) | tested | over in-memory streams; loops without invariants |
| `log.clvr` | `log_crash_recovers` (a crash at every point recovers a prefix of the records) | tested at every crash point | |
| `floattext.clvr`, `bignum.clvr` | none (tested through `strings.clvr`'s float laws and `tests/cases/std_strings`) | | |
| `unsafe_buf.clvr` | none: the unsafe `Buf<U8>` module of SPEC-v3 §11.4, trusted, listed by `clever trust` | | |

### Shared state (SPEC-v3 §10.12)

`Locked<A>` and `Atomic<T>` have no laws of their own: a member is ordinary Clever and its
laws hold per call; that a run is an interleaving of whole calls is the semantics. On a C
build the trust report lists what this rests on as the row `assumed  shared state` (since
2026-11-17): `clv$locked$lock`/`unlock` exclude and order (acquire/release), and the C
compiler's `__atomic` builtins are sequentially consistent; both are tested (ThreadSanitizer,
`tests/sim/run.sh`), not proven. `tests/trust/check.sh` pins the row for
`tests/cases/shared_locked.clvr` and `shared_atomic.clvr`.

## `lib/crypto/chacha20poly1305.clvr` (laws in the source)

| law | status | statement | method |
|---|---|---|---|
| `poly_fold` | **kernel** | the reduction step of `polyBlock`: (d >> 2) + (d & ~3) = 5 (d >> 2) for every d that does not wrap, so folding 2^130 ≡ 5 adds exactly 5q | `bv` |
| `clamp_s1` | **kernel** | for a clamped r1, s1 = r1 + (r1 >> 2) = 5 r1 / 4 exactly | `bv` |
| `rot8_is_rotl` | proven (2026-11-22; tested by `tests/std/run.sh` before) | every x: lane 2 of the byte-shuffle `rot8` of (x, x ^ 1, x, x) equals `rotl(x, 8)` | Lean against the model (vectors are outside the kernel fragment): lane 2 of `rot8 v` is bits 64..95 of the image of the shuffled bytes (`rfl` for a vector variable), i.e. bytes 11, 8, 9, 10 of v's image, which are the bytes of x (`omega` per byte); `rotl` as `(x mod 2^24) * 256 + x / 2^24`. Axioms `propext`, `Quot.sound`; `tests/crypto/sha2_proofs.py` (run by `proofs/check.sh`) requires the status and plants a mutant (two bytes of lane 2 swapped) that breaks it |

Not proven: Poly1305 and ChaCha20 as a whole, the AEAD construction; tested against RFC 8439's
AEAD vectors (§2.8.2 and Appendix A.5, `tests/crypto/chacha20poly1305.expect`). These verdicts were not listed here before 2026-11-17.

## Additional `lib/crypto` kernel laws & `Secret<..>` constant-time verification

### Constant-time `Secret<..>` typing (`clever secrets`)

Twenty-three of twenty-five `lib/crypto/` modules define compiler-checked `Secret<..>` constant-time paths and pass `clever secrets` (zero secret-dependent branches, memory addresses, or traps); the remaining two (`lib/crypto/groth16.clvr` and `lib/crypto/vesta-sqrt.clvr`) are public-only verification and hash-table square-root routines (and also pass `clever secrets` cleanly):

* `lib/crypto/safegcd.clvr` (`signed62Secret`, `gcdStepsSecret`, `gcdUpdateFgSecret`, `Safegcd.updateDeSecret`, `normalizeSecret`, `invSecret`; 0 `declassify`)
* `lib/crypto/x25519.clvr` (all field arithmetic `feFold`..`feDbl`, `x25519`, `x25519_iter`; 1 explicit `declassify` at the public-key output of `x25519_base`)
* `lib/crypto/chacha20poly1305.clvr` (ChaCha20 vector/scalar rounds, Poly1305 key/MAC, `chacha20poly1305_seal`/`open`; explicit `declassify` only at ciphertext/tag outputs and the 1-bit authentication verdict)
* `lib/crypto/aes.clvr` (AES-128: `aes128_expand`, `aes128_expand_dec`, `aes128_encrypt`, `aes128_decrypt` over secret keys and blocks, on the AES intrinsics; explicit `declassify` only of the output of `aes128_ctr32`)
* `lib/crypto/blake2b.clvr` (`mix`, `compress`, `hashWords*`, `blake2b512`, `blake2bPersonal512*`, `blake2b400Prefix128`/`Suffix16`; explicit `declassify` only at public `Bytes` digest boundaries)
* `lib/crypto/blake2s.clvr` (`b2sGWords`, `b2sG`, `b2sBlock`, `blake2sPersonal256`; 0 `declassify`)
* `lib/crypto/sha256.clvr` & `lib/crypto/sha512.clvr` (portable + spec compression functions and `*_portable`/`*_spec` exports; 0 `declassify`)
* `lib/crypto/mlkem768.clvr` (field reductions, NTT/InvNTT, CBD noise, compression, PKE/KEM keygen/encaps/decaps with every SHA3-512 and SHAKE256 call on a seed, message or coins over secrets; explicit `declassify` only of the encapsulation key, the ciphertext and the `mlkem768CheckDk` verdict)
* `lib/crypto/montfield.clvr` (`MontField.*Secret` constant-time prime-field arithmetic, conversions, serialization, and safegcd inversion across all 11 prime shapes `N = 4..9`; 0 `declassify`)
* `lib/crypto/towers.clvr` (`towerSelectWordSecret`, `QuadExt.*Secret`, `CubicExt.*Secret` constant-time extension-tower field arithmetic and inversion; 0 `declassify`)
* `lib/crypto/montcurve.clvr` (`montLadderBitSecret`, `montMaskByteSecret`, `MontgomeryLadder.{decodeU,encodeU,ladder,scalarMul}`; 0 `declassify`)
* `lib/crypto/x448.clvr` (`x448Clamp`, `x25519Clamp`, `x448`, `x448_iter`, `x25519_generic`; 0 `declassify`)
* `lib/crypto/edwards.clvr` (`edwardsNibbleSecret`, `edwardsPackSignSecret`, `TwistedEdwards.{SecretPoint,addSecret,dblSecret,negSecret,chooseSecret,tableSecret,lookupSecret,mulSecret,encodeSecret}`; 0 `declassify`)
* `lib/crypto/ed448.clvr` (`ed448_mulb` constant-time `[k] B` via `Ed448.mulSecret`/`encodeSecret`, separated from public `ed448_verify`; 1 explicit `declassify` at public-key output)
* `lib/crypto/weierstrass.clvr` (`boothSignMagSecret`, `ShortWeierstrass.{SecretPoint,addSecret,dblSecret,negSecret,chooseSecret,toAffineSecret,tableSecret,windowSecret,lookupSecret,mulSecret,encodePublicFromSecret,ecdh}`, separated from public `ecdsaVerify`; explicit `declassify` only at public-key output and the 1-bit ECDH validity flag)
* `lib/crypto/ecdsa.clvr` (`k256_ecdh`, `p256_ecdh`, `p384_ecdh` secret-key ECDH and `k256_mulg`, `p256_mulg`, `p384_mulg` secret-scalar basepoint muls, separated from public `*_verify`; explicit `declassify` only at public-key output and 1-bit ECDH validity flag)
* `lib/crypto/bls12381.clvr` (`scalarBESecret`, `bls_g1_mul`, `bls_g2_mul` secret-scalar G1/G2 muls over `Bls12Fp`/`Bls12Fp2`, separated from public `bls_pair`/`bls_g2_decode`; explicit `declassify` only at public point outputs)
* `lib/crypto/bn254.clvr` (`bn254G1MulSecret`, `bn254G2MulSecret` constant-time secret-scalar G1/G2 muls over `BnG1`/`BnG2`, separated from public pairing/decoding; inherited `BnG1`/`BnG2` `encodePublicFromSecret`/`ecdh` declassifies only at public outputs)
* `lib/crypto/keccak.clvr` (`keccakAbsorbSecret`, `keccakSqueezeSecret`, `sha3_256Secret`, `sha3_512Secret`, `shake128Secret`, `shake256Secret`, `shake256StartSecret`, `shake256BlockSecret`, `shake256Block2Secret` on the intrinsics `keccakP1600` / `keccakP1600x2`, and the permutation written out, `keccakF1600Secret` with `keccakChiSecret`; 0 `declassify`)
* `lib/crypto/ed25519.clvr` (`fe*Secret` 5x51-bit field ops, `sc*Secret` / `scReduceSecret` branchless scalar mod-L reduction, `P3Secret` / `edAddCompleteSecret` / `edMulSecret`, separated from variable-time public `ed25519_verify*`; 0 `declassify`)
* `lib/crypto/pasta.clvr` (`PastaField.*Secret` constant-time Montgomery field ops for `Fp` and `Fq`, separated from public `sqPublicChain`; 0 `declassify`)
* `lib/crypto/vesta.clvr` (`fqInvSecret`, `select4Secret`, `roundMulShiftSecret`, `decomposeSecret`, `vestaAddCompleteSecret`, `vestaScalarMulSecret`, separated from variable-time public MSMs; 0 `declassify`)

### Newly proven `lib/crypto` and `lib/std/base64.clvr` kernel laws

| file | law | status | statement | method |
|---|---|---|---|---|
| `lib/crypto/safegcd.clvr` | `signed62_bounds` | **kernel** | `signed62(a)` limbs 0..3 are in `[0, 2^62)` and limb 4 is in `[0, 2^8)` | `simp; bv` |
| `lib/crypto/safegcd.clvr` | `signed62_repack` | **kernel** | `normalize`'s 62->64 bit repacking recovers `a` from `signed62(a)` | `simp; bv` |
| `lib/crypto/safegcd.clvr` | `signed62_secret_equiv` | **kernel** | `signed62Secret` matches `signed62` limb for limb | `simp; bv` |
| `lib/crypto/safegcd.clvr` | `divstep_mask_neg` | **kernel** | `(x ^ (m >> 63)) -% (m >> 63)` equals branchless conditional negation for all `I64` | `bv` |
| `lib/crypto/x25519.clvr` | `feSelect_spec` | **kernel** | constant-time `feSelect` selects `x` iff `c`, else `y`, across all 4 limbs | `simp; bv` |
| `lib/crypto/x25519.clvr` | `feFold_bound` | **kernel** | for `c < 2^58`, `feFold` output is strictly `< 2^255 + 2^64` | `simp; bv` |
| `lib/crypto/x25519.clvr` | `feCanon_fold_range` | **kernel** | `feCanon` pass 1 folds bit 255 (`2^255 ≡ 19`) into `< 2^255 + 19` | `bv` |
| `lib/crypto/x25519.clvr` | `feCanon_step_lt_p` | **kernel** | `feCanon` pass 2 produces a canonical residue `< 2^255 - 19` | `bv` |
| `lib/crypto/blake2s.clvr` | `blake2s_final_block_span` | **kernel** | final-block offset never underflows and leaves `1..64` bytes for non-empty inputs | `bv` |
| `lib/crypto/blake2s.clvr` | `blake2s_g_spec` | **kernel** | `b2sGWords` matches RFC 7693 §3.1 quarter-round G (shift-pair rotations) | `simp; bv` |
| `lib/crypto/keccak.clvr` | `keccak_pad_domain_sep` | **kernel** | `pad10*1` final byte `ds \| 0x80` sets bit 7 and preserves all bits of `ds` | `bv` |
| `lib/crypto/keccak.clvr` | `keccak_fips202_rates` | **kernel** | all FIPS 202 rates (168, 136, 72) fit the 168-byte scratch block and divide evenly into `< 25` 64-bit lanes | `bv` |
| `lib/crypto/keccak.clvr` | `keccak_chi_spec` | **kernel** | `keccakChiSecret(a, b, c)` equals `a ^ ((b ^ ~0) & c)` and preserves `a` when `c == 0` | `simp; bv` |
| `lib/crypto/montfield.clvr` | `condsub_mask_spec` | **kernel** | `MontField.condSub` branchless mask selects `r` iff `b && !carry`, else `d` | `cases; simp` |
| `lib/crypto/montfield.clvr` | `sub_borrow_mask_spec` | **kernel** | `MontField.sub`/`subW` branchless borrow mask adds `m` iff borrowed | `cases; simp` |
| `lib/crypto/towers.clvr` | `tower_select_word_secret_spec` | **kernel** | `towerSelectWordSecret(c, a, b)` equals `select(c, a, b)` | `simp; bv` |
| `lib/crypto/montcurve.clvr` | `mont_mask_byte_bound` | **kernel** | `montMaskByteSecret(b, keep)` keeps only the low `keep` bits (`0 < keep < 8`) and stays `< 2^keep` | `simp; bv` |
| `lib/crypto/montcurve.clvr` | `mont_ladder_bit_spec` | **kernel** | `montLadderBitSecret(b, bit)` equals `(b & (1 << bit)) != 0` for `bit < 8` | `simp; bv` |
| `lib/crypto/x448.clvr` | `x448_clamp_bits` | **kernel** | RFC 7748 §5 X448 scalar clamping clears bits 0..1 and sets bit 447 | `bv` |
| `lib/crypto/x448.clvr` | `x25519_clamp_bits` | **kernel** | RFC 7748 §5 X25519 scalar clamping clears bits 0..2 & 255 and sets bit 254 | `bv` |
| `lib/crypto/edwards.clvr` | `edwards_nibble_bound` | **kernel** | `edwardsNibbleSecret(w, shift)` returns a 4-bit digit `< 16` for every `shift < 64` | `simp; bv` |
| `lib/crypto/edwards.clvr` | `edwards_pack_sign_spec` | **kernel** | `edwardsPackSignSecret` preserves the low 7 bits of the top byte and sets bit 7 from `xLsb & 1` | `simp; bv` |
| `lib/crypto/ed448.clvr` | `ed448_scalar_byte_index_bounds` | **kernel** | 56-byte scalar unpacking into 7 x 64-bit limbs keeps limb index `< 7` and shift `< 64` | `bv` |
| `lib/crypto/weierstrass.clvr` | `booth_sign_mag_spec` | **kernel** | `boothSignMagSecret(x)` produces magnitude `<= 16` matching signed 5-bit Booth recoding for all `x < 64` | `simp; bv` |
| `lib/crypto/ecdsa.clvr` | `ecdsa_scalar_unpack_bounds` | **kernel** | big-endian 32-byte and 48-byte scalar unpacking keeps limb indices and shifts in bounds | `bv` |
| `lib/crypto/bls12381.clvr` | `bls_x_param_shape` | **kernel** | `BLS_X` is even with bit 63 set, `BLS_X >> 1` has bit 62 set, and Miller-loop indices stay `< 62` | `bv` |
| `lib/crypto/pasta.clvr` | `pasta_pinv_exact` | **kernel** | compile-time Newton constants satisfy `m0 *% (-PINV) == 1 (mod 2^64)` for both `Fp` and `Fq` | `bv` |
| `lib/crypto/pasta.clvr` | `pasta_sub_borrow_mask` | **kernel** | `PastaField.sub`/`subSecret` branchless borrow mask adds `m` iff subtraction borrowed | `cases; simp` |
| `lib/crypto/ed25519.clvr` | `feWeak_bounds` | **kernel** | `feWeak` brings any 5x64-bit limbs below `2^51 + 19·2^13` (limb 0) and `2^51 + 2^13` (limbs 1..4) | `simp; bv` |
| `lib/crypto/ed25519.clvr` | `feSubLazy_bounds` | **kernel** | `feSubLazy(a, b)` never underflows and stays `< 2^54` for `a < 2^53` and tight `b` | `simp; bv` |
| `lib/std/base64.clvr` | `base64_group_pack_roundtrip` | **kernel** | 3-byte <-> 4x6-bit vector and scalar Base64 bit-packing agree and invert each other | `bv` |
| `lib/std/base64.clvr` | `base64_bad_marker` | **kernel** | shifted-OR error flag `>= 0x1000000` detects any `0xffffffff` sentinel iff present | `bv` |

### Verified native kernel certificate checkers (`Clever/Kernel/Linear.lean`, `Clever/Kernel/Ring.lean`)

Two new Lean-verified certificate checkers are wired into `Clever/Kernel/Kernel.lean` (`Proof.linear`, `Proof.ring`) and audited by `tests/kernel/audit.lean` (zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only; unit-tested in `tests/kernel/linear_ring.lean`):

* `Clever/Kernel/Linear.lean` (`checkLinear`, `checkLinear_sound`, `proveLinear?`): linear integer arithmetic over `BitVec` words reusing `Clever/Flow/Linear/{Cert,CertProofs,Search}.lean` with exact carry/borrow/quotient atoms and trap-freedom checking.
* `Clever/Kernel/Ring.lean` (`checkRing`, `checkRing_sound`, `proveRing?`): multivariate polynomial ring & ideal-membership identities modulo `2^w`.

## Compiler proofs (translation validator, scheduler validator, range analysis, lowering, legalization)

Five parts of the compiler are proven in Lean (each for the fragment its paragraph states),
with no `sorry` and no axioms beyond `propext`, `Classical.choice`, `Quot.sound` (each audit
fails, at elaboration time, on a missing theorem, an extra axiom or a `partial` definition
among those listed).

**The optimizer's translation validator** (`Clever/Flow/Validate.lean`, SPEC-v3 §6.12; audit
`proofs/validate_audit.lean`, every theorem of `ValidateSem.lean` and `ValidateSound.lean`,
231 theorems, with the value rules of `ValidateProofs.lean`). `checkFunc_sound`: when
`checkFunc` accepts two well-typed functions made of scalar operations (`bin`, `not`, `zext`,
`trunc`, `sext`, `mov`, `select`), `ret`, `trap` and nested `ite` of these, with no inlining
log and no trap sites removed by the linear engine, the output refines the input
(`FlowSem.Refines`). It covers straight-line code (`checkFunc_sound_straight`), branches (the
arm the run takes, `walk_br`, and the arm it skips, where the walker must still keep the term
graph's invariant, `walk_ip`) and joins (`join_live`: a `phi` takes the value of the path the
run took, `Env.pick`). To make this possible the walker is total (structural recursion on
fuel, `Std.TreeMap`/`Std.HashMap` with lemmas). What it rests
on: `Clever/Flow/ValidateSem.lean` (`FlowSem`), a total semantics of Flow written from
`Interp`, which matches the interpreter by reading, not by proof. Not proven yet: `block`,
`br`, `brIf`, `switch`, loops, memory (regions and the world), calls and the other events, `assume`,
the guards the linear engine removed, ghost blocks and the replay of inlining; for those the
walker stays trusted as before (`Validate.lean`'s header).

**The scheduler's validator** (`Clever/Flow/SchedCheck.lean`, SPEC-v2 §6.2; audit
`proofs/sched_audit.lean`, 35 theorems and 27 definitions). `checkFunc_sound`: if
`checkFunc m before after` accepts, then for every machine state, every callee behaviour,
any amount of loop fuel and every assignment of objects to roots that keeps distinct roots
(`alloca`s, `restrict` pointer parameters) disjoint and data segments read-only
(`Sem.Ctx.Good`), the scheduled body ends exactly as the original one does — the same final
locals, memory and stack pointer, the same branch, the same returned values, or the same trap
reason with the same memory — whenever the original does not fail. The proof covers every
item kind (scalar operations, loads, stores, vector accesses, copies and fills, guards, calls,
units with internal control flow), the three memory rules of the table (distinct roots, data
segments, disjoint constant offsets from one address) and the whole-body structure (regions,
blocks, loops, `ite`); the main steps are `frame`, `stable`, `commute`, `run_respects`,
`matchItems_respects` and `checkList_sound` (`Clever/Flow/SchedProofs.lean` and
`Clever/Flow/SchedProofs/`). To make this possible the validator's functions are now total
(`info`, `unitOk`, `checkList` .. `matchItems`; the same accept/reject decisions, checked by
`test-sched` on 24,022 scheduled functions), and the interpreter's heap block lookup is a
function of its own (`Heap.readAt`/`writeAt`, same behaviour).

What it rests on: the semantics is `Clever/Flow/SchedSem.lean`, a total restatement of
`Interp.exec` (which is `partial`, so no theorem can mention its behaviour) that uses the
interpreter's own value and memory functions. Its module doc lists where it departs from the
interpreter: calls go to an arbitrary oracle; fuel counts loop iterations only; reading an
uninitialized local in pure code yields `undef` instead of the interpreter's dominance-check
error (so a pure operation moved above a trap is not an error); memory goes through
`Mem.read`/`Mem.write` (the interpreter's flat-memory shortcuts compute the same bytes); an
access outside its root's object is undefined. That the restatement matches `Interp.exec` is
by inspection and tested (`test-sched` runs scheduled and unscheduled functions in the
interpreter), not proven. The root and stability analysis (`envOf`) is not trusted: the
theorem holds for every `Env`.

**Elab's range analysis** (`Clever/Core/Elab.lean`, invariant 7; audit
`proofs/range_audit.lean`, 23 theorems). Against the Core evaluator: `binRange_sound` (the
interval of every operator's result), `canElide_sound` (an elided check cannot fail, and the
elided operator computes the same value), `signedShift_elide_sound`, `rangeOf_sound` (every
value of an unsigned expression lies in `rangeOf` of it), the invariant steps for `val`,
`for` and `lanes for` bindings, and the index, `sub`, `records` and access elisions, plus
`needCheck_eq`/`mkBinary_eq`/`mkBinary_sound` about the Elab functions themselves. `rangeOf`
is now a total `def` (same result; the sha256/sha512 trust reports and trap counts are
unchanged). Trusted (listed in `Clever/Core/RangeProofs.lean`): that the fragment relation
`EvU` transcribes `Eval.evalE` (which is `partial`), that Core is well typed, that Elab records
intervals only for fresh immutable bindings, and that Lower and the backends implement
`Eval`'s operators.

**The Core → Flow lowering** (`Clever/Flow/Lower.lean`; audit `proofs/lower_audit.lean`,
every theorem of `LowerSound.lean`, 203 theorems). Against `CoreSem` (the source) and
`CallSem` (the target: `FlowSem` plus direct calls to an oracle): the emission schemes Lower
runs (`binScheme_sound`, `unaryScheme_sound`, `castScheme_sound`: with every check of the trap
table, the emitted code computes the Core result or traps with the table's reason), and
`lower_ok` for `Ref.lowerE`/`lowerSs`/`lowerS`, a lowering total by fuel that calls the same
schemes: pure expressions, `let`, assignments to `var` slots, blocks, `if`, `for` (against
`CoreSem.loop`) and direct calls with pure by-value scalar arguments, given `CallOk` for the
callees. Not proven: that `Lower`'s own recursion (one `partial` block) agrees with
`Ref.lowerE` beyond calling the same schemes; `Ref.lowerFn`/`lowerProg`; memory, aggregates
and the rest of Core.

**The limb legalization** (`Clever/Flow/Legalize.lean`, wasm and w32; audit
`proofs/legalize_audit.lean`: the `LegalizeLimb` algorithms on `BitVec`, 108 theorems of
`LegalizeProofs.lean`, and every theorem of `LegalizeSound.lean` and the modules it collects,
414 theorems). `legInsts_sim`: for either configuration of the rewrite (limb `bv 64`
splitting `bv 128` and widening `bv 1/8/16`; limb `bv 32` splitting `bv 64`), the code
`legInsts` emits for any typed instruction list simulates it against `CallSem` — the scalar
operations (each pair algorithm, the rotates, the 4-limb `mulhiU`, `udiv`/`urem` as a helper
call), `assume`, structured control, `ret` with flattened results, traps and direct calls —
given a representation map like `legFunc`'s (`RepsOK`), callees that answer as the original
ones do, flattened (`CallRel`), and a division helper that computes `udiv`/`urem` at the
split width (`DivOK`); `cfgOK_wasm`/`cfgOK_w32` cover the configurations `legalize .wasm`,
`legalizeWasmC` and both passes of `legalize .w32` run with. Not proven: that `divHelper`
meets `DivOK`; that `legFunc`'s setup loop builds a map with `RepsOK`, the flattening of
parameters and results, and the module step; the passes before the rewrite (`expandPrims`,
`desugarSigned`, whose identities `Clever/Tests/SignedProofs.lean` checks with `bv_decide`,
and `Scalarize`); memory, primitives, vectors and `par`, which `CallSem` does not describe.

## Other laws in the repository (not part of this track)

| law | file | status | why |
|---|---|---|---|
| `add_comm` | `examples/goldilocks.clvr` | **kernel** | `bv` |
| `mul_comm` | `examples/goldilocks.clvr` | **kernel** | `bv` (the kernel orders the operands of `*%` first, so `a * b` and `b * a` are one circuit) |
| `canon_lt` | `examples/goldilocks.clvr` | **kernel** | `bv` |
| `mul_one` | `examples/goldilocks.clvr` | **kernel** | `bv` |
| `sub_add` | `examples/goldilocks.clvr` | **kernel** | `bv` (about 30 s of SAT solving) |
| `add_sub` | `examples/u128.clvr` | **kernel** | `bv` |
| `make_split` | `examples/u128.clvr` | **kernel** | `bv` |
| `double_is_add` | `tests/cases/laws.clvr` | proven | `simp` |
| `xor_self` | `tests/cases/laws.clvr` | proven | `simp` |
| `and_comm` | `tests/cases/laws.clvr` | proven | `bv_decide` |
| `wrap_add_comm` | `tests/cases/laws.clvr` | **sorry** | deliberately unproved (tests the `sorry` path) |

The Lean-model backend's own unit models (`tests/leanmodel/*.lean`) keep their status in
`tests/leanmodel/<Name>.PROOF_STATUS.md`.
