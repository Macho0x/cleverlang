#!/usr/bin/env bash
# Secret data: what the differential suite cannot see (SPEC-v1 §9.6).
#
#   1. Labels do not change the code: tests/sec/labels.clvr and its copy with its types
#      labelled (`U64` as `Secret<U64>`, the elements of `Array<U8, 16>`, `Vec<U8, 16>`)
#      compile to byte-identical C (native and wasm dialect).
#   2. Clever/Tests/Secrecy.lean: the wasm expansion and the model term of `ctSelect`
#      against its reference semantics for every mask word; checker unit tests.
#   3. tests/sec/check_ct.py: no conditional branch (beyond the listed public ones) and
#      the expected number of value barriers in the arm64 assembly at -O1, -O2, -O3, -Os,
#      and no `if` / `br_if` in the wasm from the LLVM route.
#   4. tests/sec/check_tbl16.py: `tbl16` on every lowering (SKIP_TBL16=1 leaves it out).
#   5. Secret erasure (SPEC-v1 §9.7): the label comparison of 1 is made with
#      `--no-zeroize-secrets`; with the default, code without secrets is unchanged and code
#      with them gets the entry wrappers; tests/sec/zeroize_driver.c finds the expanded key of
#      tests/sec/zeroize.clvr on the stack after a `--no-zeroize-secrets` call and nothing
#      after a default one (-O0, -O1, -O2, -O3, -Os), and the same for zeroize_deep.clvr, whose
#      key lies deeper than a static 64 KiB erasure reaches; `clv_stack_scrub` and its `memset_s` /
#      `explicit_bzero` survive -O3 in zeroize.clvr, x25519.clvr and ed25519.clvr.
#   7. `clever secrets --verify-bin` on lib/crypto/{x25519,ed25519,chacha20poly1305,aes,safegcd}
#      and the secret test programs at -O1..-Os: PASS; on a udiv in secret code and on
#      sec_agg with its barriers stripped (`--control strip-barriers`): FAIL.
#   6. `--dit` (AArch64): tests/sec/dit_driver.c reads PSTATE.DIT around `clv_dit_enter` /
#      `clv_dit_leave` and a `--dit` export; x25519 built with `--dit` gives RFC 7748's
#      1000-iteration value; the export's code has `msr dit, #1`.
#
# 1 also covers the hardware intrinsics: the AES kernels of tests/hw/aes_kernel.clvr with every
# byte array Secret compile to the same C.
#
# The error cases (tests/cases/err_sec_*) and the value tests (tests/cases/sec_*) run in
# tests/run.sh.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
[[ "${SKIP_BUILD:-0}" == 1 ]] || lake build clever 2>&1 | tail -n 1
CLEVER=.lake/build/bin/clever
OUT=out/sec
mkdir -p "$OUT"

echo "== labels do not change the generated code"
# every type position: `U64` as a word (`toU64`, `truncU64` and the suffix `u64` are not),
# `Array<U8, 16>`, and `Vec<U8, 16>` as a declared type (not `Vec<U8, 16>.loadLe`)
perl -pe 'next if m{^\s*(//|const\b)}; s/\bU64\b/Secret<U64>/g; s/\bArray<U8, 16>/Array<Secret<U8>, 16>/g; s/(: )(Vec<U8, 16>)(?= =)/$1Secret<$2>/g' tests/sec/labels.clvr > "$OUT/labels_secret.clvr"
for t in 'Secret<U64>' 'Array<Secret<U8>, 16>' ': Secret<Vec<U8, 16>> ='; do
  grep -qF "$t" "$OUT/labels_secret.clvr"
done
"$CLEVER" check "$OUT/labels_secret.clvr" > /dev/null
# the labels alone, without the erasure that secret data gets by default (checked in 5)
for cmd in c wasm-c; do
  "$CLEVER" $cmd tests/sec/labels.clvr --no-zeroize-secrets -o "$OUT/labels_public.$cmd.c"
  "$CLEVER" $cmd "$OUT/labels_secret.clvr" --no-zeroize-secrets -o "$OUT/labels_secret.$cmd.c"
  if cmp -s "$OUT/labels_public.$cmd.c" "$OUT/labels_secret.$cmd.c"; then
    echo "ok   clever $cmd: byte-identical ($(wc -c < "$OUT/labels_public.$cmd.c" | tr -d ' ') bytes)"
  else
    echo "FAIL clever $cmd: the secret-labelled copy compiles to different C"
    diff "$OUT/labels_public.$cmd.c" "$OUT/labels_secret.$cmd.c" | head -20
    exit 1
  fi
done

# every byte array and vector result of the AES kernels
perl -pe 's/\bArray<U8,/Array<Secret<U8>,/g; s/\): Vec<U8, 16> =/): Secret<Vec<U8, 16>> =/' \
  tests/hw/aes_kernel.clvr > "$OUT/aes_secret.clvr"
[[ $(grep -c 'Secret<U8>' "$OUT/aes_secret.clvr") -ge 4 ]]
for cmd in c wasm-c; do
  "$CLEVER" $cmd tests/hw/aes_kernel.clvr --no-zeroize-secrets -o "$OUT/aes_public.$cmd.c"
  "$CLEVER" $cmd "$OUT/aes_secret.clvr" --no-zeroize-secrets -o "$OUT/aes_secret.$cmd.c"
  if cmp -s "$OUT/aes_public.$cmd.c" "$OUT/aes_secret.$cmd.c"; then
    echo "ok   clever $cmd: the AES kernels on secrets are byte-identical"
  else
    echo "FAIL clever $cmd: the AES kernels on secrets compile to different C"
    diff "$OUT/aes_public.$cmd.c" "$OUT/aes_secret.$cmd.c" | head -20
    exit 1
  fi
done

echo "== primitives against their reference semantics; checker unit tests"
lake env lean Clever/Tests/Secrecy.lean
lake env lean --run Clever/Tests/Secrecy.lean > "$OUT/CtModel.lean"
lake env lean "$OUT/CtModel.lean"
echo "ok   expand? and emitLean of ctBool / ctSelect agree with eval ($(grep -c '^#guard' "$OUT/CtModel.lean") model guards)"

echo "== branches and barriers in the generated code"
python3 tests/sec/check_ct.py

echo "== secret erasure (default; --no-zeroize-secrets turns it off)"
CC=${CC:-clang}
for cmd in c wasm-c; do
  # no secret data: the default build is the same C
  "$CLEVER" $cmd tests/sec/labels.clvr -o "$OUT/labels_public_z.$cmd.c"
  cmp -s "$OUT/labels_public.$cmd.c" "$OUT/labels_public_z.$cmd.c" \
    || { echo "FAIL clever $cmd: erasure changed a program without secrets"; exit 1; }
  # secret data: an entry wrapper with the erasure, and nothing else differs in kind
  "$CLEVER" $cmd "$OUT/labels_secret.clvr" -o "$OUT/labels_secret_z.$cmd.c"
  n=$(grep -cE 'clv_stack_scrub\(((CLV_SCRUB_LOW\(\)|0u), )?[0-9]+u\);' "$OUT/labels_secret_z.$cmd.c" || true)
  [[ $n -ge 1 ]] && ! grep -q clv_stack_scrub "$OUT/labels_secret.$cmd.c" \
    || { echo "FAIL clever $cmd: the secret-labelled copy has no erasure by default"; exit 1; }
  echo "ok   clever $cmd: same C without secrets; $n secret entries erase their stack by default"
done
"$CLEVER" c tests/sec/zeroize.clvr -o "$OUT/zeroize.c"
"$CLEVER" c tests/sec/zeroize.clvr --no-zeroize-secrets -o "$OUT/zeroize_off.c"
for lv in -O0 -O1 -O2 -O3 -Os; do
  "$CC" -std=c11 $lv -c "$OUT/zeroize.c" -o "$OUT/zeroize.o"
  "$CC" -std=c11 $lv -c "$OUT/zeroize_off.c" -o "$OUT/zeroize_off.o"
  "$CC" -O1 tests/sec/zeroize_driver.c "$OUT/zeroize.o" -o "$OUT/zeroize_drv"
  "$CC" -O1 tests/sec/zeroize_driver.c "$OUT/zeroize_off.o" -o "$OUT/zeroize_off_drv"
  a=$("$OUT/zeroize_off_drv" residue) || { echo "FAIL $lv control: $a"; exit 1; }
  b=$("$OUT/zeroize_drv" clean) || { echo "FAIL $lv: $b"; exit 1; }
  echo "ok   $lv: ${a%% below*}; ${b%% below*}"
done
# deeper than a static estimate: zeroize_deep.clvr keeps its key about 96 KiB down at -O0;
# the erasure measured at run time reaches it (on other architectures the wrapper erases its
# static amount, which does not: the -O0 case is then skipped)
"$CLEVER" c tests/sec/zeroize_deep.clvr -o "$OUT/zeroize_deep.c"
"$CLEVER" c tests/sec/zeroize_deep.clvr --no-zeroize-secrets -o "$OUT/zeroize_deep_off.c"
grep -q 'clv_scrub_enter()' "$OUT/zeroize_deep.c" || { echo "FAIL zeroize_deep.clvr: no run-time erasure"; exit 1; }
for lv in -O0 -O1 -O2 -O3 -Os; do
  case $(uname -m) in arm64|aarch64|x86_64) ;; *) [[ $lv == -O0 ]] && continue ;; esac
  "$CC" -std=c11 $lv -c "$OUT/zeroize_deep.c" -o "$OUT/zeroize_deep.o"
  "$CC" -std=c11 $lv -c "$OUT/zeroize_deep_off.c" -o "$OUT/zeroize_deep_off.o"
  "$CC" -O1 -DSEAL=sealDeep -DSCAN_BYTES=262144 tests/sec/zeroize_driver.c "$OUT/zeroize_deep.o" -o "$OUT/zeroize_deep_drv"
  "$CC" -O1 -DSEAL=sealDeep -DSCAN_BYTES=262144 tests/sec/zeroize_driver.c "$OUT/zeroize_deep_off.o" -o "$OUT/zeroize_deep_off_drv"
  a=$("$OUT/zeroize_deep_off_drv" residue) || { echo "FAIL deep $lv control: $a"; exit 1; }
  b=$("$OUT/zeroize_deep_drv" clean) || { echo "FAIL deep $lv: $b"; exit 1; }
  echo "ok   deep $lv: ${a%% below*}; ${b%% below*}"
done
if [[ $(uname -m) == arm64 || $(uname -m) == aarch64 ]]; then
  # lib/crypto/ed25519.clvr exports only verification (public data): its C has no secret
  # code, so its secret-scalar functions are audited through tests/sec/ed25519_secret.clvr
  "$CLEVER" c lib/crypto/src/ec/ed25519.clvr -o "$OUT/ed25519_pub.c"
  ! grep -q clv_stack_scrub "$OUT/ed25519_pub.c" || { echo "FAIL ed25519.clvr: erasure in public code"; exit 1; }
  echo "ok   lib/crypto/src/ec/ed25519.clvr: no exported function handles secret data, no erasure emitted"
  for src in tests/sec/zeroize.clvr lib/crypto/src/ec/x25519.clvr tests/sec/ed25519_secret.clvr; do
    stem="$OUT/$(basename "$src" .clvr)_z"
    "$CLEVER" c "$src" -o "$stem.c"
    "$CC" -std=c11 -O3 -S "$stem.c" -o "$stem.s"
    calls=$(grep -cE '^\s*b(l)?\s+_?clv_stack_scrub$' "$stem.s" || true)
    erase=$(awk '/^_?clv_stack_scrub:/{f=1} f&&/\.cfi_endproc/{exit} f' "$stem.s" | grep -cE 'bl\s+_?(memset_s|explicit_bzero)$' || true)
    [[ $calls -ge 1 && $erase -ge 1 ]] \
      || { echo "FAIL $src: clang -O3 dropped the erasure ($calls scrub calls, $erase memset_s calls)"; exit 1; }
    echo "ok   $src -O3: $calls call(s) of clv_stack_scrub survive; it calls memset_s/explicit_bzero"
  done
  echo "== --dit"
  "$CLEVER" c tests/sec/zeroize.clvr --dit -o "$OUT/zeroize_dit.c"
  "$CC" -std=c11 -O2 -Wall -Wextra -DCLV_GENERATED="\"$PWD/$OUT/zeroize_dit.c\"" tests/sec/dit_driver.c -o "$OUT/dit_drv"
  "$OUT/dit_drv" | sed 's/^/ok   /'
  "$CLEVER" c lib/crypto/src/ec/x25519.clvr --dit -o "$OUT/x25519_dit.c"
  "$CC" -std=c11 -O3 -c "$OUT/x25519_dit.c" -o "$OUT/x25519_dit.o"
  printf '#include <stdint.h>\n#include <stdio.h>\nvoid x25519_iter(uint8_t *, uint32_t);\nint main(void) { uint8_t o[32]; x25519_iter(o, 1000); for (int i = 0; i < 32; i++) printf("%%02x", o[i]); printf("\\n"); return 0; }\n' > "$OUT/x25519_iter.c"
  "$CC" -O2 "$OUT/x25519_iter.c" "$OUT/x25519_dit.o" -o "$OUT/x25519_dit"
  got=$("$OUT/x25519_dit")
  [[ $got == 684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51 ]] \
    || { echo "FAIL x25519 --dit: x25519_iter(1000) = $got"; exit 1; }
  objdump -d --no-show-raw-insn "$OUT/x25519_dit.o" > "$OUT/x25519_dit.dis"
  grep -qiE 'msr\s+dit, #(0x)?1' "$OUT/x25519_dit.dis" \
    || { echo "FAIL x25519 --dit: no msr dit, #1 in the object"; exit 1; }
  echo "ok   x25519 --dit: RFC 7748 x25519_iter(1000) = 684cf59b...; msr dit, #1 in the object"
  # ed25519's secret scalar multiplication against an independent reference ([k]B, Python)
  "$CLEVER" c tests/sec/ed25519_secret.clvr --dit -o "$OUT/ed25519_secret_dit.c"
  printf '#include <stdint.h>\n#include <stdio.h>\nvoid edScalarMulBase(uint8_t *, uint8_t *, const uint64_t *);\nint main(void) { const uint64_t k[4] = {0x0123456789abcdefULL, 0xfedcba9876543210ULL, 0x0f1e2d3c4b5a6978ULL, 0x0796a5b4c3d2e1f0ULL}; uint8_t x[32], y[32]; edScalarMulBase(x, y, k); for (int i = 0; i < 32; i++) printf("%%02x", x[i]); printf(" "); for (int i = 0; i < 32; i++) printf("%%02x", y[i]); printf("\\n"); return 0; }\n' > "$OUT/ed25519_secret_drv.c"
  "$CC" -std=c11 -O3 -w "$OUT/ed25519_secret_dit.c" "$OUT/ed25519_secret_drv.c" -o "$OUT/ed25519_secret_dit"
  got=$("$OUT/ed25519_secret_dit")
  [[ $got == "b3df30aa45453b9aafac4a98ec7cb1b5fbd08061b97a3d971cbe4f60da5b753c f1521390058b4b6ff5ed3c6546ee474c7b5368624c5a03b445cd486154028b09" ]] \
    || { echo "FAIL ed25519_secret --dit: [k]B = $got"; exit 1; }
  echo "ok   ed25519 edMulSecret --dit: [k]B matches the reference (x = b3df30aa...)"
fi

if [[ $(uname -m) == arm64 || $(uname -m) == aarch64 ]]; then
  echo "== clever secrets --verify-bin (the AArch64 code of every secret function, -O1 -O2 -O3 -Os)"
  for src in lib/crypto/src/ec/x25519.clvr lib/crypto/src/ec/ed25519.clvr lib/crypto/src/aead/chacha20poly1305.clvr \
             lib/crypto/src/aead/aes.clvr lib/crypto/src/field/safegcd.clvr tests/sec/ed25519_secret.clvr \
             tests/sec/zeroize.clvr tests/cases/sec_basic.clvr tests/cases/sec_agg.clvr tests/cases/sec_hw.clvr; do
    "$CLEVER" secrets "$src" --verify-bin --opt O1,O2,O3,Os > "$OUT/verify-bin.txt" \
      || { echo "FAIL clever secrets $src --verify-bin:"; cat "$OUT/verify-bin.txt"; exit 1; }
    rows=$(grep -cE ' PASS$' "$OUT/verify-bin.txt" || true)
    echo "ok   $src: PASS ($rows function x level rows)"
  done
  # the run-time choice of SPEC-v1 §8.6 (a C compiler that names no AES): the dispatchers
  # branch only on the CPU probe, and both copies are checked as functions of their own
  printf '#!/bin/sh\nexec clang -march=armv8-a "$@"\n' > "$OUT/cc-rt"; chmod +x "$OUT/cc-rt"
  for src in lib/crypto/src/aead/aes.clvr tests/cases/sec_hw.clvr; do
    CC=$OUT/cc-rt "$CLEVER" secrets "$src" --verify-bin --opt O1,O2,O3,Os > "$OUT/verify-bin.txt" \
      || { echo "FAIL clever secrets $src --verify-bin (run-time choice):"; cat "$OUT/verify-bin.txt"; exit 1; }
    grep -qE '\$hw +-O' "$OUT/verify-bin.txt" || { echo "FAIL $src: no \$hw copy was checked"; cat "$OUT/verify-bin.txt"; exit 1; }
    echo "ok   $src, no CPU named: PASS ($(grep -cE ' PASS$' "$OUT/verify-bin.txt") rows, $(grep -cE '\$(hw|ref) ' "$OUT/verify-bin.txt") of them copies)"
  done
  "$CLEVER" secrets lib/crypto/src/ec/x25519.clvr --verify-bin --dit --json > "$OUT/verify-bin.json"
  python3 -c 'import json,sys; d=json.load(open(sys.argv[1]))["verify_bin"]; assert d["verdict"]=="PASS" and d["dit"]; fs=[f for x in d["files"] for f in x["functions"] if f["entry"]]; assert fs and all(f["wrapper"]["sets_dit"] and f["wrapper"]["calls_stack_scrub"] for f in fs), fs; print(f"ok   --json --dit: {len(fs)} entries set DIT and call the scrub")' "$OUT/verify-bin.json"
  # it must fail where it should: a division in secret code, and the barriers stripped
  if "$CLEVER" secrets tests/sec/verify_bin_div.clvr --verify-bin > "$OUT/verify-bin-neg.txt"; then
    echo "FAIL --verify-bin passed a udiv in secret code"; exit 1
  fi
  grep -q "division instruction" "$OUT/verify-bin-neg.txt" || { cat "$OUT/verify-bin-neg.txt"; exit 1; }
  echo "ok   tests/sec/verify_bin_div.clvr: FAIL as it must ($(grep -o 'udiv[^;]*' "$OUT/verify-bin-neg.txt" | head -1))"
  if "$CLEVER" secrets tests/cases/sec_agg.clvr --verify-bin --control strip-barriers > "$OUT/verify-bin-neg.txt"; then
    echo "FAIL --verify-bin passed the build without barriers"; exit 1
  fi
  echo "ok   sec_agg.clvr with the barriers stripped: FAIL as it must ($(grep -c 'has none' "$OUT/verify-bin-neg.txt") functions lost their barriers)"
fi

if [[ "${SKIP_TBL16:-0}" != 1 ]]; then  # tests/run.sh has it as a section of its own
  echo "== tbl16 on every lowering: values, branches, data-dependent addresses"
  python3 tests/sec/check_tbl16.py
fi
echo "tests/sec: all checks passed"
