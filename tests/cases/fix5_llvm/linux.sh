#!/bin/sh
# Inside a Linux container with gcc or clang (run.sh linux): the C hosts against objects of
# the library IR. /s is this directory, /sec is tests/sec, /o holds the objects and abi.h.
cd /tmp
cc=clang
command -v gcc > /dev/null && cc=gcc
g="$cc -O1 -w -I/o"
bad=0
want() { w=$1; shift; "$@" > log 2>&1; r=$?; [ $r = $w ] || { echo "$*: exit $r, want $w"; tail -3 log; bad=1; }; }
$g /s/abi_host.c /o/abi.o -o abi && want 0 ./abi
$g -fno-builtin /s/names_host.c /o/names.o -o names && want 0 ./names
$g /s/div128_host.c /o/div128.o -o div128 && want 0 ./div128
# lazily and eagerly bound: the first call through a lazy PLT saves registers on the stack
for link in lazy now; do
  $g -Wl,-z,$link -DSEAL=seal /sec/zeroize_driver.c /o/zeroize.o -o zero && want 0 ./zero clean
  $g -Wl,-z,$link -DSEAL=sealDeep -DSCAN_BYTES=262144 /sec/zeroize_driver.c /o/zeroize_deep.o -o deep && want 0 ./deep clean
done
$g -DSEAL=seal /sec/zeroize_driver.c /o/keep.o -o keep && want 0 ./keep residue
$g -pthread /s/stack_host.c /o/stack.o -o stack
for f in 0 1 2 3; do for t in main thread; do
  want 0 ./stack $f 1000 $t
  # emulated x86-64 hangs on ud2 instead of delivering the signal
  [ "$(uname -m)" = x86_64 ] || want 133 ./stack $f 100000000 $t
done; done
for x in abi names div128 zero deep keep stack; do [ -x $x ] || { echo "$x was not built"; bad=1; }; done
exit $bad
