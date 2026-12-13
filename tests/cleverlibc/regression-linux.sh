#!/bin/sh
set -eu
uname -m
test "$(/t/par)" = 140
echo par-ok
test "$(timeout 8 /t/async_sim)" = 288
echo async_sim-ok
timeout 30 /t/async_tcp_1000
timeout 8 /t/sysudp loopback 127.0.0.1
CLEVER_SEED=7 CLEVER_CLOCK=1000 /t/oracles >/tmp/oracle
cmp /tmp/oracle /w/out/io/oracles.want
echo oracles-ok
cd /tmp
mkdir -p data/adir empty single ro
printf hello >single/file
printf secret >ro/secret
ln -s /tmp/ro escape
for i in $(seq 1 513); do printf abc >"data/a$i"; done
printf excluded >data/other
ln -s other data/alink
ln -s gone data/broken
printf 12345678 >big
/t/scan-direct
echo scan-direct-ok
/t/scan-fused
echo scan-fused-ok
mkdir /tmp/mydir
cd /tmp/mydir
status=0
CLEVER_CLOCK=1763018465000000000 SYSIO_NAME=clever /t/sysfs </w/tests/io/sys/fs.in >/tmp/sysout || status=$?
echo sysfs=$status
cat /tmp/sysout
test "$status" -eq 5
cmp /tmp/sysout /w/tests/io/sys/fs.out
echo sysfs-ok
mkdir /tmp/links
cd /tmp/links
printf 1234567 >file
ln -s file linked
ln -s missing dangling
ln -s cyclic cyclic
/t/sysfs links
echo links-ok
cp -R /w/out/io/map/want /tmp/mapped
cd /tmp/mapped
/t/mapfile 100 >/tmp/mapout
diff -u /w/out/io/map/out.want /tmp/mapout
echo mapfile-ok
cp -R /w/tests/io/root /tmp/root
CLEVER_ROOT=/tmp/root /t/scan </dev/null >/tmp/out
diff -u /w/tests/io/world/scan.out /tmp/out
echo scan-ok
