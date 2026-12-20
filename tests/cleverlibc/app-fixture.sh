#!/bin/sh
set -eu
mkdir -p fixture/sub
printf 'coffee,small,3\ntea,large,7\n' >fixture/orders.csv
printf 'needle\nhay\n' >fixture/sub/test.txt
sum=$("$B/clever-sum" fixture/orders.csv)
echo "sum=$sum"
test "$sum" = 10
"$B/clever-find" fixture >paths
sort paths >sorted
printf 'fixture/orders.csv\nfixture/sub/test.txt\n' >expected
cmp expected sorted
cat sorted
match=$("$B/clever-rg" needle fixture)
echo "$match"
test "$match" = fixture/sub/test.txt:needle
"$B/dulce" -s --json fixture >rows
test "$(wc -l <rows)" -eq 4
grep '"path":"fixture".*"apparent":38,"files":2' rows
grep '"path":"fixture/sub/test.txt".*"apparent":11,"files":1' rows
python3 sum.py
python3 find.py "$B/clever-find"
python3 rg.py "$B/clever-rg"
python3 tests/scan.py
