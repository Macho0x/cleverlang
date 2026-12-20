#!/bin/sh
set -eu
cd /tmp
uname -m
sh /src/llvm/fixture.sh
for impl in c musl llvm; do
  b=/binset/$impl
  echo "=== $impl"
  timeout 30 "$b/clever-sum" numbers.csv 3 , 4 >"$impl.sum"
  cmp sum.want "$impl.sum"
  cat "$impl.sum"
  timeout 30 "$b/clever-find" -j 1 -g '*.txt' corpus >"$impl.find"
  LC_ALL=C sort "$impl.find" >sorted
  cmp find.want sorted
  (cd /etc && timeout 30 "$b/clever-rg" '^root:.*:0:0:' passwd) >"$impl.passwd"
  cmp passwd.want "$impl.passwd"
  cat "$impl.passwd"
  timeout 30 "$b/clever-rg" -j 1 -n -g '*.txt' '^(ALPHA|BETA) [0-9]{3} end$' corpus >"$impl.rg"
  cmp rg.want "$impl.rg"
  wc -l "$impl.find" "$impl.rg"
  head -2 "$impl.rg"
  sha256sum "$impl.sum" "$impl.find" "$impl.passwd" "$impl.rg"
done
for ext in sum find passwd rg; do
  cmp "c.$ext" "llvm.$ext"
  cmp "musl.$ext" "llvm.$ext"
done
echo "PASS exact three-way output and independent fixture checks"
if [ -x /binset/llvm/clever-json ]; then
  json=/binset/llvm/clever-json
  timeout 10 "$json" '  { "ok" : true, "x" : [ 1, 2, 3 ], "k" : "with  spaces" , "inside": { "v": 42 }  }  ' >minified
  echo '{"ok":true,"x":[1,2,3],"k":"with  spaces","inside":{"v":42}}' >expected
  cmp minified expected
  cat minified
  rc=0
  timeout 10 "$json" '{ "x": [1,] }' || rc=$?
  test "$rc" = 9
  echo "PASS clever-json minify and invalid input exit=$rc"
fi
