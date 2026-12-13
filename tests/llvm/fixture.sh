#!/bin/sh
# Generate a deterministic workload on the container's own filesystem.
set -eu
sh "${SRC:-/src}"/cleverlibc/tree.sh
awk 'BEGIN {for (i=1;i<=200000;i++) print i ",sample," i ",ok"}' >numbers.csv
mkdir -p corpus
: >find.want
: >rg.want
for d in 0 1 2 3 4 5 6 7; do
  dir=corpus/part$d
  mkdir -p "$dir"
  echo 'ALPHA 998 end' >"$dir/skip.md"
  for j in $(seq 0 31); do
    n=$(printf '%03d' "$((32*d+j))")
    path="$dir/file$n.txt"
    echo "$path" >>find.want
    awk -v n="$n" 'BEGIN {
      for (i=0; i<128; i++) print "ALPHA distractor: this line is deliberately ordinary."
      print (n%2 ? "ALPHA " : "BETA ") n " end"
      print "GAMMA 123 end"
    }' >"$path"
    if [ "$((j%2))" = 1 ]; then key=ALPHA; else key=BETA; fi
    echo "$path:129:$key $n end" >>rg.want
  done
done
printf '20000100000\n' >sum.want
grep -E '^root:.*:0:0:' /etc/passwd >passwd.want
