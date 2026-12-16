#!/usr/bin/env python3
"""A function of N nested `if`s, each with a statement before the next: gen_deep_if.py N"""
import sys

n = int(sys.argv[1])
print("export fun deep(a: U32, b: U32): U32 {\n  var r = 0u32")
for i in range(n):
    print(f"  if (a ^ {i}u32 > b) {{ r = r +% {i}u32")
print("  " + "}" * n + "\n  r\n}")
