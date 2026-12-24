"""Expected outputs of the `loops` cases of SPEC-v2 §5 (tests/cases/loop_*.clvr): `break`
in every kind of loop, and `while (c) decreases (m)` with its measure check. Loaded by
tools/gen_case_expects.py, which calls `register`.

Each model follows the Clever source operation by operation, in Clever's evaluation order,
and raises `Trap` where the program traps. A `while` is modelled by `while_loop` below,
which is SPEC-v2 §5.2 written out: condition, measure, the check (from the second
iteration on), body. Nothing here is derived from `clever run`.
"""

M8, M16, M32, M64 = (2**w - 1 for w in (8, 16, 32, 64))
MEASURE = "loop measure did not decrease"


class Break(Exception):
    pass


class Return(Exception):
    def __init__(self, v):
        self.v = v


def register(m):
    Trap, Out = m.Trap, m.Out
    OOB = m.OOB
    add, sub, mul, div, rem = m.add, m.sub, m.mul, m.div, m.rem
    wadd, wsub, wmul = m.wadd, m.wsub, m.wmul
    CASE = m.CASE

    def at(s, i):
        if i >= len(s):
            raise Trap(OOB)
        return s[i]

    def while_loop(cond, measure, body):
        """SPEC-v2 §5.2. `body` raises Break for `break`."""
        prev = None
        while True:
            if not cond():
                return
            cur = measure()
            if prev is not None and not cur < prev:
                raise Trap(MEASURE)
            prev = cur
            try:
                body()
            except Break:
                return

    # ------------------------------------------------------------------ index_const_place
    # the array before the index; an index may have effects, on its own array too

    T = [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]
    P_B = [20, 21, 22, 23]
    TWO = [[1, 2, 3, 4], [5, 6, 7, 8]]

    def branchy(d, i):
        return T[(d[i] if i < 4 else 0) & 15]

    def parts(k):
        k1 = wadd(64, k, 1)
        k2 = wadd(64, k1, 1)
        return Out(wadd(32, wmul(32, P_B[k1 & 3], 1000), TWO[1][k2 & 3]), ("k", k2))

    def moving(k):
        k1 = wadd(64, k, 1)
        return Out(TWO[k & 1][k1 & 3], ("k", k1))

    def changed(i):
        return [1, 2, 3, 4][i & 3] + 9

    CASE["index_const_place"] = [
        ("branchy", branchy, [[[7, 200, 15, 16], i] for i in (0, 1, 2, 3, 4)]),
        ("parts", parts, [[0], [1], [M64]]),
        ("moving", moving, [[0], [1], [2], [M64]]),
        ("changed", changed, [[0], [1], [3]]),
    ]

    # ------------------------------------------------------------------ loop_break

    def for_break(s, stop):
        t = 0
        for i in range(len(s)):
            if at(s, i) == stop:
                break
            t = add(64, t, at(s, i))
        return t

    def chunk_break(s):
        s = list(s)
        n = 0
        for i in range(len(s) // 2):
            c = s[2 * i:2 * i + 2]           # the chunk is a copy, written back after
            c[1] = add(64, c[1], 1)
            if c[0] == 0:
                s[2 * i:2 * i + 2] = c
                break
            c[0] = mul(64, c[0], 2)
            n = add(64, n, 1)
            s[2 * i:2 * i + 2] = c
        return Out(n, ("s", s))

    def while_break(x0, stop):
        st = {"x": x0, "steps": 0}

        def body():
            if st["x"] == stop:
                raise Break
            st["x"] = div(st["x"], 2)
            st["steps"] = add(64, st["steps"], 1)
        while_loop(lambda: st["x"] > 0, lambda: st["x"], body)
        return add(64, mul(64, st["steps"], 1000), st["x"])

    def nested(n, mm, lim):
        t = 0
        for i in range(n):
            for j in range(mm):
                if j == lim:
                    break
                t = add(32, t, 1)
            t = add(32, t, 100)
        return t

    def digits(s):
        t = 0
        for i in range(len(s)):
            st = {"x": at(s, i), "d": 0}

            def body():
                if st["d"] == 3:
                    raise Break
                st["x"] = div(st["x"], 10)
                st["d"] = add(64, st["d"], 1)
            while_loop(lambda: st["x"] > 0, lambda: st["x"], body)
            t = add(64, t, mul(64, st["d"], 10))
        return t

    def lit_break(a, stop):
        t = 0
        for i in range(8):
            if a[i] == stop:
                break
            t = add(64, t, mul(64, a[i], add(64, i, 1)))
        return t

    def expr_break(s):
        t = 0
        for i in range(len(s)):
            if at(s, i) > 100:
                break
            v = mul(64, at(s, i), 2)
            t = add(64, t, v)
        return t

    def two_loops(n):
        t = 0
        for i in range(n):
            t = add(64, t, 1)
            break
        for i in range(n):
            if i == 3:
                break
            t = add(64, t, 10)
        return t

    def par_inner(buf):
        buf = list(buf)
        for i in range(len(buf) // 4):
            for j in range(4):
                if buf[4 * i + j] == 0:
                    break
                buf[4 * i + j] = mul(64, buf[4 * i + j], 2)
        return Out(None, ("buf", buf))

    S = [5, 7, 9, 11]
    A8 = [1, 2, 3, 4, 5, 6, 7, 8]
    CASE["loop_break"] = [
        ("forBreak", for_break, [
            [S, 5],                     # first iteration
            [S, 9],                     # middle
            [S, 11],                    # last
            [S, 4],                     # never
            [[], 0],
            [[M64, 1, 0], 0],           # overflow before the break
            [[M64, 0, 1], 0],           # break before the overflow
        ]),
        ("chunkBreak", chunk_break, [
            [[0, 1, 2, 3, 4, 5]],       # first chunk
            [[1, 1, 0, 3, 4, 5]],       # middle
            [[1, 1, 2, 3, 0, 5]],       # last
            [[1, 1, 2, 3, 4, 5]],       # never
            [[1, 1, 2, 3, 4]],          # odd length: the last element is not a chunk
            [[1, M64, 0, 0]],           # overflow in the first chunk
            [[]],
        ]),
        ("whileBreak", while_break, [
            [100, 100],                 # first iteration
            [100, 25],                  # middle
            [100, 1],                   # last
            [100, 0],                   # never: the condition ends it
            [100, 7],                   # never
            [0, 0],                     # zero iterations
            [M64, 1],
        ]),
        ("nested", nested, [
            [3, 5, 0], [3, 5, 2], [3, 5, 4], [3, 5, 5], [0, 5, 2], [3, 0, 0],
            [1, M32, 3],
        ]),
        ("digits", digits, [
            [[0, 7, 42, 123, 4567, M64]], [[]], [[1000]],
        ]),
        ("litBreak", lit_break, [
            [A8, 1], [A8, 4], [A8, 8], [A8, 9], [[M64, 1, 1, 1, 1, 1, 1, 1], 1],
            [[1, M64, 0, 0, 0, 0, 0, 0], 0],
        ]),
        ("exprBreak", expr_break, [
            [[1, 2, 3]], [[101, 2]], [[1, 200, 3]], [[1, 2, 300]], [[]],
            [[M64]],                    # the `else` branch overflows
        ]),
        ("twoLoops", two_loops, [[0], [1], [3], [10]]),
        ("parInner", par_inner, [
            [[1, 2, 0, 4, 0, 6, 7, 8, 9, 10, 11, 12, 13]], [[]], [[1, 2, 3, 4]],
        ]),
    ]

    # ------------------------------------------------------------------ loop_while

    def count(lo, n, step):
        st = {"i": lo, "k": 0}

        def body():
            st["i"] = add(64, st["i"], step)
            st["k"] = add(64, st["k"], 1)
        while_loop(lambda: st["i"] < n, lambda: sub(64, n, st["i"]), body)
        return st["k"]

    def grows(n):
        st = {"i": 0}

        def body():
            st["i"] = add(32, st["i"], 1)
        while_loop(lambda: st["i"] < n, lambda: st["i"], body)
        return st["i"]

    def wraps(n, step):
        st = {"i": 0, "k": 0}

        def body():
            st["i"] = wadd(8, st["i"], step)
            st["k"] = add(8, st["k"], 1)
        while_loop(lambda: st["i"] != n, lambda: wsub(8, n, st["i"]), body)
        return st["k"]

    def measure_traps(n, d):
        st = {"i": 0}

        def body():
            st["i"] = add(64, st["i"], 1)
        while_loop(lambda: st["i"] < n, lambda: div(sub(64, n, st["i"]), d), body)
        return st["i"]

    def cond_traps(s, x):
        st = {"i": 0}

        def body():
            st["i"] = add(64, st["i"], 1)
        while_loop(lambda: at(s, st["i"]) != x, lambda: sub(64, len(s), st["i"]), body)
        return st["i"]

    def search(s, x):
        st = {"lo": 0, "hi": len(s)}

        def body():
            if st["lo"] >= st["hi"]:
                raise Break
            mid = add(64, st["lo"], div(sub(64, st["hi"], st["lo"]), 2))
            if at(s, mid) == x:
                raise Return(mid)
            if at(s, mid) < x:
                st["lo"] = add(64, mid, 1)
            else:
                st["hi"] = mid
        try:
            while_loop(lambda: True, lambda: sub(64, st["hi"], st["lo"]), body)
        except Return as r:
            return r.v
        return len(s)

    def zero_prefix(s):
        s = list(s)
        st = {"i": 0}

        def body():
            if at(s, st["i"]) == 0:
                raise Break
            s[st["i"]] = 0
            st["i"] = add(64, st["i"], 1)
        try:
            while_loop(lambda: st["i"] < len(s), lambda: sub(64, len(s), st["i"]), body)
        except Trap:
            raise
        return Out(st["i"], ("s", s))

    def halvings(x0):
        st = {"x": x0, "k": 0}

        def body():
            st["x"] = div(st["x"], 2)
            st["k"] = add(16, st["k"], 1)
        while_loop(lambda: st["x"] > 1, lambda: st["x"], body)
        return st["k"]

    def runs(seed, n):
        st = {"st": seed, "k": 0}

        def nxt():
            st["st"] = wadd(32, wmul(32, st["st"], 1103515245), 12345)
            return rem(st["st"] >> 16, 7) != 0

        def body():
            st["k"] = add(32, st["k"], 1)
        # `&&` short-circuits: `k < n` only when `next` is true
        while_loop(lambda: nxt() and st["k"] < n, lambda: sub(32, n, st["k"]), body)
        return add(32, mul(32, st["k"], 1000), rem(st["st"], 1000))

    def reset(n, lim):
        st = {"i": 0, "k": 0}

        def body():
            st["i"] = add(64, st["i"], 1)
            if st["i"] == lim:
                st["i"] = 0
            st["k"] = add(64, st["k"], 1)
        while_loop(lambda: st["i"] < n, lambda: sub(64, n, st["i"]), body)
        return st["k"]

    def up(n):
        st = {"i": 0}

        def body():
            st["i"] = add(32, st["i"], 1)
        while_loop(lambda: st["i"] < n, lambda: sub(32, n, st["i"]), body)
        return st["i"]

    SORTED = [2, 3, 5, 7, 11, 13, 17]
    CASE["loop_while"] = [
        ("count", count, [
            [0, 10, 1], [0, 10, 3], [0, 10, 10], [10, 10, 1],  # zero iterations
            [11, 10, 1],                # zero iterations: `n - i` is never evaluated
            [0, 10, 0],                 # measure stays equal: trap at the second iteration
            [0, M64, M64],              # one iteration
            [1, M64, M64],              # `i + step` overflows
            [M64 - 3, M64, 1],
        ]),
        ("grows", grows, [[0], [1], [2], [M32]]),
        ("wraps", wraps, [
            [10, 2],                    # 10, 8, 6, 4, 2, then i == n
            [9, 2],                     # ..., 1, then 9 -% 10 = 255: trap
            [0, 1],                     # zero iterations
            [M8, 1],                    # 255 iterations
            [5, 0],                     # equal: trap at the second iteration
        ]),
        ("measureTraps", measure_traps, [
            [5, 1], [0, 0], [3, 0],     # division by zero at the first iteration
            [4, 2],                     # 2, 1, 1: trap at the third iteration
            [1, 2],
        ]),
        ("condTraps", cond_traps, [
            [[4, 5, 6], 4], [[4, 5, 6], 6], [[4, 5, 6], 7], [[], 0],
        ]),
        ("search", search, [
            [SORTED, 2], [SORTED, 7], [SORTED, 17], [SORTED, 4], [SORTED, 1], [SORTED, 99],
            [[], 3], [[5], 5], [[5], 6],
        ]),
        ("zeroPrefix", zero_prefix, [
            [[1, 2, 0, 4]], [[0, 1]], [[1, 2, 3]], [[]], [[9, 0]],
        ]),
        ("halvings", halvings, [[0], [1], [2], [3], [1024], [M16]]),
        ("runs", runs, [[1, 100], [7, 3], [42, 0], [0, M32], [123456789, 20]]),
        ("reset", reset, [[5, 9], [5, 5], [5, 3], [5, 1], [0, 0]]),
        ("up", up, [[0], [1], [1000], [M32 % 100000]]),
    ]

    # ------------------------------------------------------------------ loop_hints
    # `@unroll` / `@rolled` (SPEC-v2 §7.2) mean nothing: these are the plain loops.

    def mix40(a):
        s = 0
        for i in range(40):
            s = wadd(32, s, at(a, i) ^ (s >> 3))
        return s

    def sum8(a):
        s = 0
        for i in range(8):
            s = add(32, s, at(a, i))
        return s

    def squares_until(stop):
        t = 0
        for i in range(12):
            if i == stop:
                break
            t = add(64, t, mul(64, i, i))
        return t

    def hinted_nested(x):
        t = x
        for i in range(4):
            for j in range(3):
                t = add(64, add(64, mul(64, t, 3), i), j)
        return t

    def prefix(k):
        a = [1, 2, 3, 4]
        s = 0
        for i in range(5):
            if i < k:
                s = add(32, s, at(a, i))
        return s

    A40 = [(i * 2654435761) & M32 for i in range(40)]
    CASE["loop_hints"] = [
        ("mix40", mix40, [[A40], [[0] * 40], [[M32] * 40]]),
        ("sumRolled", sum8, [[[1, 2, 3, 4, 5, 6, 7, 8]], [[M32, 0, 0, 0, 0, 0, 0, 1]],
                             [[0, 0, 0, 0, 0, 0, M32, 0]]]),
        ("sumUnrolled", sum8, [[[1, 2, 3, 4, 5, 6, 7, 8]], [[M32, 0, 0, 0, 0, 0, 0, 1]],
                               [[0, 0, 0, 0, 0, 0, M32, 0]]]),
        ("squaresUntil", squares_until, [[0], [1], [5], [11], [12], [M64]]),
        ("nested", hinted_nested, [[0], [3], [M64 // 3 ** 12], [M64 // 3 ** 11]]),
        ("prefix", prefix, [[0], [2], [4], [5], [M64]]),
    ]

    # loop_buf_len (Lower.stableBufs): the same values with the checks the source has
    def lbl_filled(n):
        return [(i * 7 + 3) & M64 for i in range(n)]

    def lbl_stable(n, lo):
        b = [(x + 1) & M64 for x in lbl_filled(n)]
        for i in range(1, len(b)):
            b[i - 1], b[i] = b[i], b[i - 1]
        sf = 0
        for i in range(lo, len(b)):
            sf = (sf + b[i]) & M64
        sw = 0
        for x in b:
            sw = (sw * 31 + x) & M64
        h = 0
        if lo <= len(b):
            for i in range(lo, len(b)):
                h = (h * 31 + b[i]) & M64
        return (sf * 1000003 + sw * 31 + h) & M64

    def lbl_shrinking(n, k, how):
        b = lbl_filled(n)
        s = 0
        for i in range(len(b)):
            if i == k:
                b = b[:1] if how != 2 else lbl_filled(1)
            if i >= len(b):
                raise Trap(OOB)
            s = (s + b[i]) & M64
        return s

    CASE["loop_buf_len"] = [
        ("stable", lbl_stable, [[0, 0], [1, 0], [10, 0], [10, 3], [10, 10], [10, 11], [300, 7]]),
        ("shrinking", lbl_shrinking, [[5, 9, 0], [5, 0, 0], [5, 1, 0], [5, 3, 0], [5, 3, 1],
                                      [5, 3, 2], [5, 0, 2], [0, 0, 0]]),
    ]

    # loop_inv_cond_assign: a `while` condition that assigns a local, under an invariant
    def lica_lastJ(n, x):
        j, i = 0, 0
        while True:
            j = (j + 1) & M64
            if not (i + 1 < n and i < x):
                return j
            i += 1

    def lica_g(m, x):
        b = [(i + 10) & M64 for i in range(m)]
        k = lica_lastJ(m, x)
        if k >= len(b):
            raise Trap(OOB)
        return b[k]

    def lica_f(m):
        b = [(i + 10) & M64 for i in range(m)]
        j, t, s = 0, 0, 0
        while True:
            j = (j + 1) & M64
            if not t < len(b):
                return s
            if j >= len(b):
                raise Trap(OOB)
            s = (s + b[j]) & M64
            t += 1

    CASE["loop_inv_cond_assign"] = [
        ("h", lica_lastJ, [[1, 0], [3, 0], [3, 1], [3, 5], [8, 4]]),
        ("g", lica_g, [[1, 0], [3, 1], [3, 5], [4, 100], [8, 4], [16, 3]]),
        ("f", lica_f, [[1], [4]]),
    ]
