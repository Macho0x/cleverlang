"""Expected outputs of the `concurrency` cases of SPEC-v3 §10 (tests/cases/conc_*.clvr).
Loaded by tools/gen_case_expects.py, which calls `register`.

Each model follows the Clever source operation by operation, in Clever's evaluation order,
and raises `Trap` where the program traps. A parallel `let` is modelled as what §10.4 says
it means: its components evaluated left to right. Nothing here is derived from `clever run`.
"""


def register(m):
    Trap, Out, Tup = m.Trap, m.Out, m.Tup
    add, mul, div, rem = m.add, m.mul, m.div, m.rem
    CASE = m.CASE

    # ------------------------------------------------------------------ conc_parlet

    def sq(x):
        return mul(64, x, x)

    def sum4(a):
        return add(64, add(64, add(64, a[0], a[1]), a[2]), a[3])

    def mix(p, k):
        return add(64, mul(64, p[0], k), p[1])

    def fib(n):
        a, b = 0, 1
        for _ in range(n):
            t = add(64, a, b)
            a, b = b, t
        return a

    def two(a, b):
        x, y = sq(a), sq(b)
        return add(64, x, y)

    def aggr(a):
        t = [a, add(64, a, 1), add(64, a, 2), add(64, a, 3)]
        p = (a, 7)
        s = sum4(t)
        row = [t[1]] * 4
        sq(a)
        mm = mix(p, 3)
        return add(64, add(64, s, row[3]), mm)

    def recs(a, b):
        p = (a, b)
        q = (add(64, b, 1), a)
        return add(64, add(64, add(64, mul(64, p[0], 100), mul(64, p[1], 10)), q[0]), q[1])

    def tup(a, b):
        p, q = add(64, a, 1), b > a
        return mul(64, p, 2) if q else p

    def order(a, b, c):
        x = div(a, b)
        y = mul(32, a, a)
        z = add(8, c, 1)
        return add(64, add(64, x, y), z)

    def loopy(acc, n):
        acc = list(acc)
        for i in range(n):
            f = fib(add(64, acc[0], i))
            g = sq(acc[1])
            acc[0] = rem(f, 50)
            acc[1] = rem(g, 1000)
        return Out(add(64, acc[0], acc[1]), ("acc", acc))

    M32 = 2**32 - 1
    CASE["conc_parlet"] = [
        ("two", two, [[3, 4], [0, 0], [2**32 - 1, 1], [2**32, 1], [1, 2**32]]),
        ("aggr", aggr, [[5], [0], [2**64 - 4], [2**32]]),
        ("recs", recs, [[1, 2], [0, 2**64 - 1], [2**60, 0]]),
        ("tup", tup, [[7, 8], [8, 7], [2**64 - 1, 0], [2**63, 2**64 - 1]]),
        ("order", order, [[10, 3, 4], [10, 0, 255], [2**16, 1, 0], [2**16, 0, 0],
                          [5, 2, 255], [M32, M32, 1]]),
        ("loopy", loopy, [[[3, 4], 5], [[0, 0], 0], [[10, 999], 3], [[90, 2**33], 1]]),
    ]

    # ------------------------------------------------------------------ conc_tasks
    # §10.3: without actors and channels every schedule gives the sequential result.

    def twice(x):
        y = sq(x)
        return add(64, y, y)

    def both(a, b):
        x = sq(a)
        y = twice(b)
        return add(64, x, y)

    def fill(n):
        left = [add(64, n, i) for i in range(4)]
        right = [mul(64, n, i) for i in range(4)]
        return add(64, add(64, add(64, left[0], left[3]), right[1]), right[3])

    def shared(a):
        t = [a, add(64, a, 1), add(64, a, 2), add(64, a, 3)]
        return add(64, add(64, t[0], t[1]), mul(64, t[2], t[3]))

    def fan(n):
        total = 0
        for i in range(n):
            total = add(64, total, add(64, sq(i), 1))
        return total

    def nested(n):
        acc = 0
        for i in range(n):
            a = both(i, add(64, i, 1))
            odd = rem(i, 2) == 1
            skip = twice(i)
            v = a if odd else add(64, a, skip)
            acc = add(64, acc, v)
        return acc

    def boom(a):
        x = sq(a)
        y = add(64, a, 1)
        return add(64, x, y)

    def unawaited(a):
        o0 = twice(a)
        o1 = sq(a)
        return add(64, o0, o1)

    big = 2**32
    CASE["conc_tasks"] = [
        ("pair", both, [[3, 4], [0, 0], [big - 1, 5], [big, 1], [1, 3037000500]]),
        ("pairSync", both, [[3, 4], [0, 0], [big - 1, 5], [big, 1], [1, 3037000500]]),
        ("fill", fill, [[5], [0], [2**64 - 4], [2**62]]),
        ("shared", shared, [[1], [0], [big], [2**64 - 4]]),
        ("fan", fan, [[0], [1], [5], [20]]),
        ("nested", nested, [[0], [1], [4], [9]]),
        ("boom", boom, [[7], [big - 1], [big], [2**64 - 1]]),
        ("unawaited", unawaited, [[3], [big - 1], [big]]),
        ("heapRead", lambda n: add(64, n, 1), [[0], [5], [300]]),
    ]

    # ------------------------------------------------------------------ conc_actors

    def count(a, b):
        n = add(64, add(64, add(64, 0, a), b), 1)
        return add(64, mul(64, n, 1000), 3)

    def count_trap(a, b):
        # the three increments commute; an overflow happens in whichever comes last
        return count(a, b)

    def pipe(n):
        s = 0
        last = 0
        for i in range(n):
            v = mul(64, i, i)
            if v < last:
                s = add(64, s, 1000000)
            last = v
            s = add(64, s, v)
        return s

    def stuck(a):
        raise Trap("deadlock")

    CASE["conc_actors"] = [
        ("count", count_trap, [[1, 2], [0, 0], [5, 7], [2**64 - 2, 1], [2**64 - 1, 1]]),
        ("pipeline", pipe, [[0], [1], [5], [40]]),
        ("stuck", stuck, [[1]]),
    ]

    # ------------------------------------------------------------------ conc_nested
    # §10.4 nested fork-join: every `par(..)` and `par for` is its sequential reading.
    shl, shr, bnot, OOB = m.shl, m.shr, m.bnot, m.OOB
    MEASURE = "recursion measure did not decrease"
    M64 = 2**64 - 1

    def nfib(n):
        if n < 2:
            return n
        a = nfib(n - 1)
        b = nfib(n - 2)
        return add(64, a, b)

    def tsum(v, i, d):
        if i >= len(v) or d == 0:
            return 0
        a = tsum(v, 2 * i + 1, d - 1)
        b = tsum(v, 2 * i + 2, d - 1)
        return add(64, add(64, v[i], a), b)

    def stuck_rec(n):
        if n == 0:
            return 0
        stuck_rec(n - 1)
        raise Trap(MEASURE)  # the second component calls `stuck(n)`: no decrease

    def chunk_count(ln, n):
        return div(ln, n) + (1 if ln % n != 0 else 0)

    def chunks(ln, n, i):
        off = i * n
        return off, min(n, ln - off)

    # `msort` on a[lo:lo+n] with scratch t[lo:lo+n] (the two lists are changed in place)
    def isort(a, lo, n):
        for i in range(1, n):
            x = a[lo + i]
            j = i
            while j > 0 and a[lo + j - 1] > x:
                a[lo + j] = a[lo + j - 1]
                j -= 1
            a[lo + j] = x

    def merge(a, lo, n, h, t, tn):
        i, j = 0, h
        for k in range(n):
            if k >= tn:
                raise Trap(OOB)
            if j >= n or (i < h and a[lo + i] <= a[lo + j]):
                t[lo + k] = a[lo + i]
                i += 1
            else:
                t[lo + k] = a[lo + j]
                j += 1

    def msort(a, t, lo, n, tn, d):
        if n <= 3 or d == 0:
            isort(a, lo, n)
            return
        h = n - n // 2
        ca, ct = chunk_count(n, h), chunk_count(tn, h)
        if ca != ct:
            raise Trap(OOB)
        for i in range(ca):
            off, ln = chunks(n, h, i)
            _, tln = chunks(tn, h, i)
            msort(a, t, lo + off, ln, tln, d - 1)
        merge(a, lo, n, h, t, tn)
        if tn != n:
            raise Trap(OOB)
        for k in range(n):
            a[lo + k] = t[lo + k]

    def sort(a, t):
        a, t = list(a), list(t)
        msort(a, t, 0, len(a), len(t), 64)
        return Out(None, ("a", a), ("t", t))

    def zip_bad(a, b):
        a = list(a)
        ca, cb = chunk_count(len(a), 2), chunk_count(len(b), 2)
        if ca != cb:
            raise Trap(OOB)
        for i in range(ca):
            a[2 * i] = b[2 * i]
        return Out(None, ("a", a), ("b", list(b)))

    def zip_sizes(a, b):
        a = list(a)
        ca, cb = chunk_count(len(a), 1), chunk_count(len(b), 3)
        if ca != cb:
            raise Trap(OOB)
        for i in range(ca):
            off, ln = chunks(len(b), 3, i)
            s = sum(b[off:off + ln]) % 2**32
            a[i] = (s + i) % 2**32
        return Out(None, ("a", a))

    def queens(n, cols, d1, d2, row):
        if row >= n:
            return 1
        counts = [0] * 16
        full = shl(64, 1, n) - 1
        free = full & bnot(64, cols | d1 | d2)
        for c in range(16):
            if c < n and (shr(64, free, c) & 1) == 1:
                b = shl(64, 1, c)
                counts[c] = queens(n, cols | b, shl(64, d1 | b, 1) & full,
                                   shr(64, d2 | b, 1), row + 1)
        s = 0
        for c in range(16):
            s = add(64, s, counts[c])
        return s

    def nqueens(n):
        return 0 if n > 16 else queens(n, 0, 0, 0, 0)

    def nest(buf, n):
        buf = list(buf)
        for i in range(chunk_count(len(buf), n)):
            off, ln = chunks(len(buf), n, i)
            for j in range(chunk_count(ln, 2)):
                buf[off + 2 * j] = add(64, mul(64, i, 10), j)
        return Out(None, ("buf", buf))

    def nest_call(buf, n):
        buf = list(buf)
        for i in range(chunk_count(len(buf), n)):
            off, ln = chunks(len(buf), n, i)
            for j in range(chunk_count(ln, 2)):
                p = off + 2 * j
                buf[p] = add(64, add(64, buf[p], i), j)
        return Out(None, ("buf", buf))

    def pair(a):
        p, q = add(64, a, 1), add(64, a, 2)
        return mul(64, p, q)

    def rowsum(k):
        a = [0] * 8
        for i in range(8):
            a[i] = add(64, mul(64, k, i), pair(i))
        s = 0
        for i in range(8):
            s = add(64, s, a[i])
        return s

    def both3(a):
        u, v = mul(64, a, 2), mul(64, a, 3)
        return add(64, u, v)

    def mixed(a):
        x = pair(a)
        y = rowsum(a)
        z = both3(a)
        return add(64, add(64, x, y), z)

    perm = [5, 3, 9, 1, 7, 2, 8, 2, 0, 4]
    big = [(i * 2654435761) % 1000 for i in range(37)]
    # ------------------------------------------------------------------ conc_heapread
    # §2.3, §10.4: components and `par for` bodies read captured heap values; the meaning is
    # the sequential reading.

    def idx_(b, i):
        if i >= len(b):
            raise Trap(OOB)
        return b[i]

    def ramp(n, k):
        return [add(64, mul(64, i, k), 1) for i in range(n)]

    def sum_range(b, lo, hi):
        s = 0
        for i in range(lo, hi):
            s = add(64, s, idx_(b, i))
        return s

    def halves(n):
        b = ramp(n, 3)
        h = n // 2
        x = sum_range(b, 0, h)
        y = sum_range(b, h, n)
        return add(64, mul(64, x, 1000000), y)

    def fields(n):
        name, words = n % 7, ramp(n, 2)
        a = add(64, sum_range(words, 0, len(words)), name)
        b = sum_range(words, 1, len(words))
        c = idx_(words, 0)
        e = name
        return add(64, add(64, add(64, a, mul(64, b, 10)), mul(64, c, 100)), mul(64, e, 1000))

    def pfor(n):
        b = ramp(n, 5)
        out = [0] * 8
        for i in range(8):
            s = 0
            for w in b:
                s = add(64, s, mul(64, w, add(64, i, 1)))
            out[i] = add(64, add(64, s, idx_(b, rem(i, len(b)))), len(b))
        t = 0
        for i in range(8):
            t = add(64, mul(64, t, 31), out[i])
        return t

    def chunked(n):
        b = ramp(n, 7)
        c = list(b)
        for i in range((n + 2) // 3):
            for j in range(3 * i, min(n, 3 * i + 3)):
                b[j] = add(64, b[j], idx_(c, i))
        t = 0
        for i in range(n):
            t = add(64, add(64, mul(64, t, 3), b[i]), c[i])
        return t

    def hsum(l, r, v, i, d):
        if i == 0 or d == 0:
            return 0
        a = hsum(l, r, v, idx_(l, i), d - 1)
        b = hsum(l, r, v, idx_(r, i), d - 1)
        return add(64, add(64, a, b), idx_(v, i))

    def htree(n):
        l, r, v = [0], [0], [0]
        for i in range(1, n + 1):
            l.append(2 * i if 2 * i <= n else 0)
            r.append(2 * i + 1 if 2 * i + 1 <= n else 0)
            v.append(mul(64, i, i))
        return hsum(l, r, v, 1, 64)

    def compare(n, k):
        x = n == k
        return (1 if x else 0) + 10

    def mutread(n):
        b = ramp(n, 4)
        x = idx_(b, 0)
        y = idx_(b, len(b) - 1)
        b.append(add(64, x, y))
        return add(64, b[-1], len(b))

    def oob(n, k, z):
        b = ramp(n, 1)
        x = idx_(b, k)
        y = div(7, z)
        return add(64, x, y)

    CASE["conc_heapread"] = [
        ("halves", halves, [[0], [1], [10], [1001]]),
        ("fields", fields, [[0], [1], [9], [40]]),
        ("pfor", pfor, [[0], [1], [5], [300]]),
        ("chunked", chunked, [[0], [1], [2], [10], [31]]),
        ("tree", htree, [[0], [1], [2], [100], [1000]]),
        ("compare", compare, [[0, 0], [4, 4], [4, 5]]),
        ("mutread", mutread, [[0], [1], [5]]),
        ("oob", oob, [[3, 3, 0], [3, 2, 0], [3, 2, 1], [0, 0, 1]]),
    ]

    # ------------------------------------------------------------------ conc_par_literal
    # §2.3: a `par for` body lends literals and constants of `Bytes`

    def par_literal(out):
        out = list(out)

        def put(c, at, s):
            for i, x in enumerate(s):
                if at + i < 8:
                    out[8 * c + at + i] = x

        for i in range(8):
            put(i, 0, b"E" if i % 2 == 0 else b"o")
            put(i, 1, b"<>")
            put(i, 3, b"abc")
            put(i, 6, [b"xy", b"wxyz"][i % 2])
        return Out(None, ("out", out))

    CASE["conc_par_literal"] = [("fill", par_literal, [[[0] * 64], [list(range(64))]])]

    # ------------------------------------------------------------------ conc_enumtree
    # §2.3, §10.4 over recursive enums (§1.7 D4): trees as Python tuples, the parallel
    # `let`s read left to right.
    W64 = 1 << 64

    def build(h, x, k):
        if h == 0:
            return None
        return (build(h - 1, 2 * x, k), (x * k) % W64, build(h - 1, 2 * x + 1, k))

    def esum(t, d):
        if t is None:
            return 0
        l, v, r = t
        a = esum(l, max(d - 1, 0))
        b = esum(r, max(d - 1, 0))
        return add(64, add(64, a, v), b)

    def left_leaves(t):
        if t is None:
            return 0
        l, _, r = t
        here = 1 if l is None else 0
        a = left_leaves(l)
        b = left_leaves(r)
        return add(64, add(64, a, b), here)

    def rose(h, w, x):
        return (x, forest(h, w, w, x))

    def forest(h, w, i, x):
        if h == 0 or i == 0:
            return []
        return [rose(h - 1, w, (x * 10 + i) % W64)] + forest(h, w, i - 1, x)

    def rsum(r, z, y):
        v, kids = r
        q = div(1000000, 0 if v == z else v)
        o = add(64, M64, v) if v == y else v
        return add(64, add(64, q, o), fsum(kids, z, y))

    def fsum(f, z, y):
        if not f:
            return 0
        a = rsum(f[0], z, y)
        b = fsum(f[1:], z, y)
        return add(64, a, b)

    def per_chunk(h):
        t = build(h, 1, 3)
        out = [add(64, esum(t, 2), i) for i in range(4)]
        return add(64, add(64, add(64, out[0], mul(64, out[1], 2)), mul(64, out[2], 3)),
                   mul(64, out[3], 4))

    CASE["conc_enumtree"] = [
        ("treeSum", lambda h, k, d: esum(build(h, 1, k), d),
         [[0, 1, 3], [1, 5, 0], [3, 1, 2], [10, 7, 3], [12, 1, 20], [4, 1229782938247303441, 1],
          [3, 2**63, 2]]),
        ("leaves", lambda h: left_leaves(build(h, 1, 1)), [[0], [1], [4], [9]]),
        ("roseSum", lambda h, w, z, y: rsum(rose(h, w, 1), z, y),
         [[0, 3, 0, 0], [2, 3, 0, 0], [3, 2, 0, 0], [3, 2, 112, 121], [3, 2, 121, 112],
          [4, 3, 1213, 0], [2, 2, 1, 0]]),
        ("perChunk", per_chunk, [[0], [1], [5]]),
    ]

    # ------------------------------------------------------------------ conc_heapmsg
    # §10.11: heap values moved between tasks; buffers as Python lists (copies at a send
    # and an await are what the program sees: values).

    def hramp(n, k):
        return [add(64, mul(64, i, k), 1) for i in range(n)]

    def htotal(b):
        s = 0
        for x in b:
            s = add(64, s, x)
        return s

    def hresults(n):
        x = hramp(n, 2)
        z = hramp(n, 3)
        return add(64, add(64, add(64, mul(64, htotal(x), 1000000), mul(64, htotal(x), 1000)),
                           htotal(z)), len(x))

    def hsiblings(n):
        a, b = hramp(n, 5), hramp(n + 1, 1)
        c = add(64, htotal(a), htotal(b))
        d = add(64, htotal(b), htotal(a))
        return add(64, mul(64, c, 3), d)

    def hkeepdrop(n):
        s = 0
        for i in range(n):
            b = [(i + j) % 256 for j in range(i % 9)]
            h = len(b)
            for x in b:
                h = h * 31 % 1000003 + x
            s = (s * 7 + h) % 1000000007
        return s

    def hafter(n):
        b = hramp(n, 1)
        r = htotal(b)
        b = b + [1000]
        return add(64, mul(64, r, 10000), htotal(b))

    def hactor(n):
        count, t = 0, 0
        for i in range(n):
            count = add(64, count, i)
            t = add(64, count, i)
        return add(64, mul(64, t, 10), 3)

    def hstrings(n):
        s = 0
        for i in range(n):
            s = add(64, mul(64, s, 10), 4 if i % 2 == 0 else 5)
        return s

    def hleftover(n):
        return add(64, 0, n) if n > 2 else n

    def hmoved(n):
        b = hramp(n, 2)
        return add(64, mul(64, htotal(b + [100]), 1000), htotal(b))

    def hloopmove(n):
        s = 0
        for i in range(n):
            s = add(64, s, htotal(hramp(i, 1)))
        return s

    def hlent(n):
        a = [5] + list(range(n))
        b = [mul(64, 2, i) for i in range(n)]
        return add(64, add(64, add(64, mul(64, htotal(a), 1000000), mul(64, htotal(b), 1000)),
                           5), n)

    def hlogs(k):
        n = 3 * k
        size = add(64, mul(64, 1 + n, 1000), n)
        t = 9 + k * (0 + 1 + 2)
        return add(64, add(64, mul(64, size, 1000), t), 1)

    def hrecordloan(n):
        # The spawned task writes 4 into the lent words and n + 2 into the lent report.
        # Both leaves are detached before the spawn, so the parent's aliases still read n.
        return add(64, add(64, add(64, 4, add(64, n, 2)), n), n)

    CASE["conc_heapmsg"] = [
        ("results", hresults, [[0], [1], [5], [300]]),
        ("siblings", hsiblings, [[0], [4], [100]]),
        ("keepdrop", hkeepdrop, [[0], [1], [20], [500]]),
        ("afterSend", hafter, [[0], [4], [50]]),
        ("actor", hactor, [[0], [1], [4], [40]]),
        ("strings", hstrings, [[0], [1], [5], [12]]),
        ("leftover", hleftover, [[0], [2], [3], [10]]),
        ("movedIn", hmoved, [[0], [4], [200]]),
        ("loopMove", hloopmove, [[0], [1], [5], [60]]),
        ("lent", hlent, [[0], [1], [10], [300]]),
        ("logs", hlogs, [[0], [1], [4], [60]]),
        ("recordLoan", hrecordloan, [[0], [7]]),
    ]

    # ------------------------------------------------------------------ conc_types
    # §10.1: tasks, actors and channels passed to suspend functions; results are the same
    # for every schedule (the actor's updates commute, a channel delivers in order).

    def shared(n):
        s = 0
        for i in list(range(0, n)) + list(range(100, 100 + n)):
            s = add(64, s, i)
        return add(64, mul(64, s, 1000), 2 * n)

    def piped(n):
        s = 0
        for i in range(n):
            s = add(64, rem(mul(64, s, 7), 1000003), mul(64, i, 3))
        return s

    def awaited(a, b):
        return add(64, mul(64, mul(64, a, 2), 1000), add(64, b, 1))

    def herd(n):
        s = 0
        for w in range(4):
            for i in range(n):
                s = add(64, s, add(64, mul(64, w, 1000), i))
        return s

    CASE["conc_types"] = [
        ("shared", shared, [[0], [5], [40]]),
        ("piped", piped, [[0], [1], [10], [50]]),
        ("awaited", awaited, [[4, 5], [0, 0], [2**63, 1], [1, 2**64 - 1]]),
        ("herd", herd, [[0], [1], [7], [50]]),
    ]

    CASE["conc_nested"] = [
        ("pfib", nfib, [[0], [1], [2], [20]]),
        ("treeSum", lambda v: tsum(v, 0, 64),
         [[[]], [[5]], [[1, 2, 3, 4, 5, 6, 7]], [list(range(100))], [[M64, 0, 1]],
          [[1, M64, 0, 0, 1]]]),
        ("treeSumDepth", lambda v, d: tsum(v, 0, d),
         [[[1, 2, 3, 4, 5, 6, 7], 2], [[1, 2, 3, 4, 5, 6, 7], 0], [list(range(40)), 3]]),
        ("pstuck", stuck_rec, [[0], [1], [3]]),
        ("sort", sort, [[perm, [0] * 10], [[], []], [[3, 1], [0, 0]], [[4, 3, 2, 1], [9, 9, 9, 9]],
                        [big, [0] * 37], [[M64, 0, M64, 1, 2, 0], [0] * 6],
                        [perm, [0] * 4], [perm, [0] * 9]]),
        ("zipBad", zip_bad, [[[1, 2, 3], [4, 5, 6]], [[1, 2, 3], [4, 5, 6, 7, 8]], [[], []]]),
        ("zipSizes", zip_sizes, [[[0, 0, 0], [1, 2, 3, 4, 5, 6, 7]], [[0, 0], [M32, 1, 0, 2]],
                                 [[0, 0], [1, 2]]]),
        ("nqueens", nqueens, [[0], [1], [2], [4], [6], [8], [17]]),
        ("nest", nest, [[[0] * 7, 3], [[0] * 4, 1], [[9] * 5, 5]]),
        ("nestCall", nest_call, [[[1] * 5, 3], [[0, M64], 1], [[M64, 0], 2]]),
        ("mixed", mixed, [[5], [0], [2**32], [2**61]]),
    ]
