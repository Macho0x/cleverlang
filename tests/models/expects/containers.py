"""Expected outputs of the container cases of SPEC-v3 §2.13 (`Buf<T>` of any element type,
`Map<K, V>` of any value type): tests/cases/heap_elem_* and mem_limit_heap_elem. Loaded by
tools/gen_case_expects.py, which calls `register`.

Independent of the compiler: elements are Python values (records as tuples, which compare
field by field like a derived `Ord`), sorts are Python's `sorted` (stable), maps are dicts
iterated in key order. The heap model of `mem_limit_heap_elem` reimplements the accounting
of SPEC-v3 §2.4 with nested blocks (a `Buf` of buffers holds blocks, each counted on its own)
and the drop and share rules of §2.13: the last reference to a buffer of heap elements drops
every element, and a copy of a shared buffer shares them.
"""
import heapq

M64 = (1 << 64) - 1
OOM = "out of memory"


def lcg(x):
    return (x * 6364136223846793005 + 1442695040888963407) & M64


def gen(n, m, seed):
    """`gen` of heap_elem_records: records (k, v)."""
    out, x = [], seed
    for i in range(n):
        x = lcg(x)
        out.append(((x >> 33) % m, i))
    return out


def digest(b):
    h = len(b)
    for k, v in b:
        h = (h * 1000003 + k * 65599 + v) & M64
    return h


def register(m):
    Trap = m.Trap
    CASE = m.CASE

    def ck(v):
        if v < 0 or v > M64:
            raise Trap("overflow")
        return v

    # ------------------------------------------------------------------ heap_elem_records

    def basics(n):
        b = [(i, i * 10) for i in range(n)]
        s = sum(v + k for k, v in b)
        c = list(b)
        if b:
            b[0] = (77, 700)
        q = b.pop() if b else None
        g = b[1] if len(b) > 1 else None
        b.append((5, 5))
        c0 = c[0][1] if c else 999
        b0 = b[0][1] if b else 999
        return ck(s * 1000 + c0 + b0 + len(c) * 7 + len(b) * 11 + (q[1] if q else 3) +
                  (g[0] if g else 4) + 100000)

    def ops(n, k):
        b = gen(n, 50, 9)[:k]
        t1 = digest(b)
        b = b + [(1, 2)] * (k + 3 - len(b))
        t2 = digest(b)
        cl = digest(b[1:3]) if 1 <= len(b) and 2 <= len(b) - 1 else 1
        a = b + b
        eq = 1 if a == b else 0
        a = a[:len(b)]
        eq2 = 1 if a == b else 0
        return (t1 + t2 * 3 + cl * 5 + eq * 7 + eq2 * 11) & M64

    def lower_bound(a, x):
        return next((i for i, y in enumerate(a) if not y < x), len(a))

    def upper_bound(a, x):
        return next((i for i, y in enumerate(a) if x < y), len(a))

    def sorts(n, mm, seed):
        a = sorted(gen(n, mm, seed))
        b = sorted(gen(n, mm, seed), key=lambda p: -p[0])
        x = (mm // 2, 0)
        i, j = lower_bound(a, x), upper_bound(a, x)
        return (digest(a) + digest(b) * 3 + 5 + i * 7 + j * 11) & M64

    def edits(n, seed):
        b = gen(n, 6, seed)
        if len(b) < 1:
            raise Trap(m.OOB)
        b.insert(1, (99, 99))
        r = b.pop(2) if len(b) > 2 else None
        if b:
            s = b[0]
            b[0] = b[-1]
            b.pop()
        else:
            s = None
        b = [p for p in b if p[0] % 2 == 0]
        b.reverse()
        if len(b) >= 2:
            b[0], b[1] = b[1], b[0]
        has = 1 if (99, 99) in b else 0
        ix = b.index((99, 99)) if (99, 99) in b else 1000
        e = sorted(set(b))
        first = b[0][1] if b else 19
        last = b[-1][1] if b else 23
        return (digest(b) + digest(e) * 3 + has * 5 + ix * 7 + (r[1] if r else 13) * 11 +
                (s[1] if s else 17) * 13 + first + last * 17) & M64

    def queues(n, seed):
        from collections import deque
        d, h, x, t = deque(), [], seed, 0
        for i in range(n):
            x = lcg(x)
            op = (x >> 40) % 5
            p = ((x >> 20) % 100, i)
            if op == 0:
                d.append(p)
            elif op == 1:
                d.appendleft(p)
            elif op == 2:
                t = (t * 31 + (d.popleft()[1] if d else 7)) & M64
            elif op == 3:
                t = (t * 37 + (d.pop()[1] if d else 11)) & M64
            else:
                heapq.heappush(h, p)
        while h:
            t = (t * 41 + heapq.heappop(h)[1]) & M64
        return (t + len(d)) & M64

    def shapes(n):
        # (tag, fields): Dot 0, Circle 1, Rect 2 in declaration order
        b = [(1, i) if i % 3 == 0 else (2, i, 2) if i % 3 == 1 else (0,) for i in range(n)]
        s = sum(x[1] if x[0] == 1 else x[1] * x[2] if x[0] == 2 else 1 for x in b)
        order = 0
        for x in sorted(b):
            order = order * 3 % 1000000007 + x[0]
        return ck(s * 1000000 + order % 1000000)

    def options(n):
        s = sum(100 if i % 3 == 0 else i for i in range(n))
        s += sum(i if i % 2 == 0 else 1000 + (i & 255) for i in range(n))
        return s

    def arrays(n):
        b = [[i, 2 * i, 3 * i] for i in range(n)]
        if n > 1:
            b[1] = [7, 8, 9]
        s = 0
        for a in b:
            s = s * 7 % 1000000007 + a[0] + a[2]
        for i in range(n):
            s += i + (3 if i % 2 == 0 else 0)
        return s

    CASE["heap_elem_records"] = [
        ("basics", basics, [[0], [1], [2], [7]]),
        ("ops", ops, [[10, 4], [10, 0], [3, 8], [40, 25]]),
        ("sorts", sorts, [[0, 5, 1], [1, 5, 1], [30, 4, 2], [300, 20, 3], [1000, 7, 4]]),
        ("edits", edits, [[1, 5], [3, 1], [12, 2], [60, 3]]),
        ("queues", queues, [[0, 1], [50, 2], [600, 3]]),
        ("shapes", shapes, [[0], [1], [7], [40]]),
        ("options", options, [[0], [5], [30]]),
        ("arrays", arrays, [[0], [1], [5], [20]]),
    ]

    # ------------------------------------------------------------------ heap_elem_strings

    def word(i):
        return f"w{i % 97}x{i}"

    def words(n):
        return [word(i * 7 % (n + 1)) for i in range(n)]

    def hash_strs(b):
        h = len(b)
        for s in b:
            bs = s.encode()
            h = (h * 1000003 + len(bs)) & M64
            for c in bs:
                h = (h * 131 + c) & M64
        return h

    def s_basics(n):
        b = words(n)
        h0 = hash_strs(b)
        c = list(b)
        if b:
            b[0] = "zero"
        b.append("more")
        p = b.pop()
        g = b[1] if len(b) > 1 else None
        first = len(b[0]) if b else 0
        b = b[:2]
        return (h0 + hash_strs(b) * 3 + hash_strs(c) * 5 + len(p) * 11 +
                (len(g) if g is not None else 13) * 17 + first) & M64

    def s_ops(n, k):
        b = words(n)
        hc = hash_strs(b[1:4]) if 1 <= len(b) and 3 <= len(b) - 1 else 1
        b = b[:k] if k < len(b) else b + ["fill"] * (k - len(b))
        h1 = hash_strs(b)
        a = b + b
        eq = 1 if a == b else 0
        a = a[:len(b)]
        eq2 = 1 if a == b else 0
        lt = 1 if a < b else 0
        a = a + ["z"]
        gt = 1 if a > b else 0
        return (hc + h1 * 3 + eq * 5 + eq2 * 7 + lt * 11 + gt * 13) & M64

    def s_sorts(n, seed):
        b, x = [], seed
        for i in range(n):
            x = lcg(x)
            b.append(word((x >> 33) % 50))
        a = sorted(b)
        d = sorted(b, key=len)
        e = [s for i, s in enumerate(a) if i == 0 or a[i - 1] != s]
        at = a.index(word(3)) if word(3) in a else 999
        return (hash_strs(a) + hash_strs(d) * 3 + hash_strs(e) * 5 + 7 + at * 11 +
                hash_strs(b) * 13) & M64

    def s_edits(n):
        b = ["head"] + words(n) + ["tail"]
        r = b.pop(1)
        s = b[0]
        b[0] = b[-1]
        b.pop()
        b = [w for w in b if len(w) % 2 == 0]
        b.reverse()
        if len(b) >= 2:
            b[0], b[-1] = b[-1], b[0]
        has = 1 if "tail" in b else 0
        ix = b.index("tail") if "tail" in b else 999
        e = b + b
        return (hash_strs(b) + hash_strs(e) * 3 + has * 5 + ix * 7 + len(r) * 11 + len(s) * 13 +
                (len(b[0]) if b else 3) * 17 + (len(b[-1]) if b else 4)) & M64

    def s_nested(n):
        b = [[i * 10 + j for j in range(i % 5)] for i in range(n)]
        c = [list(x) for x in b]
        if len(b) > 1:
            b[1].append(77)
            b[0] = []
        s = 0
        for x in b:
            for v in x:
                s = (s * 31 + v) & M64
        for x in c:
            for v in x:
                s = (s * 37 + v) & M64
        q = b.pop() if b else None
        return (s + (len(q) if q is not None else 9) + len(b)) & M64

    def s_grid(n):
        g = [[word(i + j) for j in range(i % 4)] for i in range(n)]
        c = [list(r) for r in g]
        if len(g) > 2:
            g[2].append("extra")
            g[2][0] = "changed"
        h = 0
        for r in g:
            h = (h * 7 + hash_strs(r)) & M64
        for r in c:
            h = (h * 11 + hash_strs(r)) & M64
        return (h + min(len(g), 1)) & M64

    def s_users(n):
        b = [(f"user{i}", i) for i in range(n)]
        t = sum(len(nm) * 100 + i for nm, i in b)
        c = list(b)
        if b:
            b[0] = ("a longer name", 99)
        q = b.pop() if b else None
        b = b + [("fill", 1)] * (n + 2 - len(b))
        b = sorted(b, key=lambda u: u[0])
        h = 0
        for nm, i in b:
            h = (h * 131 + len(nm) * 7 + i) & M64
        c0 = len(c[0][0]) if c else 5
        return (t + h * 3 + c0 * 5 + (q[1] if q else 6) * 7) & M64

    def s_docs(n):
        b = [(word(i), [word(j) for j in range(i % 3)], i) for i in range(n)]
        c = list(b)
        if len(b) > 1:
            b[0], b[1] = b[1], b[0]
        r = b.pop(0) if b else None
        h = 0
        for t, tags, body in b:
            h = (h * 31 + len(t) + hash_strs(tags) + body) & M64
        for t, tags, body in c:
            h = (h * 37 + len(t) + len(tags)) & M64
        return (h + (r[2] * 1000 + len(r[1]) if r else 3)) & M64

    def s_optional(n):
        b = [None if i % 3 == 0 else word(i) for i in range(n)]
        c = list(b)
        if len(b) > 1:
            b[1] = "set"
        t = 0
        for x in b:
            t = t * 3 % 1000000007 + (len(x) if x is not None else 50)
        for x in c:
            t = t * 5 % 1000000007 + (len(x) if x is not None else 60)
        # `pop()` of a `Buf<String?>` is a `String??`: present (an element) or not
        if not b:
            return t + 3
        return t + (1 if b.pop() is not None else 2)

    CASE["heap_elem_strings"] = [
        ("basics", s_basics, [[0], [1], [2], [9]]),
        ("ops", s_ops, [[0, 0], [5, 2], [5, 9], [30, 30]]),
        ("sorts", s_sorts, [[0, 1], [1, 2], [40, 3], [300, 4]]),
        ("edits", s_edits, [[0], [1], [5], [40]]),
        ("nested", s_nested, [[0], [1], [3], [20]]),
        ("grid", s_grid, [[0], [3], [12]]),
        ("users", s_users, [[0], [1], [6]]),
        ("docs", s_docs, [[0], [1], [2], [9]]),
        ("optional", s_optional, [[0], [2], [10]]),
    ]

    # ------------------------------------------------------------------ heap_elem_map

    def mword(i):
        return f"k{i % 97}"

    def m_index(n, seed):
        mm, x = {}, seed
        for i in range(n):
            x = lcg(x)
            mm.setdefault(mword((x >> 33) % 23), []).append(i)
        h = len(mm)
        for k in sorted(mm, key=lambda s: s.encode()):
            h = (h * 1000003 + len(k)) & M64
            for p in mm[k]:
                h = (h * 31 + p) & M64
        c = {k: list(v) for k, v in mm.items()}
        removed = mm.pop(mword(5), None)
        mm[mword(7)] = []
        g = mm.get(mword(7))
        gc = c.get(mword(7))
        return (h + (len(removed) if removed is not None else 77) * 3 + len(g) * 5 +
                (len(gc) if gc is not None else 99) * 7 + len(mm) * 11 + len(c) * 13) & M64

    def m_users(n):
        mm = {}
        for i in range(n):
            mm[i * 7 % 13] = (f"user{i}", i)
        mm[3] = ("three", 3)
        r = mm.pop(5, None)
        h = 0
        for k in sorted(mm):
            nm, age = mm[k]
            h = (h * 131 + k * 7 + len(nm) + age) & M64
        g = mm.get(3)
        return (h + (len(r[0]) if r else 1) * 3 + 5 + len(g[0]) * 11 +
                min(mm) + max(mm)) & M64

    def m_strings(n):
        mm = {mword(i): f"v{i}" for i in range(n)}
        c = dict(mm)
        for i in range(n):
            if i % 3 == 0:
                mm.pop(mword(i), None)
        if mword(1) in mm:
            mm[mword(1)] = "updated"
        key = lambda s: s.encode()
        h = 0
        for k in sorted(mm, key=key):
            h = (h * 31 + len(k) * 7 + len(mm[k])) & M64
        for k in sorted(c, key=key):
            h = (h * 37 + len(c[k])) & M64
        return (h + len(mm) * 3 + len(c) * 5) & M64

    def m_wide(n):
        a, b, c = {}, {}, {}
        for i in range(n):
            a[i % 10] = (i - 5, 7)
            b[i % 9] = i
            c[i % 5] = -i
        h = 0
        for k in sorted(a):
            x = a[k][0]
            h = (h * 31 + k + (1000 if x < 0 else x)) & M64
        for k in sorted(b):
            h = (h * 37 + b[k] + k) & M64
        for k in sorted(c):
            h = (h * 41 + (-c[k]) + k) & M64
        r = a.pop(3, None)
        return (h + (r[1] if r else 2) + len(a) + len(b) + len(c)) & M64

    def m_churn(n):
        t = 0
        for rnd in range(3):
            t += sum(len(mword(i + rnd)) for i in range(n))
        return t

    CASE["heap_elem_map"] = [
        ("index", m_index, [[0, 1], [1, 2], [50, 3], [2000, 4]]),
        ("users", m_users, [[0], [4], [40]]),
        ("strings", m_strings, [[0], [2], [9], [200]]),
        ("wide", m_wide, [[0], [3], [30]]),
        ("churn", m_churn, [[0], [5], [300]]),
    ]

    # ------------------------------------------------------------------ heap_elem_deep

    def d_deep(n):
        t = sum(1 + (1 if i % 1000 == 0 else 0) for i in range(n))
        return t + (n + 1) + n

    CASE["heap_elem_deep"] = [("deep", d_deep, [[0], [3], [100000]])]

    # ------------------------------------------------------------------ heap_arena
    # Scoped arenas (SPEC-v3 §2.6) change where blocks live, not what the program computes:
    # the values are those of the bodies run without them.

    def a_word(i):
        return f"w{i % 97}x{i}"

    def a_scratch(n):
        return sum(i & 0xFF for i in range(n)) + n

    def a_strings(n):
        h = 7
        for rnd in range(3):
            ws = [a_word(i + rnd) for i in range(n)]
            body = sum(len(w) for w in ws)
            t = 0
            for w in ws:
                t = (t * 131 + len(w)) & M64
            title = len(f"t{rnd}")
            h = (h * 31 + ((t + body * 1000 + title) & M64)) & M64
        return h

    def a_map_stats(n, seed):
        mp, x = {}, seed
        for i in range(n):
            x = lcg(x)
            mp[x % 50] = i & 0xFF
        total = 0
        for k in sorted(mp):
            total = (total + k * 7 + mp[k]) & M64
        return (len(mp) * 1000000 + total) & M64

    def a_nested(n):
        outer, t = [], 0
        for i in range(n):
            outer.append(i & 0xFF)
            inner = sum(j & 0xFF for j in range(i + 1))
            deeper = len(a_word(i)) + sum(outer)
            t += inner + deeper
        return t + len(outer)

    def a_outer_read(n):
        src = [(i * 3) & 0xFF for i in range(n)]
        r = sum(src) + 1 + sum(src)
        g = 5 + sum(i & 0xFF for i in range(n))
        return r * 1000 + g + n

    def a_early(n, stop):
        t = 0
        for i in range(n):
            if i == stop:
                break
            if i + 100 == stop:
                return 999
            t += i + 1
        return t

    def a_returns(n):
        w = len(a_word(n))
        return w * 100 if n > 5 else w + 1

    def a_repeated(n):
        return sum(sum((i + rnd) & 0xFF for i in range(5000)) for rnd in range(n)) & M64

    def a_shapes(n):
        a, b, acc = len(a_word(n)), n + 1, n
        c = len(a_word(n + 1)) * 2 if n % 2 == 0 else 7
        d = 2  # i = 0, 1 add one each; i = 2 breaks out of both arenas and the loop
        return (a * 1000000 + b * 10000 + acc * 100 + c * 10 + d) & M64

    def a_scratch_shared(n):
        sc = sum(1 for i in range(n) if i % 4 == 3) + 1
        return sc * 1000 + (1 + sc) + n

    def a_shared_reads(n):
        out = [i & 0xFF for i in range(n + 4)]
        t = 2 * sum(out) + out[1] + len(out) + out[1] + out[2] + 1000
        return t + len(out)

    def a_generic(n):
        return (1 + n) + (1 + n) + (1 + 3)

    def a_lambda(n):
        return 1 + n

    CASE["heap_arena"] = [
        ("scratch", a_scratch, [[0], [10], [300], [100000]]),
        ("strings", a_strings, [[0], [5], [200]]),
        ("mapStats", a_map_stats, [[0, 1], [30, 1], [2000, 77]]),
        ("nested", a_nested, [[0], [6], [120]]),
        ("outerRead", a_outer_read, [[0], [9], [5000]]),
        ("early", a_early, [[10, 3], [10, 20], [300, 90], [10, 105], [0, 0]]),
        ("returns", a_returns, [[3], [9]]),
        ("repeated", a_repeated, [[0], [4], [40]]),
        ("shapes", a_shapes, [[0], [4], [5]]),
        ("scratchShared", a_scratch_shared, [[0], [9], [1000]]),
        ("sharedReads", a_shared_reads, [[0], [3], [300]]),
        ("generic", a_generic, [[0], [4]]),
        ("lambda", a_lambda, [[5]]),
    ]

    # ------------------------------------------------------------------ mem_limit_heap_elem
    # A heap model of its own (SPEC-v3 §2.4 accounting, §2.13 element rules): a block is a
    # list of elements (ints, or blocks for a buffer of buffers) with a capacity, an element
    # size and a count; the empty buffer is immortal and costs nothing.

    class Heap:
        def __init__(self, limit):
            self.limit, self.used = limit, 0

        def halloc(self, size):
            c = (size + 15) // 16 * 16 + 16
            if self.used + c > self.limit:
                raise Trap(OOM)
            self.used += c

        def hfree(self, size):
            self.used -= (size + 15) // 16 * 16 + 16

    class Blk:
        def __init__(self, cap, esz, elems, immortal=False):
            self.cap, self.esz, self.elems, self.rc, self.immortal = cap, esz, elems, 1, immortal

    def empty(esz):
        return Blk(0, esz, [], True)

    def alloc(H, cap, esz, elems):
        if cap == 0:
            return empty(esz)
        H.halloc(32 + cap * esz)
        return Blk(cap, esz, elems)

    def drop(H, b):
        if b.immortal:
            return
        if b.rc > 1:
            b.rc -= 1
            return
        for e in b.elems:
            if isinstance(e, Blk):
                drop(H, e)
        H.hfree(32 + b.cap * b.esz)
        b.rc = 0

    def reserve(H, b, need):
        if not b.immortal and b.rc == 1 and need <= b.cap:
            return b
        if not b.elems and need == 0:
            return b
        cap = b.cap if need <= b.cap else max(need, 2 * b.cap, (32 + b.esz - 1) // b.esz)
        shared = b.immortal or b.rc != 1
        n = alloc(H, cap, b.esz, list(b.elems))
        if shared:
            for e in n.elems:
                if isinstance(e, Blk) and not e.immortal:
                    e.rc += 1
            if not b.immortal:
                b.rc -= 1
        else:
            # growth of a unique block moves the elements: the old block is freed alone
            H.hfree(32 + b.cap * b.esz)
            b.rc = 0
        return n

    def push(H, b, x):
        b = reserve(H, b, len(b.elems) + 1)
        b.elems.append(x)
        return b

    def zeros(H, k):
        return alloc(H, k, 1, [0] * k)

    LIMIT = 4096

    def ml_fill(n, k):
        H = Heap(LIMIT)
        b = empty(8)
        for _ in range(n):
            z = zeros(H, k)
            b = push(H, b, z)
        r = len(b.elems)
        drop(H, b)
        assert H.used == 0
        return r

    def ml_cow(n, k):
        H = Heap(LIMIT)
        b = alloc(H, n, 8, [])
        for _ in range(n):
            b = push(H, b, zeros(H, k))
        c = b
        c.rc += 1
        b = reserve(H, b, len(b.elems))
        h0 = reserve(H, b.elems[0], len(b.elems[0].elems))
        b.elems[0] = h0
        h0.elems[0] = 1
        r = len(b.elems) + c.elems[0].elems[0] + h0.elems[0] * 10
        drop(H, c)
        drop(H, b)
        assert H.used == 0
        return r

    def ml_shrink(n, k, big):
        H = Heap(LIMIT)
        b = alloc(H, n, 8, [])
        for _ in range(n):
            b = push(H, b, zeros(H, k))
        if 1 < len(b.elems):
            b = reserve(H, b, len(b.elems))
            for e in b.elems[1:]:
                drop(H, e)
            del b.elems[1:]
        z = zeros(H, big)
        r = len(b.elems) + big
        drop(H, z)
        drop(H, b)
        assert H.used == 0
        return r

    def edge(f, args_of, lo, hi):
        """The last fitting value of the varying argument and the first failing one."""
        last = None
        for x in range(lo, hi):
            try:
                f(*args_of(x))
                last = x
            except Trap:
                return [args_of(last), args_of(x)] if last is not None else [args_of(x)]
        return [args_of(hi - 1)]

    CASE["mem_limit_heap_elem"] = [
        ("fill", ml_fill, [[0, 0], [100, 0], [3, 100]] + edge(ml_fill, lambda n: [n, 16], 1, 200) +
         edge(ml_fill, lambda k: [8, k], 0, 600)),
        ("cow", ml_cow, [[1, 1], [4, 20]] + edge(ml_cow, lambda n: [n, 8], 1, 200) +
         edge(ml_cow, lambda k: [3, k], 1, 2000)),
        ("shrink", ml_shrink, [[1, 10, 10]] + edge(ml_shrink, lambda big: [10, 200, big], 0, 5000)),
    ]

    # ------------------------------------------------------------------ field_shadow
    # SPEC-v3 §2.13 "Field shadows": records as Python lists of plain integers, the helpers
    # as Python functions that mutate them; nothing of the compiler. `w` wraps at 2^w bits.

    M32 = (1 << 32) - 1
    M128 = (1 << 128) - 1

    def w64(x):
        return x & M64

    def fs_spin(r, k):
        """R.spin: r = [a, b, n, on, w]."""
        for _ in range(k):
            r[0], r[1], r[2], r[3], r[4] = (w64(r[0] + r[1]), w64(r[1] + 1), (r[2] + 1) & M32,
                                           not r[3], (r[4] + 5) & M128)

    def fs_step(r):
        r[0], r[2] = w64(r[0] + 2), (r[2] + 1) & M32

    def fs_mk(x):
        b = 0
        for i in range(3):
            b = w64(b + x + i)
        return [x, b, 0, False, 0]

    def fs_low(w):
        return w & 0xFFFFFFFF

    def fs_mix2(p, q, k):
        for _ in range(k):
            p[0], p[1] = w64(p[0] + q[1]), p[1] ^ q[0]

    def fs_field_borrow(x, k):
        r = [x, 1, 7, False, 9]
        a0 = r[0]
        r[0] = w64(r[0] + 3 * k)
        a1 = r[0]
        r[0] = w64(r[0] + 1)
        r[1] = w64(r[1] + 1)
        a2 = r[0]
        r[1] = w64(r[1] + 3)
        return w64(a0 + a1 * 10 + a2 * 100 + r[1] * 1000 + r[2] * 10000)

    def fs_array_field(i, v):
        xs, k = [1, 2, 3, 4], 5
        s0 = xs[0] + xs[3] + k
        if i >= 4:
            raise Trap(m.OOB)
        xs[i] = v
        s1 = w64(sum(xs) + k)
        xs = [w64(v + j) for j in range(4)]
        s2 = w64(xs[0] + xs[3] + k)
        return w64(s0 + s1 * 100 + s2 * 10000)

    def fs_nested(x, k):
        pre, inner, post = x, [x, 2, 0, True, 1], 4
        a0 = inner[0]
        fs_spin(inner, k)
        a1 = inner[0]
        inner[1] = w64(inner[1] + 3 * k)
        inner[0] = w64(inner[0] + 1)
        flag = 1 if inner[3] else 0
        return w64(a0 + a1 * 10 + inner[0] * 100 + inner[1] * 1000 + pre + post +
                   inner[2] * 100000 + flag * 1000000 + fs_low(inner[4]) * 10000000)

    def fs_call_change(x, k):
        r = [x, 1, 7, False, 9]

        def tot():
            return w64(r[0] + r[1] + r[2] + fs_low(r[4]))
        before = tot()
        fs_spin(r, k)
        mid = tot()
        fs_step(r)
        fs_spin(r, 1)
        flag = 1 if r[3] else 0
        return w64(before + mid * 1000 + tot() * 1000000 + flag)

    def fs_total(r, k):
        s = 0
        for i in range(k):
            s = w64(s + r[0] * (i + 1) + r[1] + r[2])
        return s

    def fs_readers(x, k):
        r = [x, 1, 7, False, 9]
        t0 = fs_total(r, k)
        fs_step(r)
        t1 = fs_total(r, k)
        fs_spin(r, k)
        t2 = fs_total(r, 2)
        return w64(t0 + t1 * 3 + t2 * 7 + r[0] + r[2])

    def fs_box_bump(n):
        items, head, cnt = list(range(n)), 0, n
        before = cnt + head
        items = [w64(v + 5) for v in items]
        old = list(items)
        items = [w64(v + 100) for v in items]
        if cnt == 0:
            x = 0
        else:
            x = items[head]
            head, cnt = head + 1, cnt - 1
        pair = w64(old[1] + items[1]) if n > 1 else 0
        return w64(before + cnt * 10 + head * 100 + x * 1000 + len(old) * 1000000 + pair * 10000000)

    def fs_loop_call(n):
        r = [1, 1, 0, False, 0]
        s = 0
        for i in range(n):
            fs_step(r)
            if i % 3 == 2:
                fs_spin(r, 2)
            s = w64(s + r[0] * (i + 1) + r[2])
        return w64(s + r[1] + fs_low(r[4]))

    def fs_two_records(x, k):
        p = [x, 3, 0, False, 0]
        q = [5, x, 0, False, 0]
        p0 = w64(p[0] + q[0])
        fs_mix2(p, q, k)
        fs_step(q)
        fs_mix2(q, p, 1)
        return w64(p0 + p[0] * 10 + p[1] * 100 + q[0] * 1000 + q[1] * 10000 + q[2])

    def fs_whole(x, k):
        r = fs_mk(x)
        b0 = r[1]
        q = list(r)
        r = fs_mk(w64(x + 1))
        b1 = r[1]
        fs_spin(r, k)
        r = [w64(r[0] + q[0]), q[1], 3, True, 0]
        return w64(b0 + b1 * 10 + r[0] * 100 + r[1] * 1000 + q[0] * 10000 + r[2] * 100000)

    def fs_box_grow(n):
        items, head, cnt = [], 0, 0
        l0 = len(items)
        for i in range(n):
            items.append(i)
            cnt += 1
        l1 = len(items)
        old = list(items)
        for i in range(n):
            items.append(i + 100)
            cnt += 1
        items.append(7)
        cnt += 1
        s = 0
        for _ in range(3):
            if cnt == 0:
                x = 0
            else:
                if head >= len(items):
                    raise Trap(m.OOB)
                x = items[head]
                head, cnt = head + 1, cnt - 1
            s = w64(s * 31 + x)
        return w64(l0 + l1 * 10 + len(old) * 1000 + len(items) * 100000 + cnt * 10000000 +
                   head * 1000000000 + s)

    def fs_len_change(n):
        v = []
        l0 = len(v)
        v += [w64(i * 7) for i in range(n)]
        l1 = len(v)
        v.append(1)
        l2 = len(v)
        last = v[-1]
        del v[1:]
        v += [0, 7]
        return w64(l0 + l1 * 10 + l2 * 1000 + last * 100000 + len(v) * 1000000 + v[-1] * 10000000)

    def fs_after_call(n):
        def ends(b, n):
            if not b:
                raise Trap(m.OOB)
            return w64(b[0] + b[n // 2] * 3 + b[-1] * 5)
        v = [w64(i * 7) for i in range(n)]
        a = ends(v, n)
        v += [w64(i * 7) for i in range(n + 40)]
        return w64(a + ends(v, n) * 1000 + len(v) * 1000000)

    def fs_deque(n):
        from collections import deque
        d, s = deque(), 0
        for i in range(n):
            d.append(i)
            d.append(w64(i * 2654435761))
            s = w64(s + (d.popleft() if d else 0))
            if i % 8 == 0:
                d.appendleft(w64(i * 3))
                s ^= d.pop() if d else 0
        return w64(s + len(d))

    def fs_par_read(x):
        r = [x, 2, 0, False, 0]
        fs_step(r)
        out = [w64(r[0] * (i + 1) + r[1]) for i in range(4)]
        fs_spin(r, 2)
        t = 0
        for o in out:
            t = w64(t * 31 + o)
        return w64(t + r[0] + r[2])

    # --------------------------------------------------------------- loop_kept_field

    def kept_field(n, k, slow, at):
        """`drain` (at is None) and `drainMark`. The bytes come in chunks of at most 16 (or
        what `held` has left), to buf[end..], and are summed from buf[0]: once `drainMark`
        has set `end` to 1, each chunk is read one byte late."""
        if n > 1000:
            return 0
        text = [(i * k + (i >> 3)) & 0xFF for i in range(n)]
        slow = slow and k != 9
        buf = [0] * 17
        held = src = end = s = 0
        eof = False

        def take(room):
            nonlocal held
            if src >= n:
                return 0
            c = min(n - src, room)
            if slow:
                held = held or 5
                c = min(c, held)
                held -= c
            buf[end:end + c] = text[src:src + c]
            return c

        def add(c):
            nonlocal s
            for x in buf[:c]:
                s = (s * 31 + x) & M64
        while end < 3 and not eof:
            c = take(3 - end)
            eof = c == 0
            end += c
            src += c
        if not (end >= 2 and buf[0] == buf[1]):
            return (src + 1000 * end) & M64
        add(end)
        end = 0
        while not eof:
            c = take(16)
            eof = c == 0
            add(c)
            src += c
            if at is not None and src >= at and end == 0:
                end = 1
        return (s + end) & M64

    kf_args = [[n, k, w] for n in (0, 1, 2, 3, 4, 19, 20, 35, 200, 1000) for k in (0, 7, 256) for w in (False, True)]
    CASE["loop_kept_field"] = [
        ("drain", lambda n, k, w: kept_field(n, k, w, None), kf_args + [[1001, 0, False]]),
        ("drainMark", kept_field, [a + [at] for a in kf_args for at in (0, 40, 5000)]),
    ]

    CASE["field_shadow"] = [
        ("fieldBorrow", fs_field_borrow, [[0, 0], [5, 3], [M64, 7], [1 << 40, 100]]),
        ("arrayField", fs_array_field, [[0, 9], [1, 9], [3, M64], [2, 0], [4, 1], [M64, 1]]),
        ("nested", fs_nested, [[0, 0], [5, 2], [M64, 3], [77, 50]]),
        ("callChange", fs_call_change, [[0, 0], [5, 3], [M64, 1], [123456789, 40]]),
        ("readers", fs_readers, [[0, 0], [5, 3], [M64, 4], [31, 60]]),
        ("boxBump", fs_box_bump, [[0], [1], [2], [9], [300]]),
        ("loopCall", fs_loop_call, [[0], [1], [2], [3], [10], [1000]]),
        ("twoRecords", fs_two_records, [[0, 0], [4, 1], [9, 5], [M64, 3]]),
        ("whole", fs_whole, [[0, 0], [3, 2], [M64, 5], [1000, 9]]),
        ("boxGrow", fs_box_grow, [[0], [1], [2], [5], [40], [1000]]),
        ("lenChange", fs_len_change, [[0], [1], [5], [300]]),
        ("afterCall", fs_after_call, [[0], [1], [2], [7], [200]]),
        ("dequeScript", fs_deque, [[0], [1], [2], [9], [100], [5000]]),
        ("parRead", fs_par_read, [[0], [5], [M64]]),
    ]
