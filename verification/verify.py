#!/usr/bin/env python3
"""Independent, integer-only tests of the two binary families and the table learner."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


def words(t):
    return list(product(range(2), repeat=t))


def simulate(P, w, q):
    for z in w:
        q = P[z][q]
    return q


def clock(n, mask):
    m = len(mask)
    active = n - n % (2 * m)

    def step(q, z):
        if q >= active:
            return q
        copy, j = divmod(q, 2 * m)
        i, b = divmod(j, 2)
        return 2 * (copy * m + (i + 1) % m) + (b ^ (mask[i] * z))

    return tuple(tuple(step(q, z) for q in range(n)) for z in range(2))


def clocks(n, t):
    m = min(n // 2, t)
    active = n - n % (2 * m)
    assert 2 * active > n
    inputs = list(product(range(n), words(t)))
    M = len(inputs)
    masks = words(m)
    outputs, signs = [], []
    for a in masks:
        P = clock(n, a)
        assert all(sorted(row) == list(range(n)) for row in P)
        labels = [simulate(P, w, q) for q, w in inputs]
        sg = []
        for (q, w), y in zip(inputs, labels):
            if q >= active:
                assert y == q
                sg.append(0)
                continue
            i = q // 2 % m
            b = (q + sum(a[(i + j) % m] * z for j, z in enumerate(w))) % 2
            assert y == 2 * (q // (2 * m) * m + (i + t) % m) + b
            sg.append(1 - 2 * (y % 2))
        signs.append(sg)
        outputs.append(labels)
    for i in range(2**m):
        assert sum(u * u for u in signs[i]) == active * 2**t
        for j in range(i):
            assert sum(u * v for u, v in zip(signs[i], signs[j])) == 0
            assert 2 * sum(y != z for y, z in zip(outputs[i], outputs[j])) == active * 2**t
    # Test the reference against queries depending on the entire input and label.
    for k in range(13):
        def stat(x, y):
            return ((x + 3) * (y + k + 1) ** 2 + k * y) % 23 - 11

        gap = []
        ref = 0
        for x, (q, _) in enumerate(inputs):
            y = outputs[0][x]
            u, v = (y & ~1, y | 1) if q < active else (q, q)
            ref += stat(x, v) + stat(x, u)
            gap.append(stat(x, v) - stat(x, u))
        energy = 0
        for sg, lab in zip(signs, outputs):
            bias = ref - 2 * sum(stat(x, y) for x, y in enumerate(lab))
            assert bias == sum(s * g for s, g in zip(sg, gap))
            energy += bias**2
        assert energy <= (22 * M) ** 2
    return len(masks), M, len(masks) * (len(masks) - 1) // 2


def adaptive_check():
    # All vertices of the query cube for n=2, t=1. The second query and
    # prediction depend on the answer. Distinct continuations may help.
    inputs = list(product(range(2), words(1)))
    M = len(inputs)
    labels = [[simulate(clock(2, a), w, q) for q, w in inputs] for a in words(1)]
    rows = []
    for h in product((-1, 1), repeat=2 * M):
        ref = sum(h)
        true = [2 * sum(h[2 * x + y] for x, y in enumerate(f)) for f in labels]
        assert sum((v - ref)**2 for v in true) <= (2 * M)**2
        rows.append((ref, true))
    tests = 0
    for a, b in product(range(len(rows)), repeat=2):
        for tau in (2, 6, 8):  # units of 1/(2M)
            won = 0
            for i in range(2):
                def answer(j):
                    ref, true = rows[j]
                    return ref if abs(ref - true[i]) <= tau else true[i]

                u = answer(a)
                v = answer((b + u) % len(rows))
                guess = int(u + v > 0)
                won += int(guess == i)
            assert tau**2 * (won - 1) <= 2 * (2 * M)**2
            tests += 1
    return len(rows), tests


def table_check():
    cases = 0
    for n in range(1, 6):
        for f in product(range(n), repeat=n):
            for x, y in product(range(n), repeat=2):
                v = Fraction(sum(i == x and j == y for i, j in enumerate(f)), n)
                for e in (-1, 1):
                    assert (v + Fraction(e, 3 * n) > Fraction(1, 2 * n)) == (f[x] == y)
            cases += 1
    return cases


def generators(n):
    # Every possible long odd cycle on {2,...,n-1}, identifying rotations.
    length = n - 2 if n % 2 else n - 3
    for S in combinations(range(2, n), length):
        for rest in permutations(S[1:]):
            cyc = (S[0],) + rest
            g = list(range(n))
            g[:2] = [1, 0]
            for u, v in zip(cyc, cyc[1:] + cyc[:1]):
                g[u] = v
            assert sorted(g) == list(range(n))
            assert [simulate([g], [0] * length, i) for i in range(n)] == [1, 0, *range(2, n)]
            yield tuple(g)


def connected(g, h):
    n = len(g)
    seen, stack = {0}, [0]
    while stack:
        i, j = divmod(stack.pop(), n)
        for k in range(n):
            u = (g[(i + k) % n] - k) % n
            v = (h[(j + k) % n] - k) % n
            x = n * u + v
            if x not in seen:
                seen.add(x)
                stack.append(x)
    return len(seen) == n**2


def pair_walk(g, h, d, t):
    # Counts in the original coordinates, starting from all diagonal pairs.
    n = len(g)
    x = [int(i == j) for i in range(n) for j in range(n)]
    moves = [(n * ((i + 1) % n) + (j + 1) % n,
              n * ((g[i] + 1) % n) + (h[j] + 1) % n)
             for i in range(n) for j in range(n)]
    for _ in range(t):
        y = [0] * n**2
        for count, (u, v) in zip(x, moves):
            y[u] += count
            y[v] += count
        x = y
    assert sum(x) == n * 2**t
    assert all(sum(x[i*n:i*n+n]) == sum(x[i::n]) == 2**t for i in range(n))
    delta = abs(sum(x[::n+1]) - 2**t)
    assert d * delta <= n * 2**t
    return delta


def main():
    cases = [(n, t) for n in range(2, 13) for t in range(1, 9)]
    stats = [clocks(n, t) for n, t in cases]
    print(f"Clocks: {len(cases)} sizes, {sum(d for d,_,_ in stats)} targets, "
          f"{sum(d*M for d,M,_ in stats)} complete runs, {sum(p for _,_,p in stats)} mask pairs.")
    print(f"Checked 13 full-label statistics per size and {table_check()} complete tables.")
    vertices, tests = adaptive_check()
    print(f"Adaptive replay: {vertices} query vertices and {tests} two-query trees.")
    for n in range(5, 9):
        fam = list(generators(n))
        d = len(fam)
        assert len(set(fam)) == d == factorial(n-2) // (n-2 if n % 2 else n-3)
        worst = 0
        t = 128
        for g, h in combinations(fam, 2):
            assert connected(g, h)
            worst = max(worst, pair_walk(g, h, d, t))
        print(f"Pairs N={n}, d={d}: {d*(d-1)//2} connected graphs. "
              f"At T={t}, max |agreement - 1/N| = {Fraction(worst,n*2**t)} <= 1/{d}.")
    print("PASS")


if __name__ == "__main__":
    main()
