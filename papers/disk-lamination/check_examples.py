import sys
from collections import Counter
from functools import cache
from itertools import combinations, product


def plus(p, r):
    return tuple(
        (p[i] if i < len(p) else 0) + (r[i] if i < len(r) else 0)
        for i in range(max(len(p), len(r)))
    )


def times(p, r):
    out = [0] * (len(p) + len(r) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            out[i + j] += a * b
    return tuple(out)


def mutate(M, xs, k):
    n = len(xs)
    pos = (1,)
    neg = (1,)
    for i, p in enumerate([*xs, (0, 1)]):
        for _ in range(max(M[i][k], 0)):
            pos = times(pos, p)
        for _ in range(max(-M[i][k], 0)):
            neg = times(neg, p)
    assert xs[k] == (1,), "the flips here act once on each original diagonal"
    new_xs = xs[:]
    new_xs[k] = plus(pos, neg)
    new_M = [
        [
            -M[i][j] if k in (i, j)
            else M[i][j] + max(M[i][k], 0) * max(M[k][j], 0)
            - max(-M[i][k], 0) * max(-M[k][j], 0)
            for j in range(n)
        ]
        for i in range(n + 1)
    ]
    return new_M, new_xs


def replay(M):
    xs = [(1,)] * len(M[0])
    steps = []
    for k in range(len(xs)):
        shear = M[-1][k]
        M, xs = mutate(M, xs, k)
        steps.append((shear, xs[k]))
    return steps


def edge(a, b):
    return tuple(sorted((a, b)))


def matrix(n, diag, bits):
    """Clockwise boundary labels, using the sign of KLL's Example 4."""
    edges = {edge(i, (i + 1) % n) for i in range(n)} | set(diag)
    triangles = [
        (a, b, c) for a, b, c in combinations(range(n), 3)
        if {(a, b), (b, c), (a, c)} <= edges
    ]
    assert len(triangles) == n - 2
    B = [[0] * len(diag) for _ in range(len(diag) + 1)]
    for a, b, c in triangles:
        sides = [(a, b), (b, c), (a, c)]
        for x, y in zip(sides, sides[1:] + sides[:1]):
            if x in diag and y in diag:
                i, j = diag.index(x), diag.index(y)
                B[i][j] += 1
                B[j][i] -= 1
    for j, eta in enumerate(diag):
        adjacent = [set(t) for t in triangles if set(eta) <= set(t)]
        assert len(adjacent) == 2
        a, b, c, d = sorted(adjacent[0] | adjacent[1])
        odd, even = ((a, b), (c, d)), ((b, c), (a, d))
        plus_sides, minus_sides = (even, odd) if eta == (a, c) else (odd, even)
        e_plus = sum(bits[x] != bits[y] for x, y in plus_sides)
        e_minus = sum(bits[x] != bits[y] for x, y in minus_sides)
        assert (e_minus - e_plus) % 2 == 0
        B[-1][j] = (e_minus - e_plus) // 2
    return B


def advance(bits, diag, target):
    """Run normalized Ptolemy on the designated crossing path."""
    vals = {v: (1,) for v in diag[0]}
    trace = []
    for (u, v), next_edge in zip(diag, [*diag[1:], (target,)]):
        (w,) = set(next_edge) - {u, v}
        e_u = (bits[w] + (bits[u] != bits[v]) - bits[u] - (bits[v] != bits[w]))
        e_v = (bits[w] + (bits[u] != bits[v]) - bits[v] - (bits[u] != bits[w]))
        assert e_u in (0, 2) and e_v in (0, 2)
        vals[w] = plus((0,) * (e_u // 2) + vals[u], (0,) * (e_v // 2) + vals[v])
        trace.append((w, vals[w]))
    return trace


@cache
def triangulations(first, last):
    if last <= first + 1:
        return ((),)
    result = []
    for middle in range(first + 1, last):
        new = tuple(
            (a, b) for a, b in [(first, middle), (middle, last)]
            if b > a + 1
        )
        for left in triangulations(first, middle):
            for right in triangulations(middle, last):
                result.append(left + right + new)
    return tuple(result)


def crossing_path(n, source, target, diagonals):
    crossed = {(u, v) for u, v in diagonals
               if source not in (u, v) and target not in (u, v)
               and (u < source < v) != (u < target < v)}
    # Each separating chord determines the interval away from the source.
    # Along the path those intervals strictly shrink.
    return sorted(crossed, key=lambda uv:
                  -(n - uv[1] + uv[0] if uv[0] < source < uv[1] else uv[1] - uv[0]))


def small_attack(limit):
    counts = Counter()
    transitions = Counter()
    for n in range(4, limit + 1):
        boundary = {edge(i, (i + 1) % n) for i in range(n)}
        targets = set(combinations(range(n), 2)) - boundary
        for diag in triangulations(0, n - 1):
            for a, b in sorted(targets):
                # Lamination endpoints are in boundary sides (a,a+1),(b,b+1).
                bits = tuple(int(a < i <= b) for i in range(n))
                original_matrix = matrix(n, diag, bits)
                for s, t in targets - set(diag):
                    path = crossing_path(n, s, t, diag)
                    oriented = tuple(bit ^ bits[s] for bit in bits)
                    assert path
                    mut = original_matrix
                    xs = [(1,)] * len(diag)
                    out = []
                    mixed = []
                    for old_edge in path:
                        i = diag.index(old_edge)
                        mut, xs = mutate(mut, xs, i)
                        out.append(xs[i])
                        mixed.append(int(bits[old_edge[0]] != bits[old_edge[1]]))
                    assert out == [p for _, p in advance(oriented, path, t)]
                    mixed_indices = [i for i, value in enumerate(mixed) if value]
                    if mixed_indices:
                        assert mixed_indices[-1] - mixed_indices[0] + 1 == len(mixed_indices)
                    p = out[-1]
                    assert all(a > 0 for a in p)
                    assert all(b*b > a*c for a, b, c in zip(p, p[1:], p[2:]))
                    counts[n] += 1
                    transitions.update(zip(mixed, mixed[1:]))
    print("small-polygon cases", dict(counts), "phase transitions", dict(transitions))


def check_example(n, diag, bits, target, expected, printed_matrix=None):
    B = matrix(n, diag, bits)
    if printed_matrix is not None:
        assert printed_matrix == B, (printed_matrix, B)
    mut = replay(B)
    ptol = advance(bits, diag, target)
    assert [p for _, p in mut] == [p for _, p in ptol]
    assert mut[-1][1] == expected
    print("vertices", n, "shear", B[-1], "steps", list(zip(mut, ptol)))


M4 = [
    [0, -1, 0, 0, 0],
    [1, 0, 1, 0, 0],
    [0, -1, 0, 1, 0],
    [0, 0, -1, 0, 1],
    [0, 0, 0, -1, 0],
    [-1, 1, 0, -1, 0],
]
print("Example 4 printed matrix, independent raw replay:", replay(M4))
check_example(8, [(1, 7), (2, 7), (2, 6), (2, 5), (2, 4)],
              (0, 1, 1, 1, 1, 0, 0, 0), 3, (2, 5, 2), M4)

check_example(12, [(1, 11), (2, 11), (3, 11), (3, 10), (4, 10),
                   (4, 9), (4, 8), (5, 8), (6, 8)],
              (0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0), 7, (5, 22, 26, 8))

for u, v, w in product(range(2), repeat=3):
    eu = (w + (u != v) - u - (v != w)) // 2
    ev = (w + (u != v) - v - (u != w)) // 2
    print("source 0, frontier/new", (u, v, w), "exponents", (eu, ev))

if len(sys.argv) > 1:
    small_attack(int(sys.argv[1]))
