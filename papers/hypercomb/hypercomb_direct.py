"""Independent exact check by deleting vertices in the conflict graph."""
from functools import cache
from itertools import product


def plus(left, right):
    size = max(len(left), len(right))
    return tuple((left[i] if i < len(left) else 0) + (right[i] if i < len(right) else 0)
                 for i in range(size))


def times_linear(row, weight):
    return plus(row, (0,) + tuple(weight * value for value in row))


def transfer(spine, tooth):
    absent, present = (1, tooth), (0, 1)
    for private in spine:
        absent, present = times_linear(plus(times_linear(absent, private), present), tooth), (0,) + absent
    return plus(absent, present)


def count_from_edges(spine, tooth):
    first_free = len(spine) + 1
    edges = []
    for i, size in enumerate(spine):
        edges.append([i, i + 1, *range(first_free, first_free + size)])
        first_free += size
    for i in range(len(spine) + 1):
        edges.append([i, *range(first_free, first_free + tooth)])
        first_free += tooth
    neighbours = [0] * first_free
    for edge in edges:
        mask = sum(1 << v for v in edge)
        for v in edge:
            neighbours[v] |= mask

    @cache
    def independent(available):
        if not available:
            return (1,)
        v = (available & -available).bit_length() - 1
        return plus(independent(available ^ (1 << v)), (0,) + independent(available & ~neighbours[v]))

    return independent((1 << first_free) - 1)


if __name__ == "__main__":
    checked = 0
    for n in range(5):
        for spine in product((1, 2, 3), repeat=n):
            for b in (2, 3):
                row = count_from_edges(spine, b)
                assert row == transfer(spine, b)
                assert all(row[i]**2 >= row[i-1]*row[i+1] for i in range(1,len(row)-1))
                checked += 1
    print("Agreement between graph deletion and the transfer rule:", checked, "instances")
    print("Uniformity 3, spine length 3:", count_from_edges((1,1,1), 2))
