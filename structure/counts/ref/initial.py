"""A short unconditional separation bound from the Legendre addition formula."""

from math import comb
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without -O")


def plus(a, b):
    v = [Q(0)] * max(len(a), len(b))
    for p in (a, b):
        for i, x in enumerate(p):
            v[i] += x
    return v


def times(a, b):
    v = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i + j] += x * y
    return v


def verify(p, u, v):
    # Bernstein coefficients of p on [u,v].
    g = [Q(0)]
    for x in reversed(p):
        g = plus(times(g, [u, v - u]), [x])
    n = len(p) - 1
    assert g[-1] == 0
    b = [sum(g[j] * comb(i, j) / comb(n, j) for j in range(i + 1)) for i in range(n + 1)]

    def test(b, depth):
        if min(b) >= 0:
            return 1
        assert depth > 0
        L = []
        R = []
        while b:
            L.append(b[0])
            R.append(b[-1])
            b = [(s + t) / 2 for s, t in zip(b, b[1:])]
        return test(L, depth - 1) + test(R[::-1], depth - 1)

    return test(b, 20)


