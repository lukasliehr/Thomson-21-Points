"""Exact verifier for graph-dependent zonal witnesses. The search is separate.
The only C++ operation evaluates fixed-point linear forms and takes minima.
"""

import math, ctypes as ct
from fractions import Fraction as Q
from array import array


if not __debug__:
    raise RuntimeError("Assertions required")


def polynomials(d):
    # Legendre series in the chord r. t=1-r^2/2.
    T = [[Q(1)], [Q(1), Q(0), -Q(1, 2)]]
    for l in range(1, d):
        p = [Q(0)] * (len(T[-1]) + 2)
        for i, v in enumerate(T[-1]):
            p[i] += (2 * l + 1) * v
            p[i + 2] -= Q(2 * l + 1, 2) * v
        for i, v in enumerate(T[-2]):
            p[i] -= l * v
        T.append([v / (l + 1) for v in p])
    return [[Q(1)]] + [[Q(0)] + [-2 * v for v in p] for p in T[1:]]


def bernstein(p, a, b, n):
    # Change variable r=a+(b-a)*s and elevate all terms to degree n.
    x = [
        sum(p[j] * math.comb(j, i) * a ** (j - i) for j in range(i, len(p))) * (b - a) ** i / math.comb(n, i)
        for i in range(len(p))
    ]
    return [sum(x[k] * math.comb(i, k) for k in range(min(i + 1, len(x)))) for i in range(n + 1)]


def parts(coeffs, depth):
    if not depth:
        yield coeffs
        return
    left = [coeffs[0]]
    right = [coeffs[-1]]
    v = coeffs
    while len(v) > 1:
        v = [(a + b) / 2 for a, b in zip(v, v[1:])]
        left.append(v[0])
        right.append(v[-1])
    yield from parts(left, depth - 1)
    yield from parts(right[::-1], depth - 1)


def chord(t):
    return math.isqrt(int((2 - 2 * t) * 10**18))


def table(d, depth, bounds):
    n = 2 * d + 1
    polys = polynomials(d)
    values = array("q")
    for lo, hi in bounds:
        a, b = Q(chord(hi), 10**9), Q(chord(lo) + 1, 10**9)
        assert 0 < a <= b and a * a <= 2 - 2 * hi and b * b >= 2 - 2 * lo
        rows = [parts(bernstein(poly, a, b, n), depth) for poly in polys + [[Q(0), Q(1)]]]
        for segment in zip(*rows, strict=True):
            for row in zip(*segment, strict=True):
                den = row[-1]
                assert den > 0
                for v in row[:-1]:
                    scaled = (v * (1 << 26)) // den
                    assert abs(scaled) <= 1 << 28
                    values.append(scaled)
    count = (1 << depth) * (n + 1)
    assert values.itemsize == 8 and len(values) == len(bounds) * count * (d + 1)
    return (ct.c_int64 * len(values)).from_buffer(values), count


