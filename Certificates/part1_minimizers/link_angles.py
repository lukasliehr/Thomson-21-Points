"""Lower bounds for the angles of the faces at a vertex of the completion, with integers. Used by isolated.py and span.py.
AnalyticArguments/part1_minimizers.md, Section 10.5. Products are in units of 10^-6, angles in units of 1/20000."""
from math import factorial, isqrt

import numpy as np

if not __debug__:
    raise RuntimeError('Assertions required')
ANGLE, UNIT = 20000, 10**6
A, B, H2 = 440000, 791500, 649636  # .44, .7915, .806^2
LOW = 2 * H2 - UNIT  # .299272
NEVER = 10**6
assert UNIT * 22**32 < 7**32 * factorial(32)


def cosines():
    """Lower bounds for the cosines of i/20000 up to 3.1415, by the Taylor polynomial of degree 30. The error is below two
    units: the next term at pi < 22/7 is below one unit, and the rounding is below one unit."""
    den = factorial(30) * ANGLE**30
    c = [(-1)**k * (den // (factorial(2 * k) * ANGLE**(2 * k))) for k in range(16)]
    out = []
    for i in range(ANGLE * 31415 // 10000 + 1):
        v = 0
        for x in reversed(c):
            v = v * i * i + x
        out.append(v * UNIT // den)
    assert all(x >= y for x, y in zip(out, out[1:]))
    return np.array(out, dtype=np.int64)


COS = cosines()


def angle_below(c):
    """A lower bound for the angles whose cosines are at most c."""
    return np.maximum(0, np.searchsorted(-COS, -c, side='right') - 1)


def weight(u):
    return UNIT * max(0, int(u) - A)**12 // (B - A)**12


def chain(X, Y):
    """The min-plus product of two matrices."""
    return np.minimum.reduce([np.min(X[:, part, None] + Y[None, part, :], axis=1) for part in np.array_split(np.arange(len(Y)), 5)])


class Faces:
    """Bins [lo, hi] for the products of the edges at the vertex.
    cost[i, j]: a lower bound for alpha(p, q, s) + lam w(s)/share for the products p and q in the bins i and j
    add[i]:     a lower bound for lam w(p)
    With two_weak = False a face has at most one weak edge."""

    def __init__(self, lam, share, step, two_weak):
        grid = sorted({LOW, A, B, *range(300000, A, step), *range(A, B, step)})
        self.lo, self.hi = lo, hi = [np.array(x, dtype=np.int64) for x in (grid[:-1], grid[1:])]
        size = len(lo)

        def largest(i, j):
            """The largest product s of the third edge."""
            i, j = min(i, j), max(i, j)
            if i == j or lo[i] >= A:
                return B
            x, y, d = int(hi[i]) - H2, int(lo[j]) - H2, UNIT - H2
            return min(B, H2 + (x * y + isqrt((d * d - x * x) * (d * d - y * y)) + 1 + d - 1) // d)
        most = np.array([[largest(i, j) for i in range(size)] for j in range(size)], dtype=np.int64)
        # The cosine (s - pq)/sqrt((1-p^2)(1-q^2)) is largest at a corner of the bins.
        self.corners = []
        for a in (lo, hi):
            for b in (lo, hi):
                den = np.array([[isqrt((UNIT**2 - int(i)**2) * (UNIT**2 - int(j)**2)) for i in a] for j in b], dtype=np.int64)
                self.corners.append((a * b[:, None], den))
        self.cost = np.full((size, size), NEVER, dtype=np.int64)
        below = LOW
        for above in list(range(660000, B, max(500, step // 2))) + [B]:  # bins for s
            cosine = np.full((size, size), -UNIT, dtype=np.int64)
            for pq, den in self.corners:
                num = np.minimum(most, above) * UNIT - pq
                cosine = np.maximum(cosine, -((-num * UNIT) // (den + (num < 0))))
            self.cost = np.minimum(self.cost, angle_below(cosine) + lam * ANGLE * weight(below) // (1000 * share * UNIT))
            below = above
        if not two_weak:
            weak = lo < A
            self.cost[weak[:, None] & weak] = NEVER
        self.add = lam * ANGLE * np.array([weight(k) for k in lo], dtype=np.int64) // (1000 * UNIT)
