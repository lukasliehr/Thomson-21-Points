"""Rational verifier for two root groups and three classes. No solver or old reports.
See ../PROOF.md. Requires python-flint and the integer subdivision checker."""

from pathlib import Path
from itertools import combinations_with_replacement, product
from math import comb, prod
import subprocess, sys, json
from flint import fmpq as Q, fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Run without -O")
ring = fmpq_mpoly_ctx.get(["X", "Y", "Z"])
X, Y, Z = ring.gens()
one = X * 0 + 1
dlim = 24
TARGET = Q(92911655303, 10**9)


def key(t):
    return "".join(map(str, t))


def slots(t):
    a, b, c = t
    return ((a, b), (a, c), (b, c))


def box(e):
    return {(0, 1): (Q(3, 10), Q(19, 25)), (0, 2): (Q(-1), Q(3, 10))}.get(e, (Q(-1), Q(19, 25)))


def cheb(t, n):
    r = [one, t]
    while len(r) <= n:
        r.append(2 * t * r[-1] - r[-2])
    return r


def leg(t, n):
    p = [one, t]
    for k in range(2, n + 1):
        p.append(((2 * k - 1) * t * p[-1] - (k - 1) * p[-2]) * Q(1, k))
    return p


def f(t, pair=False):
    if pair:
        q = Q(5194938532, 10**10)
        assert 4 * (1 - q) ** 2 >= Q(2, 5) * (1 + q) ** 2
        P = leg((10 * t + 1) * Q(1, 9), dlim)
    else:
        q = Q(4854314511, 10**10)
        assert 4 * (1 - q) ** 2 >= Q(12, 25) * (1 + q) ** 2
        P = leg((25 * t + 3) * Q(1, 22), dlim)
    return (sum(q**j * p for j, p in enumerate(P)) - q ** (dlim + 1) / (1 - q)) * ((1 + q) / 2)


def gram(B, n, unit):
    assert len(B) == n and all(len(r) == n for r in B)
    return [[Q(sum(x * y for x, y in zip(r, s)), unit**2) for r in B] for s in B]


def tensor(p, degree=dlim):
    """Power coefficients on [0,1]^3 to Bernstein. Integer common scaling."""
    from math import lcm

    D = lcm(*(comb(degree, k) for k in range(degree + 1)))
    A = [[D * comb(i, j) // comb(degree, j) for i in range(degree + 1)] for j in range(degree + 1)]
    raw = p.to_dict()
    den = lcm(*(int(z.denominator) for z in raw.values()))
    v = {tuple(map(int, k)): int(y.numerator) * (den // int(y.denominator)) for k, y in raw.items()}
    for axis in range(3):
        cols = {}
        for (i, j, k), value in v.items():
            assert i <= degree
            a = cols.setdefault((j, k), [])
            a.append((i, value))
        v = {}
        for (j, k), a in cols.items():
            arr = [0] * (degree + 1)
            for i, y in a:
                for h in range(i, degree + 1):
                    arr[h] += A[i][h] * y
            for h, y in enumerate(arr):
                if y:
                    v[j, k, h] = y
    return [v.get(ijk, 0) for ijk in product(range(degree + 1), repeat=3)], den * D**3


def test_box(t, P, D, executable):
    A, den = tensor(P)
    G, denG = tensor(D)
    e = 46
    while max(map(abs, A)) * (1 << e) > (1 << 60) * den:
        e -= 1
    assert e > 26
    a = [(x << e) // den for x in A]
    g = [-((-x << 46) // denG) for x in G]
    assert max(map(abs, g)) < 1 << 61
    print(key(t), "scale", e, "magnitude", max(map(abs, a)) / (1 << e), flush=True)
    args = [str(executable), str(dlim)]
    out = subprocess.run(args, input=" ".join(map(str, a + g)), text=True, check=True, capture_output=True)
    loss, nodes = map(int, out.stdout.split())
    assert loss >= 0 and nodes > 0
    return Q(loss, 1 << e), nodes


