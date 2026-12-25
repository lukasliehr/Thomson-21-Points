"""Directed pruning for a 39-coordinate box. No branch is discarded on fit failure."""

from domain import *
from math import isqrt
from itertools import product
from functools import lru_cache
import argparse

# Integer intervals enclose both endpoints, with fixed denominator Q.
Q = 10**14
one = (Q, Q)
zero = (0, 0)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def minus(a, b):
    return a[0] - b[1], a[1] - b[0]


def times(a, b):
    v = [x * y for x in a for y in b]
    return min(v) // Q, -(-max(v) // Q)


def sqrt(a):
    assert a[0] >= 0
    return isqrt(a[0] * Q), isqrt(a[1] * Q) + 1


def inv(a):
    l, h = a
    assert l > 0
    return Q * Q // h, -(-Q * Q // l)


def dot(a, b):
    v = [times(x, y) for x, y in zip(a, b, strict=True)]
    return sum(x[0] for x in v), sum(x[1] for x in v)


def cross(x, y):
    return [minus(times(x[i - 2], y[i - 1]), times(x[i - 1], y[i - 2])) for i in range(3)]


def clip(x):
    lo, hi = max(-Q, x[0]), min(Q, x[1])
    return (lo, hi) if lo <= hi else None


def reconstruct(c, D):
    # The parent product, even on a wide input, is one of the known coordinates.
    k = Q // M

    def val(i, j):
        l, h = D[slot(i, j)]
        return k * l, k * h

    u, v, w = c["root"]
    a = val(u, v)
    X = {u: [one, zero, zero], v: [a, sqrt(minus(one, times(a, a))), zero]}
    for _, i, j, h in [[0, u, v, w]] + c["steps"]:
        x, y = X[i], X[j]
        a, p, q = val(i, j), val(i, h), val(j, h)
        assert all(299 * k * 1000 <= l <= r <= 792 * k * 1000 for l, r in [a, p, q])
        # Exact lower corner bound by separate concavity.
        low = min(
            Q**3 + 2 * t * b * d - Q * (t * t + b * b + d * d) for t, b, d in product(a, p, q)
        ) // (Q * Q)
        assert low > 0
        high = Q + 2 * times(times(a, p), q)[1] - sum(times(t, t)[0] for t in (a, p, q))
        z = sqrt((low, min(Q, high)))
        den = inv(minus(one, times(a, a)))
        r, s = minus(p, times(a, q)), minus(q, times(a, p))
        X[h] = [clip(times(den, dot([r, s, z], row))) for row in zip(x, y, cross(x, y))]
        if any(t is None for t in X[h]):
            return False
    for t, (i, j) in enumerate(pairs):
        l, h = dot(X[i], X[j])
        D[t][0] = max(D[t][0], l // k)
        D[t][1] = min(D[t][1], h // k + 1)
        if D[t][0] >= D[t][1]:
            return False
    return True


@lru_cache(None)
def centers():
    out = []
    for f in ["local/reference.txt", "bridge/saddle.txt", "push/stationary/second.txt"]:
        X = []
        for line in (tree / f).read_text().splitlines():
            r = list(map(int, line.split()))
            m = isqrt(sum(x * x for x in r) * Q**2)
            X.append(
                [
                    (
                        min(x * Q**2 // s for s in [m, m + 1]),
                        max(x * Q**2 // s for s in [m, m + 1]) + 1,
                    )
                    for x in r
                ]
            )
        out.append([dot(X[i], X[j]) for i, j in pairs])
    return out


def terminal(c, D):
    slots = [slot(*e) for e in c["coordinates"]]
    for name, g, w, b in zip(
        ["candidate", "exchange", "second"], centers(), [3900, 4500, 3400], [459500, 554200, 396200]
    ):
        error = [
            max(abs(x * (Q // M) - y) for x in row for y in u) for row, u in zip(D, g, strict=True)
        ]
        if max(error[i] for i in slots) <= w * (Q // M):
            return name + "-39"
        if sum(z * z for z in error) <= (b * (Q // M)) ** 2:
            return name + "-Gram"
    return None


def matching(d, b):
    # Forced links alone must admit distinct partner faces. Optional links can
    # only consume more of these budgets, so it suffices to check this subset.
    forced = [e for e, t in enumerate(d.edges) if b[t][1] <= 440000]
    promoted = sorted({q for q in d.opp if b[q][0] >= 440000})
    u, v = len(forced), len(promoted)
    if u + v > 7 or u + 2 * v > 10 or v > 5:
        return False
    ff = F["cases"][d.j]["incident_faces"]
    used = {j for e in forced for j in ff[e]}
    if len(used) != 2 * u:
        return False

    def place(i, taken):
        if i == v:
            return True
        q = promoted[i]
        for e in d.inc[q]:
            t, _, rim = d.hinges[e]
            if b[t][1] <= b[q][0] or b[t][0] >= 659400 or min(b[m][1] for m in rim) <= 440000:
                continue
            if taken.isdisjoint(ff[e]) and place(i + 1, taken | set(ff[e])):
                return True
        return False

    return place(0, used)


@lru_cache(None)
def setup(j):
    d = Domain(j)
    p = chart()["permutations"][str(j)]
    order = [slot(p[u], p[v]) for u, v in pairs]
    assert sorted(order) == list(range(210))
    return d, order


@lru_cache(None)
def chart():
    return json.loads((here / "remaining.json").read_text())


def screen(bounds, mask=(1 << 3) | (1 << 7) | (1 << 8)):
    c = chart()
    assert len(bounds) == 39 and all(
        len(e) == 2 and all(type(v) == int for v in e) and e[0] <= e[1] for e in bounds
    )
    assert 0 < mask and mask & ~sum(1 << int(j) for j in c["intervals"]) == 0
    left = mask
    reports = {}
    for key, source in c["intervals"].items():
        j = int(key)
        if not (mask >> j & 1):
            continue
        D = [row.copy() for row in source]
        for e, (l, h) in zip(c["coordinates"], bounds):
            a = D[slot(*e)]
            a[0] = max(a[0], l)
            a[1] = min(a[1], h + 1)
        if any(l >= h for l, h in D):
            why = "interval"
        elif not reconstruct(c, D):
            why = "reconstruction"
        else:
            d, order = setup(j)
            b = [None] * 210
            for t, row in zip(order, D):
                b[t] = row
            if not d.refine(b) or not matching(d, b):
                why = "geometry"
            else:
                why = terminal(c, D)
        if why:
            left ^= 1 << j
        reports[j] = why or "open"
    return left, reports


def check():
    c = chart()
    starts = [c["envelope"][slot(*e)] for e in c["coordinates"]]
    full, report = screen(starts)
    assert full == 392
    print("Full envelope", report)
    for idx, tag in enumerate(["candidate", "exchange", "second"]):
        g = centers()[idx]
        radius = [3897, 4497, 3397][idx]
        inner = [
            [g[slot(*e)][0] * M // Q - radius, -(-g[slot(*e)][1] * M // Q) + radius]
            for e in c["coordinates"]
        ]
        m, r = screen(inner)
        print(tag, r)
        assert m == 0 and (idx != 0 or r[8] == "candidate-39")
    empty = [row.copy() for row in starts]
    empty[0] = [900000, 950000]
    assert screen(empty)[0] == 0
    print("PASS. Output mask zero on the three local controls and the impossible box.")


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument(
        "box", nargs="?", help="JSON file with 39 closed integer intervals in millionths"
    )
    ns = args.parse_args()
    if ns.box:
        print(screen(json.loads(Path(ns.box).read_text())))
    else:
        check()
