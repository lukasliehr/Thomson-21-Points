"""Product consequences of a quadrilateral angle at least pi - .01."""

from fractions import Fraction as F
from itertools import product

if __package__:
    from .diagonals import *
else:
    from diagonals import *


def scalar_checks():
    a, b, h = F(".521"), F(".7915"), F(".741")
    eps = F(".01")
    assert F(".610") ** 2 < 1 - b * b < F(".612") ** 2
    assert 1 - a * a < F(".86") ** 2
    assert a - eps / 2 > F(".65") * F(".792") and F(".65") > b * b
    assert a - eps / 2 > F(".60") * h and 1 - F(".65") ** 2 < F(".81") ** 2
    # A single sector has cosine above -.161. The cosine of a bad
    # corner is at most -.947, even on the reflex side.
    assert (b * h - a) ** 2 < F(".161") ** 2 * (1 - b * b) * (1 - h * h)
    assert 1 - 2 * F(".161") ** 2 > F(".947")
    assert 1 - eps * eps / 2 > F(".947")
    assert b * b - F(".947") * (1 - b * b) < F(".275")
    # Loss from unequal denominators in the crowding bound.
    assert b * h - a < F(".066") and b < F("2.13") * (1 - b * b)
    assert 3 * F(".675") + F(".255") - 2 * b == F(".697")
    assert F(".697") - F(".066") * F("2.13") > F(".55")
    for t, u, v in product([F(".299272"), b], repeat=3):
        assert 1 + 2 * t * u * v - t * t - u * u - v * v > F(".03")
    assert (1 - b * b) * (eps - eps**3 / 6) > F(".0037")


def events(bounds):
    scalar_checks()
    K = 8100  # .01 * .81 in millionths
    N = 10**6
    out = {}
    for (j, i), b in bounds.items():
        d = data[j][0]
        p = rec[j, i]["to_record"]
        slots = [slot(p[x], p[y]) for x, y in pairs]
        for x, y in choices:
            e = slot(x, y)
            endpoints = sorted({w for h in sides((x, y)) for w in h} - {x, y})
            assert len(endpoints) == 2
            assert b[e][0] >= 0
            for u, v in [(x, y), (y, x)]:
                for a, c in [endpoints, endpoints[::-1]]:
                    r, s, t, z = slot(v, a), slot(v, c), slot(u, a), slot(u, c)
                    U = b[e][1]
                    l = b[r][0]
                    l2 = b[s][0]
                    assert 0 < U <= 741000
                    assert min(l, l2, b[t][0], b[z][0]) >= 521000
                    if 792 * U + 400 * K <= 1000 * l:
                        continue
                    assert slots[e] in d.edges
                    B = [g.copy() for g in b]
                    ac = slot(a, c)
                    B[ac][1] = min(B[ac][1], 275000)
                    B[e][0] = max(B[e][0], (1000 * (l + l2) - 612 * K) // 1584)
                    B[r][1] = min(B[r][1], (792 * U + 400 * K + 999) // 1000)
                    # Crowding at u improves the upper bound on r+s.
                    total = (1583 * U + 860 * K - 550 * max(0, U - 697000) + 999) // 1000
                    B[s][1] = min(B[s][1], total - l)
                    B[r][1] = min(B[r][1], total - l2)
                    B[t][0] = max(B[t][0], (1000 * l - 400 * K) * 1000 // U)
                    loss = 610 * K + max(0, 792 * U - 1000 * l)
                    B[z][0] = max(B[z][0], (610000 * l2 - 860 * loss) * N // (610000 * U))
                    if any(l >= h for l, h in B):
                        continue
                    a0, z0, k = min((g[slots[e]], g[slots[r]], k) for k, g in enumerate(d.perms))
                    g = d.perms[k]
                    q = [None] * 210
                    for m, w in enumerate(slots):
                        q[g[w]] = B[m].copy()
                    out.setdefault((j, a0, z0), []).append((i, e, r, k, q))
    return out
