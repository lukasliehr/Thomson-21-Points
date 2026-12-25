"""Generate possible omissions from the verified contact intervals."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import states, tasks
from kernel import pairs, slot
from switches import graphs

N = 10**6
height = 1511000
bcap = 791500


def geometry():
    # m is the hypothetical upper bound on the ordinary mean of the two sides.
    m, b = Q(height, 2*N), Q(bcap, N)
    assert b > m
    def limit(p, d):
        u = (1+p)/2
        return (m-u + ((1+d)*(b-m))**2/(4*(1-u)))/(1-m)
    dmax = Q(".308412")
    for bound in (Q(".154"), Q(".1515"), Q(".15147")):
        assert limit(Q(".44"), dmax) < bound
        dmax = bound
    p0 = Q(".4498")
    assert Q(".56") * limit(p0, dmax)**2 < p0-Q(".44")
    assert 1 - Q(".56")/(1-dmax*dmax) > Q(".4268")
    assert b - (2*b-Q("1.44")+Q(".56")*dmax)/(1-dmax) > Q(".523")
    print("PASS scalar limits, |d| < .15147, p < .4498, q > .4268, sides > .523")


def slot_key(d, edges):
    def order(q):
        return tuple(sorted(q[t] for t in edges))
    q = min(d.perms, key=order)
    return (d.j, *order(q)), q


def cut(d, b, targets, tight):
    for k in targets:
        t, q, sides = d.hinges[d.edges.index(k)]
        assert t == k and b[t][0] >= 440000 and b[q][1] <= 440000
        b[t][1] = min(b[t][1], 450000 if tight else 471200)
        b[q][0] = max(b[q][0], 426000 if tight else 381100)
        if tight:
            for w in sides:
                b[w][0] = max(b[w][0], 522000)
    return b if all(l < h for l, h in b) and d.refine(b) else None


def hull(d, boxes):
    b = [[min(a for a, _ in s), max(b for _, b in s)] for s in zip(*boxes, strict=True)]
    assert all(lo <= a < b <= hi for (lo, hi), (a, b) in zip(d.root, b, strict=True))
    return b if d.refine(b) else None


def original_rows():
    latest = states.latest()
    for j, i, d, r, slots, perm in tasks.records(False):
        assert perm == list(range(21))
        b = latest[j, i]
        T, G, R, marks = graphs(r)
        assert T == {e for e, t in zip(pairs, slots, strict=True) if t in d.edges}
        assert tasks.C <= R <= T
        candidates = []
        for e in sorted(R):
            s = slot(*e)
            assert b[s][0] >= 440000
            t = slots[s]
            _, q, sides = d.hinges[d.edges.index(t)]
            u = slots.index(q)
            if b[s][0] >= 471200:
                continue
            assert b[u][1] <= 440000
            if b[u][1] <= 381100:
                continue
            # A spoke is inside its own hexagon. Any further candidate is
            # the selected diagonal of one of the five convex quadrilaterals.
            assert e in tasks.S or e not in tasks.C
            if e not in tasks.C:
                assert all(pairs[slots.index(v)] in tasks.C for v in sides)
            candidates.append((e, t, q))
        yield j, i, d, b, slots, candidates


def neighbours(a, b):
    # The two original edges share a triangle iff the second is a side
    # in the pair of triangles at the first.
    _, t, q = a
    _, v, _ = b
    return bool(set(pairs[v]) & set(pairs[t]) and set(pairs[v]) & set(pairs[q]))


def collect():
    # Each key is [0 for spokes only or 1 for an extra diagonal, family, slot(s)].
    out = defaultdict(list)
    needed = defaultdict(set)
    for j, i, d, b, slots, cand in original_rows():
        key1 = {}
        for n in (1, 2):
            for U in combinations(cand, n):
                if n == 2 and neighbours(*U):
                    assert all(e in tasks.S for e, _, _ in U)
                    assert any(12 <= v < 16 for v in set(U[0][0]) & set(U[1][0]))
                    continue
                tag = int(any(e not in tasks.S for e, _, _ in U))
                rem, q = slot_key(d, [t for _, t, _ in U])
                key = (tag, *rem)
                c = [None] * 210
                for pos, entry in zip(slots, b, strict=True):
                    c[q[pos]] = entry.copy()
                if n == 1:
                    key1[U[0]] = key
                    if tag == 0:
                        c = cut(d, c, key[2:], False)
                        if c is None:
                            continue
                else:
                    needed[key].add(tuple(key1[a] for a in U))
                out[key].append(c)
    return out, needed


def domain(key, boxes):
    tag, j, *targets = key
    d = tasks.data[j][0]
    b = hull(d, boxes)
    if b and (tag == 1 or len(targets) == 2):
        b = cut(d, b, targets, False)
    return b


def clipped(key, b):
    tag, j, *targets = key
    d = tasks.data[j][0]
    return cut(d, [v.copy() for v in b], targets, True) if b else None


def weighted(key, b, side):
    tag, j, t = key
    d = tasks.data[j][0]
    _, q, sides = d.hinges[d.edges.index(t)]
    assert side in (0, 1)
    u, v = sides[2*side:2*side+2]
    c = [z.copy() for z in b]
    for w in (u, v):
        c[w][0] = max(c[w][0], height-bcap)
    c = c if all(lo < hi for lo, hi in c) and d.refine(c) else None
    return c, (u, v, height)
