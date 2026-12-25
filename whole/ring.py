"""Simultaneous omissions leaving fewer than two genuine ring contacts."""

from itertools import combinations

if __package__:
    from . import compare as cv
else:
    import compare as cv
from core import states as st
from core.states import slot, ta
import switches

ends = [(6, 7), (6, 20)]
assert set(ends) == set(map(tuple, ta.chart["edges"])) - ta.C


def choices(j, i):
    _, _, R, _ = switches.graphs(ta.rec[j, i])
    assert set(ends) <= R
    return ends + sorted((R & switches.ring) - set(ends))


def cases():
    orig = st.original()
    for j, i in sorted(cv.focus.live - cv.doubles):
        d = ta.data[j][0]
        r = ta.rec[j, i]
        p = r["to_record"]
        edges = [slot(p[x], p[y]) for x, y in choices(j, i)]
        if len(edges) < 3:
            continue
        for a, cuts in enumerate(combinations(edges, len(edges) - 1)):
            g = min(d.perms, key=lambda x: tuple(sorted(x[t] for t in cuts[:2])))
            t, u = sorted(g[h] for h in cuts[:2])
            b = [None] * 210
            for z, iv in enumerate(orig[j, i]):
                b[g[z]] = iv.copy()
            for h in map(g.__getitem__, cuts):
                m, q, sides = d.hinges[d.edges.index(h)]
                assert h == m and len(set(sides)) == 4
                assert b[h][0] >= 440000 and b[q][1] <= 440000
                b[h][1] = min(b[h][1], 449800)
                b[q][0] = max(b[q][0], 426800)
                for s in sides:
                    b[s][0] = max(b[s][0], 551500)
            if all(l < h for l, h in b) and d.refine(b):
                key = (j, t, u, i + 1, a)
                yield key, b, 1
