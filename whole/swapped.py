"""Paired omissions in alternative copies of the 52-edge graph."""

if __package__:
    from . import compare as cv
else:
    import compare as cv
from core.states import slot, ta
import switches

exception = (3, 105, 7, 1)


def switches_for(key, rows):
    """List each permitted alternative removing the distinguished edge."""
    j, t, k, v = key[:4]
    i = v - 1
    d = ta.data[j][0]
    D = ta.rec[j, i]["to_record"]
    _, _, R, _ = switches.graphs(ta.rec[j, i])
    for h, e, a, c in rows:
        assert i == h
        g = d.perms[a]

        def index(edge):
            x, y = edge
            return g[slot(D[x], D[y])]

        assert index(e) == t
        for ident, (family, u, p) in enumerate(ta.alts):
            if (family, u) != (j, i):
                continue
            assert sorted(p) == list(range(21))
            C2 = switches.image(p, ta.C)
            if e in C2:
                continue
            assert C2 <= R and len(C2 - ta.C) == 3
            yield e, ident, tuple(sorted(index(q) for q in C2 - ta.C))


def cases():
    grouped = {}
    for key, b, rows in cv.placed():
        if key != exception:
            continue
        assert len(rows) == 1 and rows[0][1] == (10, 12)
        j, t, k, v = key[:4]
        d = ta.data[j][0]
        for e, ident, cuts in switches_for(key, rows):
            for u in cuts:
                m, q, sides = d.hinges[d.edges.index(u)]
                assert m == u and u != t and len(set(sides)) == 4
                c = [h.copy() for h in b]
                assert c[u][0] >= 440000 and c[q][1] <= 440000
                c[u][1] = min(449800, c[u][1])
                c[q][0] = max(426800, c[q][0])
                for s in sides:
                    c[s][0] = max(551500, c[s][0])
                if all(a < r for a, r in c) and d.refine(c):
                    group = (j, t, u, v, *key[4:])
                    grouped.setdefault(group, []).append((key, e, ident, c))
    for k, items in sorted(grouped.items()):
        d = ta.data[k[0]][0]
        b = ta.hull(d, items)
        assert b and all(b[e][0] >= 440000 or b[e][1] <= 440000 for e in d.edges)
        yield k, b, len(items)
