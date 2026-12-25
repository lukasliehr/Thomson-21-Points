"""Single omissions at the middle of the three-ring paths and opposite pairs."""

from itertools import combinations

if __package__:
    from . import compare as cv, ring
else:
    import compare as cv
    import ring
from core import states as st
from core.states import slot, ta


def singles():
    """Test both of two contacts, or the middle edge of a three-edge path."""
    orig = st.original()
    for j, i in sorted(cv.focus.live - cv.doubles):
        d = ta.data[j][0]
        p = ta.rec[j, i]["to_record"]
        edges = sorted(ring.choices(j, i))
        if len(edges) == 4:
            continue
        grouped = {}
        for e in edges:
            h = slot(p[e[0]], p[e[1]])
            t, n = min((g[h], k) for k, g in enumerate(d.perms))
            g = d.perms[n]
            m, q, sides = d.hinges[d.edges.index(t)]
            assert m == t and len(set(sides)) == 4
            c = [None] * 210
            for z, iv in enumerate(orig[j, i]):
                c[g[z]] = iv.copy()
            assert c[t][0] >= 440000 and c[q][1] <= 440000
            c[t][1] = min(c[t][1], 449800)
            c[q][0] = max(c[q][0], 426800)
            for s in sides:
                c[s][0] = max(c[s][0], 551500)
            assert all(l < h for l, h in c) and d.refine(c)
            grouped.setdefault((j, t, 9, i + 1), []).append((e, c))
        for key, items in sorted(grouped.items()):
            parts = {}
            for e, c in items:
                sig = tuple(z for z, (l, h) in enumerate(c) if l >= 440000)
                parts.setdefault(sig, []).append((e, c))
            for pos, part in enumerate(parts.values()):
                b = ta.hull(d, part)
                assert b and all(l >= 440000 or h <= 440000 for l, h in b)
                k = key if len(parts) == 1 else (*key, pos)
                if len(edges) == 3 and not any(all(set(e) & set(x) for x in edges) for e, _ in part):
                    continue
                yield k, b, len(part)


def cases():
    orig = st.original()
    for j, i in sorted(cv.focus.live - cv.doubles):
        d = ta.data[j][0]
        p = ta.rec[j, i]["to_record"]
        edges = ring.choices(j, i)
        if len(edges) != 4:
            continue
        for a, cuts in enumerate(combinations(edges, 2)):
            if set(cuts[0]) & set(cuts[1]):
                continue
            t, u = sorted(slot(p[x], p[y]) for x, y in cuts)
            b = [h.copy() for h in orig[j, i]]
            for h in (t, u):
                m, q, sides = d.hinges[d.edges.index(h)]
                assert h == m and len(set(sides)) == 4
                assert b[h][0] >= 440000 and b[q][1] <= 440000
                b[h][1] = min(b[h][1], 449800)
                b[q][0] = max(b[q][0], 426800)
                for s in sides:
                    b[s][0] = max(b[s][0], 551500)
            if all(l < h for l, h in b) and d.refine(b):
                yield (j, t, u, i + 1, a), b, 1
