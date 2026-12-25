if __package__:
    from .group import *
else:
    from group import *
ranges = [(9, 0, 741000), (10, 0, 730000), (11, 0, 728000)]


def limited(bounds):
    out = {}
    for key, b in bounds.items():
        d = data[key[0]][0]
        u = [p.copy() for p in b]
        for k, l, h in ranges:
            for e in orbits[k]:
                t = slot(*e)
                u[t] = [max(u[t][0], l), min(u[t][1], h)]
        P = rec[key]["to_record"]
        slots = [slot(P[x], P[y]) for x, y in pairs]
        c = [None] * 210
        for s, z in zip(slots, u, strict=True):
            c[s] = z
        assert d.refine(c)
        out[key] = u
    return out


choices = sorted(set(itertools.chain(*orbits[9:12])))


def sides(e):
    v = [x for x in range(21) if all(tuple(sorted([x, y])) in C for y in e)]
    assert len(v) == 2
    return sorted(tuple(sorted((i, j))) for i in e for j in v)
