if __package__:
    from .tasks import *
else:
    from tasks import *


def read():
    return {(j, i): b for j, i, b in json.loads((dir0 / "outer.json").read_text())}


def sets(start, limits, include=False):
    base = {}
    for j, i, d, r, slots, perm in records(include):
        b = start[j, i]
        for z, lo, hi in limits:
            assert -1000000 <= lo <= hi <= 791500
            for e in orbits[z]:
                s = slot(perm[e[0]], perm[e[1]])
                for sign, cap in enumerate((lo, hi)):
                    if b[s][0] >= lo if sign == 0 else b[s][1] <= hi:
                        continue
                    c = b.copy()
                    c[s] = (
                        [b[s][0], min(cap, b[s][1])] if sign == 0 else [max(b[s][0], cap), b[s][1]]
                    )
                    t = slots[s]
                    u = min(g[t] for g in d.perms)
                    n, g = next((k, g) for k, g in enumerate(d.perms) if g[t] == u)
                    q = [None] * 210
                    for a, w in enumerate(slots):
                        q[g[w]] = c[a].copy()
                    base.setdefault((j, u, sign), []).append((i, z, s, n, q))
    return base
