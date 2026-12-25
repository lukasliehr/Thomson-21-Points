from pathlib import Path
import itertools, json, sys

dir0 = Path(__file__).resolve().parent
tree = dir0.parent
sys.path.insert(0, str(tree / "continuum"))
from kernel import slot, pairs
from contacts import inputs
import branches

data = inputs()
ev = json.load(open(tree / "joint/events.json"))
chart = json.load(open(tree / "joint/chart.json"))
rec = {(a["case"], a["index"]): a for a in chart["domains"]}
alts = json.loads((dir0 / "alternatives.json").read_text())
groups = ev["permutations"]
S = {(i, j): v for i, j, v in ev["spokes"]}
orbit_reps = [
    (3, 11),
    (6, 17),
    (6, 8),
    (0, 1),
    (0, 4),
    (3, 12),
    (6, 15),
    (8, 14),
    (0, 15),
    (6, 7),
    (0, 2),
    (8, 17),
]


def orbit(t):
    return sorted({tuple(sorted(p[k] for k in t)) for p in groups})


orbits = [orbit(a) for a in orbit_reps]
C = set(map(tuple, ev["graph"]))
assert len(C) == 52 and C == set(itertools.chain(*orbits[:9]))
assert set(itertools.chain(*orbits[5:9])) == set(S)


def records(include=True):
    for (j, i), r in sorted(rec.items()):
        d, root, _ = data[j]
        p = r["to_record"]
        slots = [slot(p[x], p[y]) for x, y in pairs]
        perms = [list(range(21))] + [p for a, z, p in alts if (a, z) == (j, i)]
        for perm in perms if include else perms[:1]:
            assert sorted(perm) == list(range(21))
            yield j, i, d, r, slots, perm


def targets(caps, include=True):
    out = {}
    for j, i, d, r, slots, perm in records(include):
        b = r["intervals"]
        # One chosen permutation for each distinguished slot.
        for z, cap in enumerate(caps):
            if not cap:
                continue
            for e in orbits[z]:
                s = slot(perm[e[0]], perm[e[1]])
                if b[s][0] >= cap:
                    continue
                c = b.copy()
                c[s] = [b[s][0], min(cap, b[s][1])]
                for k, g in enumerate(d.perms):
                    if g[slots[s]] == min(u[slots[s]] for u in d.perms):
                        break
                t = g[slots[s]]
                assert t in d.edges
                # intervals are transported into the canonical record
                Q = [None] * 210
                for a, w in enumerate(slots):
                    Q[g[w]] = c[a].copy()
                out.setdefault((j, t), []).append((i, z, s, k, Q))
    return out


def hull(d, qs):
    b = [
        [min(l for l, h in z), max(h for l, h in z)] for z in zip(*(q[-1] for q in qs), strict=True)
    ]
    assert all(l <= a < c <= h for (l, h), (a, c) in zip(d.root, b, strict=True))
    return b if d.refine(b) else None
