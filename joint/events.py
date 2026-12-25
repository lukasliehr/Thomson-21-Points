"""Cover the exterior by four product events using the full group of the 52-edge graph."""

from geometry import *
import argparse
from stability.verify import groups, floors

L = {e: v * 1000 for G, v in zip(groups[:4], floors[:4], strict=True) for e in G}


def group():
    N = adjacency(C)

    def step(p):
        if len(p) == 21:
            yield tuple(p[i] for i in range(21))
            return
        v = max(set(range(21)) - set(p), key=lambda i: (len(N[i] & set(p)), len(N[i])))
        for u in set(range(21)) - set(p.values()):
            if len(N[u]) == len(N[v]) and all((p[j] in N[u]) == (j in N[v]) for j in p):
                yield from step(p | {v: u})

    return sorted(step({}))


def move(e, g):
    return tuple(sorted(g[x] for x in e))


def permuted(box, g):
    return [box[slot(*move(e, g))] for e in pairs]


def restrict(b, e):
    c = [list(x) for x in b]
    t = slot(*e)
    c[t][1] = min(c[t][1], L[e])
    for f in L:
        u = slot(*f)
        c[u][0] = max(c[u][0], c[t][0] + L[f] - L[e])
        c[t][1] = min(c[t][1], c[u][1] + L[e] - L[f])
    return c if all(l < h for l, h in c) else None


def analyze(chart):
    assert set(L) == star and len(L) == 24
    assert C <= set(map(tuple, chart["edges"]))
    connectivity(C)
    F = {t for t in combinations(range(21), 3) if set(combinations(t, 2)) <= C}
    assert len(F) == 28
    assert all(sum(v in t for t in F) == 6 for v in range(12, 16))
    perms = group()
    assert len(perms) == 8
    for p in perms:
        assert sorted(p) == list(range(21))
        assert {move(e, p) for e in C} == C
        assert {move(e, p): v for e, v in L.items()} == L
        assert all(tuple(p[i] for i in g) in perms for g in perms)
    events = sorted({min(move(e, p) for p in perms) for e in L}, key=L.get)
    assert len(events) == 4
    assert {move(e, p) for e in events for p in perms} == star
    rows = chart["domains"]
    # In a transported row, new point i is old point p[i].
    boxes = [permuted(r["intervals"], p) for p in perms for r in rows]
    envelope = [[min(a for a, b in w), max(b for a, b in w)] for w in zip(*boxes, strict=True)]
    assert all(permuted(envelope, p) == envelope for p in perms)
    assert all(envelope[slot(*e)][0] >= 440000 for e in C)
    support = [e for e, z in zip(pairs, envelope, strict=True) if z[1] > 440000]
    G0 = {e for e, z in zip(pairs, envelope, strict=True) if z[0] >= 440000}
    print("PASS 52-edge group", len(perms), "common contacts", len(G0), "possible", len(support))
    other = set(support) - C
    print("Additional pairs", sorted(other))
    result = []
    for e in events:
        box = restrict(envelope, e)
        assert box
        orbit = sorted({move(e, p) for p in perms})
        print(
            "PASS exterior representative",
            e,
            "threshold",
            L[e],
            "orbit size",
            len(orbit),
            "range",
            box[slot(*e)],
        )
        result.append(dict(edge=e, floor=L[e], orbit=orbit, intervals=box))
    return dict(
        graph=sorted(C),
        spokes=[(*e, L[e]) for e in sorted(L)],
        permutations=perms,
        envelope=envelope,
        branches=result,
    )


def show(chart, idx, case, p):
    r = json.loads((home / "events.json").read_text())
    e = tuple(r["branches"][idx]["edge"])
    if case is None:
        return r["branches"][idx]
    g = r["permutations"][p]
    (row,) = [q for q in chart["domains"] if (q["case"], q["index"]) == tuple(case)]
    b = restrict(permuted(row["intervals"], g), e)
    if not b:
        return None
    d = data[row["case"]][0]
    h = [row["to_record"][i] for i in g]
    return dict(
        case=case,
        permutation=p,
        to_record=h,
        edge=e,
        floor=L[e],
        triangulation=[a for a in pairs if slot(*move(a, h)) in d.edges],
        contacts=[a for a in pairs if b[slot(*a)][0] >= 440000],
        intervals=b,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("branch", type=int, choices=range(4))
    parser.add_argument("--case", nargs=2, type=int)
    parser.add_argument("--permutation", type=int, choices=range(8), default=0)
    args = parser.parse_args()
    print(
        json.dumps(
            show(
                json.loads((home / "chart.json").read_text()),
                args.branch,
                args.case,
                args.permutation,
            )
        )
    )
