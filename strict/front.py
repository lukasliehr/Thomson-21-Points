"""Generate and validate the two exterior events in each of four bands."""

import sys, json, argparse
from collections import Counter

if __package__:
    from . import focus, inverse, check
else:
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from strict import focus, inverse, check
from flux import front as old
from core import exterior as ex
from core.states import slot, pairs, ta
from prune.profile_after import profile, check_union
from switches import graphs

here = focus.here
parts = ["outer", "middle", "extended", "near"]
knots = [(440000, 536125), (603000, 638000), (609000, 641000), (611000, 643000), (613000, 644000)]
orbits = [ta.orbits[t] for t in (7, 5)]
D1 = ta.orbits[8]
R = ex.R
plan = inverse.chart()
spokes = json.loads((here / "spokes.json").read_text())
possible = set(map(tuple, spokes["possible"]))
signed = old.read("venture/signed.json")["total_and_peak"]
lp = old.fixed_names()
sub = {(j, i, k): v for j, i, k, v in focus.labels()}
H = set(map(tuple, ta.chart["edges"]))
base = H | {(0, 2)}


def move(E, g):
    inv = [g.index(i) for i in range(21)]
    return sorted(ex.move(e, inv) for e in E)


def products(n, part):
    k = parts.index(part)
    a, c = knots[k][n], knots[k][1 - n]
    b, d = knots[k + 1][n], knots[k + 1][1 - n]
    beta = d - c
    alpha = b - a
    from math import gcd

    t = gcd(alpha, beta)
    alpha //= t
    beta //= t
    assert min(alpha, beta) > 0
    L = [[x, y, 1, 1, 0] for x, y in orbits[n] if (x, y) != R[n]]
    L.extend([x, y, alpha, beta, alpha * c - beta * a] for x, y in orbits[1 - n])
    assert len(L) == 15 and alpha * d - beta * b == alpha * c - beta * a
    return (a if k else 440000), b, L


def restrict(box, n, part):
    lo, hi, L = products(n, part)
    b = [r.copy() for r in box]
    p = slot(*R[n])
    b[p] = [max(lo, b[p][0]), min(hi, b[p][1])]
    for x, y, a, d, c in L:
        u = slot(x, y)
        b[u][0] = max(b[u][0], (d * b[p][0] + c) // a)
        b[p][1] = min(b[p][1], -((c - a * b[u][1]) // d))
    return (b, L) if all(l < h for l, h in b) else (None, L)


def query(n, part, key=None):
    if key is not None:
        j, i, k, s = key
        raw = sub[j, i, k]
        g = ta.groups[s]
        b = ex.pull(raw, g)
        options = move([D1[h] for h in range(4) if (j, i, k, h) in possible], g)
    else:
        b = focus.old["envelope"]
        options = D1
    v, ineq = restrict(b, n, part)
    if not v:
        return
    stronger = part in ("near", "extended")
    info = dict(
        band=part,
        edge=R[n],
        intervals=v,
        inequalities=ineq,
        total_and_peak=signed[part if stronger else "all"],
    )
    if stronger:
        opts = [[*e, 559000] for e in options if v[slot(*e)][0] < 559000]
        if not opts:
            return
        info["any_below"] = opts
    if part == "near":
        info["additional_any_below"] = old.band["near_any_below"]
        info["if_all_D1_at_least_550000"] = signed["near_and_all_D1_at_least_550000"]
    info["fixed_hull_edges_at_least"] = 51 if part == "outer" else 52
    info["input31_bounds"] = inverse.bounds(plan, v)
    if key is None:
        return info
    r = ta.rec[j, i]
    T, G, Z, marks = graphs(r)
    m = old.transport((j, i, s), lp, b)
    info.update(
        row=key,
        contacts=move(G, g),
        original_triangulation=move(T, g),
        to_record=[r["to_record"][x] for x in g],
        force33_to_event=m,
        force33_intervals=[v[slot(m[x], m[y])] for x, y in old.plan["coordinates"]],
    )
    if len(marks) == 4:
        assert not stronger
        inv = [g.index(i) for i in range(21)]
        info["genuine_hull_edges"] = move(base, g)
        info["fixed_hull_edges_at_least"] = 52
        if len(G) == 59:
            info["polar_sum"] = [move([(0, 2), (0, 15)], g), 950000, 1120000]
            if (j, i, k) == (3, 77, 2):
                info["may_order_le"] = [ex.move(e, inv) for e in [(0, 2), (0, 15)]]
        else:
            info["strictly_larger"] = [
                [ex.move(e, inv), ex.move(marks[e], inv)] for e in sorted(T & set(marks))
            ]
    return info


def shape():
    outs = []
    for j, i in sorted(focus.live):
        r = ta.rec[j, i]
        T, G, Z, marks = graphs(r)
        if len(marks) != 4:
            continue
        assert (0, 2) in T and (1, 5) not in T | G and Z in (base, H)
        assert G - Z == {(7, 16), (11, 17), (16, 20), (17, 19)}
        if Z == H:
            assert r["map_id"] == 145 and r["word"] in ["111", "100"]
            low = {a for a, n in Counter(x for e in Z for x in e).items() if n == 4}
            assert low == {16, 17}

            def adj(a):
                return {x + y - a for x, y in G if a in (x, y)}

            assert [(u, v) for u in [0, 1, 2, 5] for v in low if adj(u) & adj(v)] == [(2, 16)]
            assert adj(2) & adj(16) == {13}
            a, b = sorted(T & set(marks))
            assert (
                len(set(a) & set(b)) == 1
                and not (set(a) & set(marks[b]))
                and not (set(b) & set(marks[a]))
            )
        else:
            assert r["map_id"] == 92
        outs.append([j, i, len(G), r["word"]])
    print("PASS both diagonal tests, double crossings", outs)
    assert len(outs) == 4
    return outs


def status():
    universe = {
        (int(j), i)
        for j, b in old.read("continuum/open_patterns.json").items()
        for i in range(len(b["changes"]))
    }
    assert len(universe) == 390
    assert check.initial - focus.removed == focus.live and len(focus.live) == 56
    assert len(sub) == 152
    keys = {k for k, b in focus.gated()}
    assert keys == possible | set(map(tuple, spokes["excluded"]))
    assert not possible.intersection(map(tuple, spokes["excluded"]))
    result = profile(universe - focus.live)
    check_union(universe - focus.live)
    assert set(result["double_marks"]) == {92, 145}
    result.update(
        double_crossings=shape(),
        knots=knots,
        parts=parts,
        scale=10**6,
        permutations=ta.groups,
        subdomains=[[j, i, k] for j, i, k in sub],
        extended_assignments=spokes["assignments"],
    )
    stats = []
    for n in [0, 1]:
        for part in parts:
            combos = set()
            assignments = set()
            ids = set()
            strings = set()
            lim = query(n, part)
            c = 0
            for j, i, k in sub:
                for s in range(8):
                    row = query(n, part, (j, i, k, s))
                    if row is None:
                        continue
                    box = row["intervals"]
                    assert all(
                        l <= a < b <= h
                        for (l, h), (a, b) in zip(lim["intervals"], box, strict=True)
                    )
                    assert all(
                        (f in row["contacts"]) == (a >= 440000)
                        for f, (a, b) in zip(pairs, box, strict=True)
                    )
                    assert len(row["input31_bounds"]) == 31 and len(row["force33_intervals"]) == 33
                    if part != "outer":
                        for k0, orb in enumerate(orbits):
                            assert (
                                min(box[slot(*e)][0] for e in orb) >= knots[parts.index(part)][k0]
                            )
                    combos.add((tuple(row["contacts"]), tuple(row["original_triangulation"])))
                    assignments.add((j, i))
                    ids.add((j, i, k))
                    strings.add(
                        "".join(
                            str(int(tuple(e) in row["contacts"])) for e in focus.old["variable"]
                        )
                    )
                    c += 1
            if part in ("near", "extended"):
                assert assignments <= set(map(tuple, spokes["assignments"]))
            print(
                "PASS",
                n,
                part,
                "assignments",
                len(assignments),
                "boxes",
                len(ids),
                "transports",
                c,
                "graphs",
                len(combos),
                "strings",
                len(strings),
            )
            stats.append(
                dict(
                    branch=n,
                    part=part,
                    assignments=sorted(assignments),
                    subdomains=len(ids),
                    projections=c,
                    graphs=len(combos),
                    patterns=len(strings),
                )
            )
    result.update(counts_by_band=stats)
    return result


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("branch", nargs="?", type=int, choices=[0, 1])
    a.add_argument("--case", nargs=2, type=int)
    a.add_argument("--band", choices=parts, default="near")
    a.add_argument("--subdomain", type=int, default=0)
    a.add_argument("--permutation", type=int, choices=range(8), default=0)
    a.add_argument("--save", action="store_true")
    args = a.parse_args()
    if args.branch is None:
        inverse.save(here / "live.json", status())
    else:
        key = (*args.case, args.subdomain, args.permutation) if args.case is not None else None
        print(json.dumps(query(args.branch, args.band, key), separators=(",", ":")))
