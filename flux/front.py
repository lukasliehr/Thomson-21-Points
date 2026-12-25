"""Check the exact remaining indices and export the events with their reconstruction labels."""

import sys, json, argparse, itertools
from collections import Counter

if __package__:
    from . import exclude, sums, inverse
else:
    import exclude, sums, inverse
from core import exterior as ex
from core import tasks as ta
from kernel import slot, pairs
from prune.profile_after import profile, check_union

here = sums.here
tree = sums.tree


def read(name):
    return json.loads((tree / name).read_text())


thin = read("radii/thin.json")
band = read("radii/band.json")
atlas = read("frame/atlas.json")
groups = ta.groups
R = ex.R
C = ta.C
P = read("core/exterior.json")
plan = inverse.chart()


def paths(edges):
    V = Counter(x for e in edges for x in e)
    sub = {x for x in V if V[x] == 5}
    assert sorted(V.values()) == [5] * 8 + [6] * 13
    parts = []
    while sub:
        stack = [sub.pop()]
        for x in stack:
            for a, b in edges:
                if x in (a, b):
                    for y in (a, b):
                        if y in sub:
                            stack.append(y)
                            sub.remove(y)
        side = [(x, y) for x, y in edges if x in stack and y in stack]
        d = Counter(x for e in side for x in e)
        assert sorted(d.values()) == [1, 1] + [2] * (len(stack) - 2)
        parts.append(len(stack))
    return sorted(parts)


def fixed_names():
    data = {}
    for j in [3, 7, 8]:
        for sig, q in sums.cover(j).items():
            for i, k, a in q:
                assert (j, i) not in data
                data[j, i] = k
    assert set(data) == set(ta.rec)
    return data


def transport(key, lp, b):
    # g maps new force labels to the main chart, p maps event labels to it.
    j, i, a = key
    g = groups[lp[j, i]]
    p = groups[a]
    m = [p.index(v) for v in g]
    assert sorted(m) == list(range(21))
    orig = ta.rec[j, i]["intervals"]
    assert all(
        l <= x < y <= h for (l, h), (x, y) in zip(ex.pull(orig, g), ex.pull(b, m), strict=True)
    )
    for u, v in sums.primary:
        assert b[slot(m[u], m[v])][0] >= 440000
        for w, z in sums.primary:
            if u != w:
                assert b[slot(m[u], m[z])][1] <= (440000 if (u, z) == (0, 2) else 20000)
    assert all(b[slot(m[u], m[v])][0] >= 440000 for u, v in plan["coordinates"])
    return m


def event(b, e, part):
    q = [z.copy() for z in b]
    t = slot(*e)
    sep = ex.M[e] - 2 * ex.w[e]
    if part == "middle":
        q[t][0] = max(q[t][0], sep)
    if part == "outer":
        q[t][1] = min(q[t][1], sep)
    v = ex.branch(q, e, "far" if part in ("middle", "outer") else part)
    if v is None:
        return
    v["band"] = part
    v.pop("near_any_below")
    v["if_near"] = dict(
        required_any_below=thin["near_any_below"],
        additional_any_below=band["near_any_below"],
        signed_total=thin["near_signed_total"],
        if_all_D1_at_least_550000=thin["near_middle_signed_total"],
    )
    v["hull_if_trigger_at_least"] = sep
    if part in ("near", "middle"):
        assert all(
            v["intervals"][slot(*f)][0] >= s
            for w, s in [(5, 638000), (7, 603000)]
            for f in ta.orbits[w]
        )
        assert v["intervals"][t][0] >= sep
    if part == "outer":
        assert v["intervals"][t][1] <= sep
    return v


def status(done):
    assert done <= set(ta.rec) and {k for k, r in ta.rec.items() if r["map_id"] == 96} <= done
    live = set(ta.rec) - done
    assert (8, 0) in live
    allpatterns = read("continuum/open_patterns.json")
    universe = {(int(j), i) for j, b in allpatterns.items() for i in range(len(b["changes"]))}
    assert len(universe) == 390
    v = profile(universe - live)
    check_union(universe - live)
    maps = read("continuum/maps.json")
    assert set(v["double_marks"]) == {92, 145}
    assert paths(maps[92]["G"]) == [4, 4] and paths(maps[96]["G"]) == [3, 5]
    F = [(k, r) for k, r in sorted(ta.rec.items()) if k in live]
    H = set(map(tuple, ta.chart["edges"]))
    assert len(H) == 54
    values = []
    for k, r in F:
        if sum(r["contacts"][a : a + 2] == "11" for a in range(0, 6, 2)) == 2:
            assert r["contacts"] in ("001111", "011111")
            assert r["map_id"] == (145 if r["contacts"][1] == "0" else 92)
            values.append([*k, r["map_id"]])
    print("PASS double crossings", values)
    # In the 58-contact graph the unmarked quadrilateral and one of the
    # common-edge endpoints can be recognized without reference to T.
    assert ta.chart["choices"] == [[[1, 5], [0, 2]], [[7, 16], [11, 17]], [[16, 20], [17, 19]]]
    dc = Counter(v for e in H for v in e)
    low = {v for v in dc if dc[v] == 4}
    assert low == {16, 17}
    G58 = H | {(7, 16), (11, 17), (16, 20), (17, 19)}

    def adj(u):
        return {v for e in G58 if u in e for v in e if v != u}

    assert [(u, v) for u in [0, 1, 2, 5] for v in low if adj(u) & adj(v)] == [(2, 16)]
    assert adj(2) & adj(16) == {13}
    weak15 = [(k, r["word"]) for k, r in F if r["contacts"] == "001111" and r["word"][0] == "0"]
    assert weak15 == [((8, 70), "000")]
    print(
        "PASS 8/70 must select both marked diagonals at 16, including under arbitrary tie choices"
    )
    v.update(excluded_here=sorted(done), two_crossings=values)
    lp = fixed_names()
    rows = [row for row in ex.expanded() if row[0][:2] in live]
    assert len(rows) == len(live) * 8
    for key, p, g, t, b in rows:
        transport(key, lp, b)
        assert len(g) <= 59
        if len(g) == 59:
            assert paths(g) == [4, 4]
    b = ex.envelope(row[-1] for row in rows)
    assert all(ex.pull(b, p) == b for p in groups)
    assert all(l <= a < h <= u for (l, u), (a, h) in zip(P["envelope"], b, strict=True))
    words = sorted(
        set("".join(str(int(tuple(e) in g)) for e in P["variable"]) for _, p, g, t, _ in rows)
    )
    print(
        "Remaining projections",
        len(rows),
        "distinct T,G",
        len({(t, g) for _, p, g, t, _ in rows}),
        "strings",
        len(words),
    )
    omitted = sum(
        len(r["possible_omissions"]) for r in atlas["rows"] if (r["case"], r["index"]) in live
    )
    print("Individual spoke omissions before the weighted deficit cut", omitted)
    v.update(
        variable=P["variable"],
        strings=words,
        envelope=b,
        permutations=groups,
        recovery=[[j, i, lp[j, i]] for j, i in sorted(live)],
        pivot_cases=[event(b, e, "all") for e in R],
    )
    for n, e in enumerate(R):
        for part in ["near", "middle", "outer"]:
            v0 = event(b, e, part)
            c = 0
            for key, _, g, _, raw in rows:
                u = event(raw, e, part)
                if u is None:
                    continue
                assert all(
                    l <= x < y <= h
                    for (l, h), (x, y) in zip(v0["intervals"], u["intervals"], strict=True)
                )
                assert all(
                    (f in g) == (a >= 440000)
                    for f, (a, h) in zip(pairs, u["intervals"], strict=True)
                )
                c += 1
            print("PASS projection", n, part, "nonempty", c)
    return v


def query(n, part, key=None):
    tab = read("flux/live.json")
    if key is None:
        return event(tab["envelope"], R[n], part)
    lp = {(j, i): k for j, i, k in tab["recovery"]}
    if key[:2] not in lp:
        raise ValueError("case not in current open list")
    for pos, p, g, t, b in ex.expanded():
        if pos == key:
            v = event(b, R[n], part)
            if v is None:
                return
            m = transport(key, lp, b)
            if key[:2] == (8, 70):
                inv = [groups[key[2]].index(s) for s in range(21)]
                v["strictly_larger"] = [
                    [ex.move(tuple(e), inv), ex.move(tuple(f), inv)]
                    for e, f in ta.chart["choices"][1:]
                ]
            v.update(
                row=key,
                contacts=g,
                original_triangulation=t,
                to_record=p,
                force_to_event=m,
                force_intervals=[v["intervals"][slot(m[a], m[z])] for a, z in plan["coordinates"]],
            )
            return v
    raise ValueError(key)


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("branch", type=int, nargs="?", choices=[0, 1])
    a.add_argument("--case", nargs=2, type=int)
    a.add_argument("--permutation", type=int, choices=range(8), default=0)
    a.add_argument("--band", choices=["all", "near", "middle", "outer"], default="all")
    a.add_argument("--save", action="store_true")
    args = a.parse_args()
    if args.branch is None:
        data = status(exclude.verify())
        inverse.save(here / "live.json", data)
    else:
        key = (*args.case, args.permutation) if args.case is not None else None
        print(json.dumps(query(args.branch, args.band, key), separators=(",", ":")))
