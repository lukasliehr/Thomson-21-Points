"""The remaining assignments and their labelled exterior domains."""

from pathlib import Path
import sys, json, argparse
from collections import Counter

wd = Path(__file__).resolve().parent
repo = wd.parent
sys.path.insert(0, str(repo))
from strict import front as old, focus
from flux import front as balance
from core.states import ta, slot, pairs
from prune.profile_after import profile, check_union
from switches import graphs, ring
from bend import diagonals

doubles = {(3, 77), (8, 23), (8, 71), (8, 72)}
single = {(3, 4), (7, 2)}
removed = doubles | single
live = focus.live - removed
caps = {(j, i): 1000 * h for j, i, h in json.loads((wd / "sum.json").read_text())}
hull = json.loads((repo / "whole/ring.json").read_text())
ringdata = {(r["case"], r["index"]): r for r in hull["assignments"]}
extra = json.loads((wd / "pole.json").read_text())
previous = json.loads((repo / "strict/orbits.json").read_text())
C = ta.C
H = old.H


def components(edges):
    deg = Counter(v for e in edges for v in e)
    assert sorted(deg.values()) == [5] * 10 + [6] * 11
    left = {v for v in deg if deg[v] == 5}
    parts = []
    while left:
        todo = [left.pop()]
        for a in todo:
            for x, y in edges:
                if a not in (x, y):
                    continue
                t = x + y - a
                if t in left:
                    todo.append(t)
                    left.remove(t)
        counts = [sum(a in e and set(e) <= set(todo) for e in edges) for a in todo]
        assert counts == [0] or sorted(counts) == [1, 1] + [2] * (len(todo) - 2)
        parts.append(len(todo))
    return sorted(parts)


def flipdata(j, i, e, inv):
    d = ta.data[j][0]
    p = ta.rec[j, i]["to_record"]
    x = slot(p[e[0]], p[e[1]])
    _, q, rim = d.hinges[d.edges.index(x)]
    u = [inv[p.index(k)] for k in range(21)]
    return dict(
        missing=old.ex.move(e, inv),
        replacing=old.ex.move(pairs[q], u),
        sides=sorted(old.ex.move(pairs[v], u) for v in rim),
    )


def shape(j, i, g, b):
    # All placements are expressed in the output labels. The initial exchange,
    # when needed in 3/0, is made before choosing an exterior pivot.
    tab = ringdata[j, i]
    inv = [g.index(t) for t in range(21)]
    _, _, R, _ = graphs(ta.rec[j, i])
    rr = set(tuple(e) for e in tab["ring"])
    assert rr == ring & R
    proven = {(a, z) for u, v, a, z in extra if (j, i) == (u, v)}
    assert proven <= R
    choices = []
    for edges, s in tab["possibilities"]:
        present = set(map(tuple, edges))
        if (proven & rr) - present:
            continue
        moved = old.move(present, g)
        flips = [flipdata(j, i, e, inv) for e in sorted(rr - present)]
        if any(
            b[slot(*f["missing"])][0] >= 449800
            or b[slot(*f["replacing"])][1] <= 426800
            or any(b[slot(*e)][1] <= 551500 for e in f["sides"])
            for f in flips
        ):
            continue
        mapping = [inv[k] for k in ta.groups[s]]
        assert {old.ex.move(e, mapping) for e in H} <= C | set(moved)
        choices.append(dict(genuine=moved, hull_to_event=mapping, omissions=flips))
    return choices


def query(n, part, key=None):
    if key is not None and key[:2] not in live:
        raise ValueError("outside the current list")
    v = old.query(n, part, key)
    if v is None:
        return
    v["fixed_hull_edges_at_least"] = 52
    v["total_genuine_contacts_at_least"] = 54
    if key is None:
        return v
    j, i, k, s = key
    g = ta.groups[s]
    b = v["intervals"]
    choices = shape(j, i, g, b)
    if not choices:
        return
    v["ring_options"] = choices
    forced = set.intersection(*(set(c["genuine"]) for c in choices))
    T, G, R, M = graphs(ta.rec[j, i])
    plus = old.move([(a, z) for u, v, a, z in extra if (j, i) == (u, v)], g)
    edges = C | forced | set(plus) | {e for e in old.move(R, g) if b[slot(*e)][0] >= 449800}
    v["total_genuine_contacts_at_least"] = min(len(edges | set(c["genuine"])) for c in choices)
    if len(G) == 58:
        assert v["total_genuine_contacts_at_least"] >= 55
    v["genuine_hull_edges"] = sorted(edges)
    if M:
        (e,) = T & set(M)
        p, q = [old.move([a], g)[0] for a in [e, M[e]]]
        cap = caps[j, i]
        a, c = slot(*p), slot(*q)
        assert b[a][0] >= 440000 and b[c][0] >= 440000
        b[a][1] = min(b[a][1], cap - b[c][0])
        b[c][1] = min(b[c][1], cap // 2, cap - b[a][0], b[a][1])
        if b[a][0] >= b[a][1] or b[c][0] >= b[c][1]:
            return
        v["crossing"] = dict(
            retained=p,
            omitted=q,
            sum_below=cap,
            rim=sorted(tuple(sorted((u, w))) for u in p for w in q),
        )
        assert set(v["crossing"]["rim"]) <= set(v["contacts"])
        assert b[a][1] <= 500000 and b[c][1] <= 470000
        v["input31_bounds"] = old.inverse.bounds(old.plan, b)
        m = v["force33_to_event"]
        v["force33_intervals"] = [b[slot(m[x], m[y])] for x, y in balance.plan["coordinates"]]
    return v


def status():
    universe = {
        (int(j), i)
        for j, b in balance.read("continuum/open_patterns.json").items()
        for i in range(len(b["changes"]))
    }
    assert len(universe) == 390 and len(live) == 50 and set(caps) == set(diagonals.keys())
    assert set(ringdata) == focus.live and hull["permutations"] == ta.groups
    v = profile(universe - live)
    check_union(universe - live)
    assert not v["double_marks"] and not v["cost_five"] and v["marked_triples"] == [146]
    types = Counter()
    hi = []
    for j, i in sorted(live | single):
        r = ta.rec[j, i]
        T, G, R, M = graphs(r)
        assert len(M) <= 2 and len(G) <= 58
        assert (len(M) == 2) == ((j, i) in (set(caps) | single))
        if len(G) == 58:
            assert len(R) == 56 and len(M) == 2
            assert components(G) == ([1, 3, 6] if (j, i) in single else [1, 4, 5])
            assert r["map_id"] == (24 if (j, i) in single else 55)
            if (j, i) in live:
                hi.append([j, i])
        if (j, i) in live:
            types[len(G), len(M) // 2] += 1
    assert hi == [[3, 10], [8, 2]]
    maps = balance.read("continuum/maps.json")
    assert components(maps[24]["G"]) == [1, 3, 6] and components(maps[55]["G"]) == [1, 4, 5]
    print("PASS maximum 58 contacts, one possible graph, two assignments", hi)
    print("PASS contact and crossing counts", sorted(types.items()))
    v.update(
        excluded_here=sorted(removed),
        at_58=hi,
        cap_rows=[[j, i, h] for (j, i), h in sorted(caps.items())],
        counts_by_graph=[[g, m, n] for (g, m), n in sorted(types.items())],
        possible_before_pivot=previous["possible_before_pivot"],
        knots=old.knots,
        permutations=ta.groups,
        scale=10**6,
    )
    assert all(tuple(x[:2]) in live for x in previous["possible_before_pivot"])
    rows = []
    for source in previous["placements"]:
        n, part = source["branch"], source["part"]
        keep = []
        seen = set()
        strings = set()
        for key in source["rows"]:
            if tuple(key[:2]) not in live:
                continue
            val = query(n, part, tuple(key))
            if val is None:
                continue
            keep.append(key)
            seen.add(tuple(key[:2]))
            strings.add(tuple(val["contacts"]))
            assert set(val["genuine_hull_edges"]) <= set(val["contacts"])
            assert len(val["input31_bounds"]) == 31
        assert len(seen) == (15 if part in ("near", "extended") else 50)
        print(
            "PASS branch",
            n,
            part,
            "assignments",
            len(seen),
            "placements",
            len(keep),
            "contact patterns",
            len(strings),
        )
        rows.append(dict(branch=n, part=part, rows=keep))
    v["placements"] = rows
    return v


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("branch", nargs="?", type=int, choices=[0, 1])
    a.add_argument("--case", nargs=2, type=int)
    a.add_argument("--band", choices=old.parts, default="outer")
    a.add_argument("--permutation", type=int, choices=range(8), default=0)
    a.add_argument("--save", action="store_true")
    args = a.parse_args()
    if args.branch is None:
        old.inverse.save(wd / "live.json", status())
    else:
        key = (*args.case, 0, args.permutation) if args.case else None
        print(json.dumps(query(args.branch, args.band, key), separators=(",", ":")))
