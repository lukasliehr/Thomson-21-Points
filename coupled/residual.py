"""Use the selected labelling consistently for T, contacts and the exterior tests."""

from collections import Counter
import json, sys, argparse
from pathlib import Path

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from coupled.palette import problem, make
from contacts import inputs, exact, pairs, slot
from prune.profile_after import graphs

rec, C, star, active = problem()
data = inputs()
chart = json.loads((here / "labels.json").read_text())
selection = {(j, i): tuple(s) for j, i, s in chart["representatives"]}
events = json.loads((tree / "stability/branches.json").read_text())
maps = json.loads((tree / "continuum/maps.json").read_text())
label = {(j, i): k for k, u in enumerate(maps) for j, i, _ in u["members"]}


def root(j, i):
    d, b, _ = data[j]
    S = selection[j, i]
    assert S in {s for G, s in make(j, i, d, b, rec, active)}
    c = exact(d, b, S)
    assert c
    marks = [d.hinges[d.inc[t][0]] for t in S if t not in d.edges]
    for e, u, rim in marks:
        if len(marks) == 2:
            c[e][1] = min(c[e][1], 655751)
            c[u][1] = min(c[u][1], 544190)
            shared = set(marks[0][2]) & set(marks[1][2])
            assert len(shared) == 1
            for t in rim:
                c[t][0] = max(c[t][0], 563600 if t in shared else 469500)
        else:
            assert len(marks) == 1
            c[e][1] = min(c[e][1], 659054)
            c[u][1] = min(c[u][1], 545743)
            for t in rim:
                c[t][0] = max(c[t][0], 464900)
    assert d.refine(c)
    p = rec["permutations"][str(j)]
    order = [slot(p[h], p[k]) for h, k in pairs]
    assert sorted(order) == list(range(210))
    R, G, (w, m, r, g) = graphs(d, S)
    contacts = {a for a, t in enumerate(order) if t in G}
    forced = {slot(*a) for a in chart["forced"]}
    variables = [slot(*a) for a in chart["variable"]]
    assert forced <= contacts <= forced | set(variables)
    assert all((c[t][0] >= 440000 if t in G else c[t][1] <= 440000) for t in range(210))
    if w + m == 3:
        assert label[j, i] in (145, 146, 147)
        assert maps[label[j, i]]["R"] == maps[145]["R"]
        quads = []
        for t in S:
            e = d.edges.index(t) if t in d.edges else d.inc[t][0]
            quads.append(set(pairs[d.edges[e]] + pairs[d.opp[e]]))
        (single,) = (q for q in quads if all(u == q or u.isdisjoint(q) for u in quads))
        rest = set.union(*quads) - single
        assert len(rest) == 6 and all(slot(a, b) not in G for a in single for b in rest)
    return dict(
        case=j,
        index=i,
        word=rec["words"][str(j)],
        changes_in_record=S,
        map_id=label[j, i],
        weak=w,
        marked=m,
        contact_bits="".join("1" if a in contacts else "0" for a in variables),
        intervals=[c[t] for t in order],
    )


def project(row, margins=None):
    """margins is a reference-order edge. Pick a most violated product floor."""
    j = row["case"]
    c = [q.copy() for q in row["intervals"]]
    if margins is not None:
        floors = {(a, b): k for a, b, k in events[str(j)]["combined"]}
        if margins not in floors:
            raise ValueError("Edge absent from combined floor list")
        t = slot(*margins)
        v = floors[margins]
        c[t][1] = min(c[t][1], v)
        for e, q in floors.items():
            f = slot(*e)
            c[f][0] = max(c[f][0], c[t][0] + q - v)
            c[t][1] = min(c[t][1], c[f][1] + v - q)
        if any(l >= h for l, h in c):
            return None
    coords = [[a, b, *c[slot(a, b)]] for a, b in chart["reconstruction"]["coordinates"]]
    assert len(coords) == 39 and all(440000 <= l < h <= 791500 for a, b, l, h in coords)
    return dict(row, intervals=c, coordinate_box=coords, selected_edge=margins)


def check():
    live = json.loads((here / "live.json").read_text())["surviving_indices"]
    assert len(selection) == len(chart["representatives"])
    assert set(selection) == {(int(j), i) for j, items in live.items() for i in items}
    rows = [root(*key) for key in sorted(selection)]
    triple = Counter(row["map_id"] for row in rows if row["weak"] + row["marked"] == 3)
    print("PASS all three-quadrilateral maps match the R list at 145", sorted(triple.items()))
    print("Contact vectors in selected labels", len(set(row["contact_bits"] for row in rows)))
    nums = Counter()
    for row in rows:
        box = project(row)
        j = row["case"]
        opts = events[str(j)]["combined"]
        restricted = [(a, b) for a, b, v in opts if project(row, (a, b))]
        assert restricted
        nums[j] += len(restricted)
        assert all(box["intervals"][slot(a, b)] == [l, h] for a, b, l, h in box["coordinate_box"])
    print(
        "PASS",
        len(rows),
        "exact domains. Nonempty extreme-edge tests by case",
        sorted(nums.items()),
    )
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, nargs="?")
    parser.add_argument("index", type=int, nargs="?")
    parser.add_argument("--edge", type=int, nargs=2)
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    if args.case is not None:
        r = root(args.case, args.index)
        print(
            json.dumps(
                project(r, tuple(sorted(args.edge)) if args.edge else None), separators=(",", ":")
            )
        )
    else:
        text = json.dumps(check(), separators=(",", ":")) + "\n"
        dst = here / "domains.json"
        if args.save:
            dst.write_text(text)
        else:
            assert text == dst.read_text()
