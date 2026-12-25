"""Use the 59-contact domains in the exterior labels or check all their transports."""

from pathlib import Path
from itertools import combinations, product
import argparse
import sys
import json

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from flux import front
from core import exterior, tasks
from kernel import slot, pairs
from switches import graphs

raw_rows = json.loads((here / "residual.json").read_text())
six = json.loads((here / "intersections.json").read_text())["rows"]
rows = [(3, 77, [(r["paths"][0], r["intervals"]) for r in six])]
rows.extend(z for z in raw_rows if z[0] == 8)
polar = [(0, 2), (0, 15)]
m = 10**6
lp = {(j, i): a for j, i, a in front.read("flux/live.json")["recovery"]}


def tighten(box):
    # .950 <= x + y < 1.120. Upper interval endpoints are strict.
    c = [row.copy() for row in box]
    u, v = [slot(*e) for e in polar]
    for a, b in [(u, v), (v, u)]:
        c[a][0] = max(c[a][0], 950000 - c[b][1])
        c[a][1] = min(c[a][1], 1120000 - c[b][0])
    return c if all(lo < hi for lo, hi in c) else None


def columns(j, i, k, case, path, box, n, band):
    g = tasks.groups[k]
    q = [g.index(v) for v in range(21)]
    x = exterior.pull(box, g)
    event = front.event(x, front.R[n], band)
    if event is None:
        return None
    h = front.transport((j, i, k), lp, x)
    r = tasks.rec[j, i]
    T, G, R, marks = graphs(r)
    def moved(E):
        return sorted(exterior.move(e, q) for e in E)
    event.update(
        row=[j, i, k], subdomain=case, path=path,
        to_record=[r["to_record"][v] for v in g],
        force_to_event=h, contacts=moved(G), original_triangulation=moved(T),
        genuine_hull_edges=moved(R), polar_sum=[moved(polar), 950000, 1120000],
        force_intervals=[event["intervals"][slot(h[a], h[b])] for a, b in front.plan["coordinates"]],
    )
    if (j, i) == (3, 77):
        event["intersection"] = six[case]["ids"]
        if six[case]["ids"] == [4, 4]:
            event["may_order_le"] = [exterior.move(e, q) for e in polar]
    return event


def height(box, face, h, extra):
    p = [(u, v) for u, v in combinations(face, 2)]
    limits = [[max(box[slot(*e)][0], 475000 if extra and e in polar else 0),
               box[slot(*e)][1]] for e in p]
    if any(a >= b for a, b in limits):
        return
    r = m*m-h*h
    for t in product(*limits):
        x, y, z = (s*m-h*h for s in t)
        assert r > max(abs(x), abs(y), abs(z))
        assert r**3 + 2*x*y*z > r*(x*x + y*y + z*z)


def check():
    for j, i, entries in raw_rows:
        for _, box in entries:
            b = tighten(box)
            if b is None:
                continue
            G = graphs(tasks.rec[j, i])[1]
            for f in combinations(range(21), 3):
                if set(combinations(f, 2)) <= G:
                    height(b, f, 813380, False)
                    height(b, f, 818150, True)
    count = 0
    hits = {(n, band): 0 for n in [0, 1] for band in ["near", "middle", "outer"]}
    for j, i, L in rows:
        T, G, R, M = graphs(tasks.rec[j, i])
        faces = [f for f in combinations(range(21), 3) if set(combinations(f, 2)) <= G]
        assert len(faces) == 42
        assert all(sum(set(e) <= set(f) for e in polar) <= 1 for f in faces)
        assert all(sum(set(e) <= set(f) for f in faces) == 2 for e in polar)
        for case, (path, box) in enumerate(L):
            b = tighten(box)
            if not b:
                continue
            count += 1
            for f in faces:
                height(b, f, 813380, False)
                height(b, f, 818150, True)
            for k in range(8):
                for n, band in hits:
                    event = columns(j, i, k, case, path, b, n, band)
                    if event is None:
                        continue
                    assert len(event["force_intervals"]) == 33
                    assert len(event["genuine_hull_edges"]) == 55
                    for a, e in enumerate(pairs):
                        assert (e in event["contacts"]) == (event["intervals"][a][0] >= 440000)
                    hits[n, band] += 1
    print("PASS", count, "domains after polar projection")
    print("PASS all 42 contact triangles, support heights > .81338, at most two below or equal to .81815")
    for x, v in hits.items():
        print("PASS exterior branch", *x, "nonempty projected rows", v)


def query(j, i, k, case, branch, band):
    L, = [l for t, u, l in rows if (j, i) == (t, u)]
    if not 0 <= case < len(L):
        raise ValueError("subdomain index out of range")
    path, box = L[case]
    b = tighten(box)
    return columns(j, i, k, case, path, b, branch, band) if b else None


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--case", type=int, nargs=2)
    a.add_argument("--permutation", type=int, choices=range(8), default=0)
    a.add_argument("--subdomain", type=int, default=0)
    a.add_argument("--branch", type=int, choices=[0, 1], default=0)
    a.add_argument("--band", choices=["all", "near", "middle", "outer"], default="all")
    args = a.parse_args()
    if args.case is None:
        check()
    else:
        print(json.dumps(query(*args.case, args.permutation, args.subdomain, args.branch, args.band),
                         separators=(",", ":")))
