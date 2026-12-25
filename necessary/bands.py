"""Verify the high diagonal and low spoke comparisons on transported unions."""

from switches import (chart, charts, here, events, group, move, pairs, graphs,
                      tree, unit, image, transport as moved_box, ring, check_faces,
                      quadrilateral as Q)
from collections import Counter, defaultdict
from itertools import combinations
import json
import lzma
import sys
import time

sys.path.insert(0, str(tree / "continuum"))
from contacts import inputs
import kernel
from kernel import slot
import numpy as np

data = inputs()
A = {(i, j) for i, j, l in events["spokes"] if l == 662000}
assert A == {move(p, (3, 12)) for p in group} and len(A) == 8

# Record slots after quotienting by the triangulation group. Thresholds in thousandths.
retained = {(3, 105): 535, (3, 138): 550, (7, 1): 535, (8, 1): 540}
omitted = {(3, 33): 490, (3, 127): 495, (7, 21): 490, (8, 21): 495}
floors = {
    (3, 4): 490, (3, 24): 515, (3, 39): 470, (3, 45): 470,
    (3, 63): 515, (3, 111): 515,
    (7, 119): 500, (7, 132): 515, (7, 151): 515, (7, 170): 470,
    (8, 39): 515, (8, 57): 500, (8, 80): 500, (8, 144): 515, (8, 170): 515,
}
exceptions = {(3, 1), (3, 20), (8, 79)}
double_floor = 470
exchange = (9, 1, 18, 8, 19, 14, 11, 17, 3, 0, 16, 6, 20, 15, 5, 13, 10, 7, 2, 4, 12)


def transport(row, products):
    # Apply the same permutation to the event and the entire 210-interval array.
    j = row["case"]
    d = data[j][0]
    p = row["to_record"]
    slots = [slot(p[i], p[k]) for i, k in pairs]
    sel = [slots[slot(*e)] for e in products]
    def order(q):
        return tuple(sorted(q[t] for t in sel))
    q = min(d.perms, key=order)
    assert sorted(q) == list(range(210)) and {q[t] for t in d.edges} == set(d.edges)
    box = [None]*210
    for t, interval in zip(slots, row["intervals"], strict=True):
        box[q[t]] = interval
    assert all(lo <= a < b <= hi for (a, b), (lo, hi) in zip(box, d.root, strict=True))
    return (j, *order(q)), box


def groups():
    # Build the actual union domains before imposing the event on the group hull.
    result = defaultdict(list)
    for r in chart["domains"]:
        T, G, R, marks = graphs(r)
        for e, f in marks.items():
            kind, table = ("retained", retained) if e in T else ("omitted", omitted)
            key, b = transport(r, [e])
            assert (e in T) == (f not in T)
            assert key in table
            result[kind, table[key], *key].append(b)
        for p in charts(r):
            for e, f in combinations(sorted(move(p, u) for u in Q), 2):
                if min(r["intervals"][slot(*w)][1] for w in [e, f]) <= 620000:
                    continue
                assert {e, f} <= T
                key, b = transport(r, [e, f])
                if p == unit:
                    result["q", 620, *key].append(b)
                if key[0] == 8:
                    result["allq", 645, *key].append(b)
                else:
                    assert p == unit
        low = []
        for e in sorted(A):
            key, b = transport(r, [e])
            if key in exceptions:
                low.append(e)
            else:
                h = floors[key]
                assert h >= double_floor
                k = "single"
                if key == (8, 80):
                    assert b[151][0] >= 440000 or b[151][1] <= 440000
                    k += str(int(b[151][0] >= 440000))
                result[k, h, *key].append(b)
        for e, f in combinations(low, 2):
            key, b = transport(r, [e, f])
            result["double", double_floor, *key].append(b)
        # A product >= .620 must be an uncrossed contact, by the marked comparisons.
        # Four ring edges are impossible by winding. Two Q edges are handled above.
        U = R & (Q | ring)
        assert len(U) <= 4
        if len(U) == 4 and len(U & Q) == 1:
            assert r["case"] == 3 and r["index"] in [0, 6]
            if r["index"] == 0:
                # This exchange preserves the entire given chart domain and T,G,R.
                assert sorted(exchange) == list(unit)
                assert all(image(exchange, B) == B for B in (T, G, R))
                assert moved_box(r, exchange) == r["intervals"]
                check_faces(T, exchange)
                U |= image(exchange, U)
                assert len(U) == 6
            p = r["to_record"]
            box = [None]*210
            for e, interval in zip(pairs, r["intervals"], strict=True):
                box[slot(*move(p, e))] = interval
            result["four", 620, 3, *sorted(slot(*move(p, e)) for e in U)].append(box)
    return dict(result)


def domain(key, rows):
    name, v, j, *slots = key
    d = data[j][0]
    b = [[min(l for l, h in a), max(h for l, h in a)] for a in zip(*rows, strict=True)]
    for s in slots:
        if name.startswith("single") or name == "double":
            b[s][1] = min(b[s][1], v*1000)
        else:
            b[s][0] = max(b[s][0], v*1000)
    assert all(l < h for l, h in b) and d.refine(b)
    return d, b


def check_node(d, b, node):
    assert isinstance(node, list) and node
    if b is None:
        assert node == ["E"]
        return []
    if node[0] == "B":
        _, t, v, left, right = node
        assert type(t) == type(v) == int and 0 <= t < 210 and b[t][0] < v < b[t][1]
        return check_node(d, d.child(b, t, 1, v), left) + check_node(d, d.child(b, t, 0, v), right)
    tag, cap, raw = node
    assert tag in ["L", "H"] and type(cap) == int and 0 <= cap <= 4000
    assert len(raw) == 1391 and all(type(x) == int and abs(x) <= 2**24 for x in raw)
    assert raw[991] > 0
    z = d.score(b, np.asarray(raw, dtype="<i4"), cap, tag == "H")
    assert z > 0, (tag, cap, z)
    return [z*10**12 // (raw[991]*2**28)]


def main():
    start = time.monotonic()
    work = groups()
    kernel.init()
    kernel.init_fine()
    tasks = json.loads(lzma.decompress((here / "bands.xz").read_bytes()))
    assert len(tasks) == len(work) and {tuple(k) for k, _ in tasks} == set(work)
    counts, checks = Counter(), Counter()
    for k, node in tasks:
        key = tuple(k)
        rows = work[key]
        d, b = domain(key, rows)
        scores = check_node(d, b, node)
        counts[k[0]] += len(rows)
        checks[k[0]] += len(scores)
        print("PASS", *key, "inputs", len(rows), "leaves", len(scores),
              "minimum excess in trillionths", min(scores))
    print("PASS comparisons", sorted(checks.items()), "total", sum(checks.values()))
    print("Transported events", sorted(counts.items()))
    print("Wall %.2f seconds" % (time.monotonic()-start))


if __name__ == "__main__":
    main()
