"""Finite check of the four triplet replacements in the 52-edge graph."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
tree = here.parent
pairs = list(combinations(range(21), 2))
idx = {e: k for k, e in enumerate(pairs)}
events = json.loads((tree / "joint/events.json").read_text())
chart = json.loads((tree / "joint/chart.json").read_text())
C = set(map(tuple, events["graph"]))
H = set(map(tuple, chart["edges"]))
group = [tuple(p) for p in events["permutations"]]
unit = tuple(range(21))
base = (4, 12, 3, 2, 0, 5, 8, 14, 6, 11, 18, 9, 1, 13, 7, 15, 19, 20, 10, 16, 17)
ring = {(6, 7), (7, 16), (16, 20), (6, 20)}
pole = {(0, 2), (1, 5)}
spokes = {(i, j) for i, j, a in events["spokes"] if a <= 631000}
sectors = {(6, 7): 10, (7, 16): 11, (16, 20): 19, (6, 20): 8}
assert set(sectors) == ring
quadrilateral = {tuple(sorted((17, v))) for v in sectors.values()}


def compose(p, q):
    return tuple(p[j] for j in q)


def move(p, e):
    return tuple(sorted(p[i] for i in e))


def image(p, A):
    return frozenset(move(p, e) for e in A)


def four_sides(e, a):
    return {tuple(sorted([i, j])) for i in e for j in a}


rims = {e: four_sides(e, (17, b)) for e, b in sectors.items()}
rim = set.union(*rims.values())
assert len(rim) == 12 and rim <= C
assert max(sum(u in sides for sides in rims.values()) for u in rim) == 2


def replacements():
    assert len(group) == 8 and unit in group and compose(base, base) == unit
    assert len(C) == 52 and len(H) == 54 and C <= H
    switches = {}
    for p in group:
        assert sorted(p) == list(unit) and image(p, C) == C
        assert all(compose(p, q) in group for q in group)
        assert all(image(p, B) == B for B in (spokes, pole, ring, quadrilateral))
        q = compose(p, compose(base, tuple(p.index(i) for i in unit)))
        D, L = C - image(q, C), image(q, C) - C
        assert D == image(p, [(5, 12), (8, 14), (14, 19)])
        assert L == image(p, [(1, 5), (6, 7), (7, 16)])
        assert compose(q, q) == unit and image(q, D) == L
        assert L not in switches or switches[L][0] == D
        switches[L] = (D, q)
    assert len(switches) == 4
    assert Counter(e for D, _ in switches.values() for e in D) == Counter(spokes)
    for u in pole:
        assert Counter(e for L in switches if u in L for e in L - {u}) == Counter(ring)
    return switches


def graphs(row):
    T, G, R = set(H), set(H), set(H)
    marks = {}
    for j, b in enumerate(row["word"]):
        choice = list(map(tuple, chart["choices"][j]))
        T.add(choice[int(b)])
        state = row["contacts"][2*j:2*j+2]
        for e, yes in zip(choice, state, strict=True):
            if yes == "1":
                G.add(e)
                if state != "11":
                    R.add(e)
        if state == "11":
            for k, e in enumerate(choice):
                marks[e] = choice[1-k]
    assert G - R == set(marks)
    assert set(e for e, (l, h) in zip(pairs, row["intervals"], strict=True) if l >= 440000) == G
    assert all(l < h and (h <= 440000 or l >= 440000) for l, h in row["intervals"])
    return T, G, R, marks


def orientation(p):
    signs = set()
    for f in chart["faces"]:
        if set(combinations(sorted(f), 2)) <= C:
            g = [p[i] for i in f]
            # An image triangle can be in one of the filled quadrilaterals.
            signs.add(tuple(g))
    assert len(signs) == 28
    return signs


def check_faces(T, p):
    # Determine the orientations of all T-faces by propagating from the known 32.
    dirs = {tuple(sorted(f)): tuple(f) for f in chart["faces"]}
    faces = [f for f in combinations(range(21), 3) if set(combinations(f, 2)) <= T]
    assert len(faces) == 38
    def sides(f):
        return {(f[i], f[(i+1) % 3]) for i in range(3)}
    used = set().union(*(sides(f) for f in dirs.values()))
    for _ in range(6):
        for f in faces:
            if f in dirs:
                continue
            if sides(f) & used:
                dirs[f] = f[::-1]
            elif sides(f[::-1]) & used:
                dirs[f] = f
            else:
                continue
            used.update(sides(dirs[f]))
    assert len(used) == 114 and len(dirs) == 38
    same = {sides(f) == sides(dirs[tuple(sorted(f))]) for f in orientation(p)}
    assert len(same) == 1


def transport(row, p):
    return [row["intervals"][idx[move(p, e)]] for e in pairs]


def charts(row):
    switches = replacements()
    T, G, R, marks = graphs(row)
    states = {frozenset(C): unit}
    todo = [unit]
    while todo:
        p = todo.pop()
        assert image(p, C) <= R
        check_faces(T, p)
        assert all(l <= a < b <= h for (a, b), (l, h) in
                   zip(transport(row, p), events["envelope"], strict=True))
        assert not image(p, pole) <= G and not image(p, pole) & marks.keys()
        for e in ring:
            u = move(p, e)
            if u in marks:
                assert marks[u] == move(p, (17, sectors[e]))
        for g in group:
            y = compose(p, g)
            for L, (_, q) in switches.items():
                if not image(y, L) <= R:
                    continue
                z = compose(y, q)
                k = image(z, C)
                if k not in states:
                    states[k] = z
                    todo.append(z)
                assert any(compose(states[k], a) == z for a in group)
    return list(states.values())


def alternatives():
    return [[row["case"], row["index"], list(p)] for row in chart["domains"] for p in charts(row)[1:]]


def entry_inclusion():
    # The existing three-point proofs are inputs. Here only their domains are tested.
    sys.path.insert(0, str(tree))
    from stability.verify import codec, check16, level, floors
    for name in ["floors", "uniform"]:
        ct = codec.unpack(tree / "stability" / (name + ".xz"))
        for e, (lo, hi) in zip(pairs, events["envelope"], strict=True):
            if level(e) < 4:
                if name == "uniform":
                    continue
                lo = max(lo, 1000*floors[level(e)])
            assert check16.as_fraction(ct.pair[e]["lo"]) <= Fraction(lo, 10**6)
            assert check16.as_fraction(ct.pair[e]["hi"]) >= Fraction(hi, 10**6)
        print("PASS entire envelope inclusion for the", name, "test")


def main():
    switches = replacements()
    envelopes = events["envelope"]
    for p in group:
        assert [envelopes[idx[move(p, e)]] for e in pairs] == envelopes
        check_faces(graphs(chart["domains"][0])[0], p)
    for A, lo, hi in [(C, 440000, 791500), (ring, -479800, 775000),
                      (pole | quadrilateral, -563719, 775000)]:
        assert all(lo <= envelopes[idx[e]][0] < envelopes[idx[e]][1] <= hi for e in A)
    for L, (D, _) in switches.items():
        print("PASS replace", sorted(D), "by", sorted(L))
    dist = Counter(len(charts(row)) for row in chart["domains"])
    assert dist == Counter({1: 51, 2: 11, 3: 1})
    print("PASS", sum(dist.values()), "rows, numbers of allowed core copies", sorted(dist.items()))
    out = json.dumps(alternatives(), separators=(",", ":")) + "\n"
    dest = here / "alternatives.json"
    if "--save" in sys.argv:
        dest.write_text(out)
    else:
        assert out == dest.read_text()
    print("PASS 76 labellings up to the eight group elements, including 13 alternatives")
    entry_inclusion()


if __name__ == "__main__":
    main()
