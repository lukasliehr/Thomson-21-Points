"""Steps 4.1 to 4.4. Sharper bounds for some products on all 63 rows: refined.json.

contacts.xz    4.1  lower bounds for 28 contacts of the common graph
diagonals.xz   4.2  bounds for the ten diagonals of the common graph
crossings.xz   4.3  upper bounds for the products at crossings, lower bounds for eight further contacts
An entry consists of the data of the comparison, the digest of the pooled box, and a tree that excludes it.
refined.json contains the 63 boxes with all these bounds: [case, index, contacts, intervals]."""
import json
from collections import defaultdict

from setting import (CUT, compared, digest, graphs, group, here, hull, lv, move, orbits, carried, refined, rows, slot)

LOWER = [545000, 537000, 540000, 521000, 516000]                 # 4.1, for the orbits 0 to 4
DIAGONAL = {9: (0, 741000), 10: (0, 730000), 11: (0, 728000)}    # 4.2, for the orbits 9 to 11
# 4.3, by completion and slot in the record.
RETAINED = {(3, 105): 535000, (3, 138): 550000, (7, 1): 535000, (8, 1): 540000}
OMITTED = {(3, 33): 490000, (3, 127): 495000, (7, 21): 490000, (8, 21): 495000}
EIGHT = {(3, 4): 490000, (3, 24): 515000, (3, 39): 470000, (3, 45): 470000, (3, 63): 515000, (3, 111): 515000,
         (7, 119): 500000, (7, 132): 515000, (7, 151): 515000, (7, 170): 470000, (8, 39): 515000, (8, 57): 500000,
         (8, 80): 500000, (8, 144): 515000, (8, 170): 515000}
NO_BOUND = {(3, 1), (3, 20), (8, 79)}
# In 12 rows the contacts contain further images of the 52 pairs, in the row 8/0 two of them. 4.1 is used for these as
# well: [case, index, p] with the pairs (p(x), p(y)) in place of (x, y).
SECOND = json.loads((here / 'images.json').read_text())
IDENTITY = list(range(21))
assert IDENTITY in group


def pooled(boxes, j):
    """The smallest box that contains the given ones, tightened."""
    b = hull(boxes)
    d = lv.domain(j)
    assert all(l <= a < h <= u for (l, u), (a, h) in zip(d.root, b))
    return b if d.refine(b) else None


def verify(name, expected, jobs):
    """expected: {data of the comparison: pooled box}. The archive must contain exactly these comparisons."""
    entries = lv.load(here / name)
    assert [tuple(e[0]) for e in entries] == list(expected), name
    for data, h, tree in entries:
        b = expected[tuple(data)]
        assert h == (digest(b) if b else None)
        lv.visit(lv.domain(data[0]), b, tree, jobs)


# ---- 4.1 ---------------------------------------------------------------------------------------
def images(second=True):
    for key in rows:
        yield key, IDENTITY
        if second:
            for j, i, p in SECOND:
                if (j, i) == key:
                    assert sorted(p) == IDENTITY
                    yield key, p


def events(lower, second=True):
    """The boxes with t_e < lower[z] for all pairs e of the orbit z and all rows, by completion and slot."""
    out = defaultdict(list)
    for key, p in images(second):
        box = rows[key][1]
        for z, v in enumerate(lower):
            for e in orbits[z]:
                e = move(p, e)
                if box[slot(*e)][0] < v:
                    t, b = carried(key, e, compared(box, e, 1, v))
                    out[key[0], t].append(b)
    return out


def contacts():
    every, first = events(LOWER), events(LOWER, second=False)
    assert set(every) == set(first)
    out = {}
    for j, t in sorted(every):
        boxes = every[j, t]
        if (j, t) == (3, 97):
            boxes = events([501000] * 5)[j, t]
        if (j, t) in ((8, 45), (8, 62)):  # the further images have weaker bounds here, see below
            boxes = first[j, t]
        out[j, t, 0] = pooled(boxes, j)
    for t, v in ((45, 455000), (62, 450000)):
        out[8, t, v] = pooled(events([v] * 5)[8, t], 8)
    return out


def with_contacts():
    """The rows with the bounds of 4.1."""
    out = {key: [list(x) for x in box] for key, (_, box) in rows.items()}
    for key, p in images():
        for z, v in enumerate(LOWER):
            for e in orbits[z]:
                e = move(p, e)
                t, _ = carried(key, e, rows[key][1])
                if (key[0], t) == (3, 97):
                    v1 = 501000
                elif p != IDENTITY and (key[0], t) in ((8, 45), (8, 62)):
                    v1 = {45: 455000, 62: 450000}[t]
                else:
                    v1 = v
                x = out[key][slot(*e)]
                x[0] = max(x[0], v1)
    return {key: refined(key, box) for key, box in out.items()}


# ---- 4.2 ---------------------------------------------------------------------------------------
def diagonals(boxes):
    out = defaultdict(list)
    for key, box in boxes.items():
        for z, limits in DIAGONAL.items():
            for e in orbits[z]:
                l, h = box[slot(*e)]
                for low, v in enumerate(limits):  # t < limits[0], then t >= limits[1]
                    if (h if low else -l) > (v if low else -v):
                        t, b = carried(key, e, compared(box, e, 1 - low, v))
                        out[key[0], t, low].append(b)
    return {k: pooled(out[k], k[0]) for k in sorted(out)}


def with_diagonals(boxes):
    out = {}
    for key, box in boxes.items():
        box = [list(x) for x in box]
        for z, (l, h) in DIAGONAL.items():
            for e in orbits[z]:
                x = box[slot(*e)]
                x[:] = [max(x[0], l), min(x[1], h)]
        out[key] = refined(key, box)
    return out


# ---- 4.3 ---------------------------------------------------------------------------------------
def crossing_events():
    """Starts from the boxes of part 3."""
    out = defaultdict(list)
    for key, (_, box) in rows.items():
        T, _, _, crossing = graphs(key)
        for e in crossing:
            t, b = carried(key, e, box)
            retained = e in T
            out[key[0], t, 0, (RETAINED if retained else OMITTED)[key[0], t], 0].append(b)
        for e in orbits[5]:
            t, b = carried(key, e, box)
            if (key[0], t) in NO_BOUND:
                continue
            part = 0
            if (key[0], t) == (8, 80):  # two separate comparisons, by the state of the pair 151
                assert b[151][0] >= CUT or b[151][1] <= CUT
                part = int(b[151][0] >= CUT)
            out[key[0], t, 1, EIGHT[key[0], t], part].append(b)
    result = {}
    for k in sorted(out):
        j, t, side, v, _ = k
        b = hull(out[k])
        b[t][side] = (min if side else max)(b[t][side], v)
        assert all(l < h for l, h in b) and lv.domain(j).refine(b)
        result[k] = b
    return result


def with_crossings(boxes):
    out = {}
    for key, box in boxes.items():
        T, _, _, crossing = graphs(key)
        box = [list(x) for x in box]
        for e in crossing:
            t, _ = carried(key, e, box)
            x = box[slot(*e)]
            x[1] = min(x[1], (RETAINED if e in T else OMITTED)[key[0], t])
        for e in orbits[5]:
            t, _ = carried(key, e, box)
            if (key[0], t) in EIGHT:
                x = box[slot(*e)]
                x[0] = max(x[0], EIGHT[key[0], t])
        out[key] = refined(key, box)
    return out


def boxes():
    """The refined boxes of step 4.4: {(case, index): (contacts, intervals)}."""
    return {(j, i): (w, b) for j, i, w, b in json.loads((here / 'refined.json').read_text())}


def main():
    jobs = []
    verify('contacts.xz', contacts(), jobs)
    step1 = with_contacts()
    verify('diagonals.xz', diagonals(step1), jobs)
    step2 = with_diagonals(step1)
    verify('crossings.xz', crossing_events(), jobs)
    lv.check(jobs, 'sharper bounds on 63 rows')
    lv.stored(here / 'refined.json', [[*key, rows[key][0], box] for key, box in with_crossings(step2).items()])


if __name__ == '__main__':
    main()
