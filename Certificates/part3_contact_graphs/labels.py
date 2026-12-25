"""Step 3.9. Common labels for the 63 contact assignments, and the intervals of all products: rows.json.

labels.json contains the 54 common pairs, three quadrilaterals with their two diagonals, and for each row a
bijection from the common labels to the labels of the graph6 record. The program checks: in the common labels
  * the triangulation consists of the 54 pairs and of one diagonal of each quadrilateral,
  * the 54 pairs are contacts, and all other contacts are among the six diagonals.
A row of rows.json is [case, index, contacts, intervals]. The six symbols of contacts belong to the pairs 1-5,
0-2, 7-16, 11-17, 16-20, 17-19: 1 for a contact. The intervals of the 210 pairs are in millionths."""
import json
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / 'kernels')]
import assignments
import crossings
import exclusions
import leaves as lv
from boxes import CUT, pairs, slot

data = json.loads((here / 'labels.json').read_text())
common = {tuple(e) for e in data['common']}
quadrilaterals = [[tuple(e) for e in q] for q in data['quadrilaterals']]
diagonals = [e for q in quadrilaterals for e in q]
to_record = {(j, i): p for j, i, p in data['rows']}


def slots(p):
    """For each pair of common labels its slot in the labels of the record."""
    return [slot(p[x], p[y]) for x, y in pairs]


def record_box(key, box):
    """The box of a row in the labels of the record."""
    out = [None] * 210
    for s, interval in zip(slots(to_record[key]), box, strict=True):
        out[s] = list(interval)
    return out


def rows():
    """The rows of rows.json: {(case, index): (contacts, intervals)}."""
    return {(j, i): (w, b) for j, i, w, b in json.loads((here / 'rows.json').read_text())}


def refined(d, S, b):
    """The box of the assignment S with the bounds of step 3.8 at its crossings."""
    marks = []
    for t in S:
        if t not in d.edges:
            e, = d.inc[t]  # only one edge can be the retained diagonal
            marks.append(d.hinges[e])
    assert len(marks) <= 2
    if len(marks) == 2:
        bound = crossings.TWO
        shared = set(marks[0][2]) & set(marks[1][2])
        assert len(shared) == 1
    else:
        bound, shared = crossings.ONE, set()
    for e, u, sides in marks:
        b[e][1] = min(b[e][1], bound['retained'])
        b[u][1] = min(b[u][1], bound['omitted'])
        for t in sides:
            b[t][0] = max(b[t][0], bound['common' if t in shared else 'side'])
    assert d.refine(b)
    return b


def main():
    assert len(common) == 54 and diagonals == [(1, 5), (0, 2), (7, 16), (11, 17), (16, 20), (17, 19)]
    assert common.isdisjoint(diagonals)
    for e, f in quadrilaterals:  # the four sides of each quadrilateral are common pairs
        assert all(tuple(sorted((x, y))) in common for x in e for y in f)
    listed = assignments.listed()
    assert set(to_record) == set(listed) - set(exclusions.excluded()) and len(to_record) == 63
    out = []
    for key in sorted(to_record):
        d = lv.domain(key[0])
        S, b = listed[key]
        s = slots(to_record[key])
        assert sorted(s) == list(range(210))
        T = {e for e, t in zip(pairs, s) if t in d.edges}
        G = {e for e, t in zip(pairs, s) if t in set(d.edges) ^ set(S)}
        assert common <= T and T - common <= set(diagonals) and all(len(T & set(q)) == 1 for q in quadrilaterals)
        assert common <= G and G - common <= set(diagonals)
        b = refined(d, S, b)
        intervals = [b[t] for t in s]
        assert all(l >= CUT if e in G else h <= CUT for e, (l, h) in zip(pairs, intervals))
        out.append([*key, ''.join(str(int(e in G)) for e in diagonals), intervals])
    lv.stored(here / 'rows.json', out)
    print(f'PASS common labels: {len(out)} rows with {len({r[2] for r in out})} contact graphs')


if __name__ == '__main__':
    main()
