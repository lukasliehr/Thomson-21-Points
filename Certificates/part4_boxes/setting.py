"""The 63 rows of part 3 in common labels, the relabellings of the common graph and pooled comparisons.

A comparison t_e < v or t_e >= v is excluded for many rows at once: the box of every row, with the comparison, is
carried to the labels of the graph6 record, and by a symmetry of the triangulation to the smallest image of the
slot of e. A tree excludes the smallest box that contains all of them."""
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / 'part3_contact_graphs'), str(here.parent / 'kernels')]
import labels
import leaves as lv
from boxes import CUT, digest, hull, pairs, slot  # noqa: F401
from labels import common, record_box, slots, to_record  # noqa: F401

# 52 of the common pairs, and the graph automorphisms of these pairs.
core = common - {(6, 7), (6, 20)}
assert len(core) == 52


def move(p, e):
    return tuple(sorted(p[i] for i in e))


def relabellings():
    N = [{j for j in range(21) if tuple(sorted((i, j))) in core} for i in range(21)]

    def go(p):
        if len(p) == 21:
            yield [p[i] for i in range(21)]
            return
        v = max(set(range(21)) - set(p), key=lambda i: (len(N[i] & set(p)), len(N[i])))
        for u in set(range(21)) - set(p.values()):
            if len(N[u]) == len(N[v]) and all((p[j] in N[u]) == (j in N[v]) for j in p):
                yield from go(p | {v: u})
    return sorted(go({}))


group = relabellings()
assert len(group) == 8 and all({move(p, e) for e in core} == core for p in group)
# Orbits of pairs under the eight relabellings. The first nine are the 52 pairs, the last three are the ten
# diagonals of five quadrilaterals.
orbits = [sorted({move(p, e) for p in group}) for e in
          [(3, 11), (6, 17), (6, 8), (0, 1), (0, 4), (3, 12), (6, 15), (8, 14), (0, 15), (6, 7), (0, 2), (8, 17)]]
assert sorted(e for o in orbits[:9] for e in o) == sorted(core) and sum(map(len, orbits[:9])) == 52


def graphs(key):
    """In common labels: the triangulation T, the contacts G, the uncrossed contacts R, and for every pair of a
    crossing the other one."""
    d, w = lv.domain(key[0]), rows[key][0]
    T = {e for e, t in zip(pairs, slots(to_record[key])) if t in d.edges}
    G, crossing = set(common), {}
    for k, (e, f) in enumerate(labels.quadrilaterals):
        state = w[2 * k:2 * k + 2]
        G |= {x for x, s in zip((e, f), state) if s == '1'}
        if state == '11':
            crossing |= {e: f, f: e}
    return T, G, G - set(crossing), crossing


rows = labels.rows()
assert len(rows) == 63


def carried(key, e, box):
    """The smallest image of the pair e among the slots of the record, and the box in these labels."""
    d, s = lv.domain(key[0]), slots(to_record[key])
    t = s[slot(*e)]
    g = min(d.perms, key=lambda f: f[t])
    out = [None] * 210
    for a, w in enumerate(s):
        out[g[w]] = list(box[a])
    return g[t], out


def compared(box, e, side, v):
    """The box with t_e < v (side 1) or t_e >= v (side 0)."""
    c, s = [list(x) for x in box], slot(*e)
    c[s][side] = (min if side else max)(c[s][side], v)
    return c


def refined(key, box):
    """The box of a row, tightened with the rules of part 3."""
    c = record_box(key, box)
    assert lv.domain(key[0]).refine(c)
    return [c[t] for t in slots(to_record[key])]
