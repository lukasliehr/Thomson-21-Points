"""Step 4.6. The row 3/77 is impossible.

The row has 59 contacts and two crossings, and its triangulation has one symmetry apart from the identity, which
also preserves the contacts. row_3_77.xz has four parts.
  cover     a tree that leaves eleven boxes open. No open box needs the symmetry at a split, so its inequalities
            hold in the given labels
  contacts  on these boxes 53 of the 55 uncrossed contacts, all except 0-2 and 0-15, have products >= .501. For 46 of
            them the intervals show this. For the others the parts of the boxes with a product < .501 are excluded,
            by one tree for the smallest box that contains all of them, or by one tree for each of them
  sum       on the eleven boxes .950 <= t(0,2) + t(0,15) < 1.120
  close     The minimizer also has the labels that arise by the symmetry. So it lies in one of the eleven boxes
            and in the image of one of them. Up to the symmetry there are six nonempty intersections. A tree
            excludes each of them. It may use the bounds for the sum, and in the intersection of a box with its own
            image also t(0,2) <= t(0,15)."""
import bounds
from setting import common, digest, graphs, here, hull, lv, move, pairs, record_box, slot, slots, to_record

KEY = (3, 77)
EXCHANGE = [0, 4, 15, 8, 1, 18, 13, 19, 3, 10, 9, 20, 14, 6, 12, 2, 17, 16, 5, 7, 11]
POLES = [(0, 2), (0, 15)]
FLOOR = 501000
LOW, HIGH = 950, 1120  # thousandths


def symmetry(d, s):
    """The exchange as a permutation of the slots. It preserves the whole situation."""
    assert sorted(EXCHANGE) == list(range(21)) and all(EXCHANGE[EXCHANGE[i]] == i for i in range(21))
    T, G, R, crossing = graphs(KEY)
    assert all({move(EXCHANGE, e) for e in A} == A for A in (T, G, R, set(POLES))) and move(EXCHANGE, POLES[0]) == POLES[1]
    assert {(move(EXCHANGE, e), move(EXCHANGE, f)) for e, f in crossing.items()} == set(crossing.items())
    q = [None] * 210
    for e, t in zip(pairs, s):
        q[t] = s[slot(*move(EXCHANGE, e))]
    assert q in d.perms and len(d.perms) == 2
    return q


def keeps_labels(d, q, b, tree, path):
    """No split on the way to an open box uses the symmetry q."""
    for bit in path:
        _, t, v, left, right = tree
        assert q[t] == t or any(b[k] != b[q[k]] for k in range(210))
        b, tree = d.child(b, t, 1 - int(bit), v), (left, right)[int(bit)]
    assert tree == ['O']


def with_sum(d, x, y, ordered=False):
    """Tightens a box with .950 <= t_x + t_y < 1.120, and with t_x <= t_y if ordered."""
    def close(b):
        if b is None:
            return None
        for _ in range(3):
            for u, v in ((x, y), (y, x)):
                b[u][0] = max(b[u][0], 1000 * LOW - b[v][1])
                b[u][1] = min(b[u][1], 1000 * HIGH - b[v][0])
            if ordered:
                b[x][1] = min(b[x][1], b[y][1])
                b[y][0] = max(b[y][0], b[x][0], 500 * LOW)
            if b[x][0] >= b[x][1] or b[y][0] >= b[y][1] or not d.refine(b):
                return None
        return b
    return close


def main():
    d, data = lv.domain(3), lv.load(here / 'row_3_77.xz')
    s = slots(to_record[KEY])
    x, y = (s[slot(*e)] for e in POLES)
    q = symmetry(d, s)
    R = graphs(KEY)[2]
    assert len(R) == 55 and R == common | {(0, 2)}
    jobs = []

    # Cover.
    root = record_box(KEY, bounds.boxes()[KEY][1])
    h, tree = data['cover']
    assert h == digest(root)
    opened = {}
    lv.visit(d, root, tree, jobs, opened=opened)
    assert len(opened) == 11
    for path in opened:
        keeps_labels(d, q, root, tree, path)

    # Lower bounds for the contacts.
    expected = {}
    for e in sorted(R - set(POLES)):
        t = s[slot(*e)]
        for path, b in sorted(opened.items()):
            if b[t][0] < FLOOR:
                c = [r.copy() for r in b]
                c[t][1] = min(c[t][1], FLOOR)
                if d.refine(c):
                    expected.setdefault(t, {})[path] = c
    assert sorted(t for t, _, _ in data['contacts']) == sorted(expected)
    for t, mode, trees in data['contacts']:
        if mode == 'pooled':
            b = hull(expected[t].values())
            lv.visit(d, b if d.refine(b) else None, trees, jobs)
        else:
            assert mode == 'each' and [p for p, _ in trees] == list(expected[t])
            for path, sub in trees:
                lv.visit(d, expected[t][path], sub, jobs)
    boxes = {}
    for path, b in sorted(opened.items()):
        for e in R - set(POLES):
            t = s[slot(*e)]
            b[t][0] = max(b[t][0], FLOOR)
        if d.refine(b):
            boxes[path] = b

    # The sum of the two products at the point 0. The priced function is +-(1000 (t_x + t_y) - bound).
    trees = iter(data['sum'])
    for path, b in boxes.items():
        for bound, sign in ((LOW, 1), (HIGH, -1)):
            def half(c, bound=bound, sign=sign):
                if c is None:
                    return None
                for u, v in ((x, y), (y, x)):
                    if sign > 0:
                        c[u][1] = min(c[u][1], 1000 * bound - c[v][0])
                    else:
                        c[u][0] = max(c[u][0], 1000 * bound - c[v][1])
                return c if d.refine(c) else None
            c = half([r.copy() for r in b])
            if c is None:
                continue
            p, h, sub = next(trees)
            assert (p, h) == (path, bound)
            price = [0] * 421
            price[x] = price[y] = 1000 * sign
            price[-1] = -sign * bound
            lv.visit(d, c, sub, jobs, price, half)
    assert next(trees, None) is None

    # Intersections with the images.
    image = [slot(*move(EXCHANGE, e)) for e in pairs]
    rows = [[b[t] for t in s] for b in boxes.values()]
    found, close = [], iter(data['close'])
    for a, A in enumerate(rows):
        for k, B in enumerate(rows):
            c = [[max(l, B[t][0]), min(h, B[t][1])] for (l, h), t in zip(A, image)]
            if any(l >= h for l, h in c):
                continue
            found.append((a, k))
            if a <= k:
                b = [None] * 210
                for t, r in zip(s, c):
                    b[t] = r
                for u, v in ((x, y), (y, x)):
                    b[u][0] = max(b[u][0], 1000 * LOW - b[v][1])
                    b[u][1] = min(b[u][1], 1000 * HIGH - b[v][0])
                assert d.refine(b)
                rule = with_sum(d, x, y, ordered=a == k)
                h, sub = next(close)
                if h != digest(b):
                    b = rule(b)
                assert h == digest(b)
                lv.visit(d, b, sub, jobs, close=rule)
    assert next(close, None) is None and set(found) == {(k, a) for a, k in found}
    assert [f for f in found if f[0] <= f[1]] == [(0, 3), (1, 2), (4, 4), (5, 9), (6, 8), (7, 10)]
    lv.check(jobs, 'the row 3/77 is impossible')


if __name__ == '__main__':
    main()
