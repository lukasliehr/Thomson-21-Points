"""Step 4.7. In 22 of the 55 rows two contacts cross, and the sum of their products is below .940.
Both products are at least .44, so both are below .5.

sums.xz has the entries [case, index, h, digest, tree]. In the refined box of the row let p be the retained and q the
other diagonal, with p >= q. The tree excludes p + q >= h/1000. The function h - 1000 (p + q), with a weight, is
added to the energy at every leaf. h is at most 940."""
import exclusions
from setting import digest, graphs, here, lv, record_box, slot, slots, to_record

# These five rows also have a crossing. The cells of part 6 cover them without the bound.
WITHOUT = {(3, 4), (8, 22), (8, 23), (8, 70), (8, 72)}


def half():
    """The rows for which both products at the crossing are below .5."""
    return [key for key in sorted(exclusions.remaining()) if graphs(key)[3] and key not in WITHOUT]


def main():
    jobs, boxes = [], exclusions.remaining()
    entries = lv.load(here / 'sums.xz')
    assert [(j, i) for j, i, *_ in entries] == half() and len(entries) == 22
    for j, i, h, code, tree in entries:
        key, d = (j, i), lv.domain(j)
        T, _, _, crossing = graphs(key)
        (e, f), = [(e, f) for e, f in crossing.items() if e in T]
        s = slots(to_record[key])
        p, q = s[slot(*e)], s[slot(*f)]
        assert type(h) is int and 880 < h <= 940

        def restrict(b, d=d, p=p, q=q, h=h):
            if b is None:
                return None
            b[p][0] = max(b[p][0], 500 * h)
            for t, u in ((p, q), (q, p)):
                b[t][0] = max(b[t][0], 1000 * h - b[u][1])
            return b if all(l < r for l, r in b) and d.refine(b) else None

        b = restrict(record_box(key, boxes[key][1]))
        assert b and digest(b) == code and min(b[p][0], b[q][0]) >= 440000
        price = [0] * 421
        price[p] = price[q] = -1000
        price[-1] = h
        lv.visit(d, b, tree, jobs, price, restrict)
    lv.check(jobs, 'both products at the crossing are below .5 in 22 rows')


if __name__ == '__main__':
    main()
