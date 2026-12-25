"""Steps 4.5 and 4.6. Eight of the 63 rows are impossible, 55 are left.

exclusions.xz has the entries [case, index, digest, tree] for 3/40, 3/123, 3/155, 7/2, 7/17, 7/57 and 8/71. The
tree excludes the refined box in the labels of the record. The row 3/77 needs four stages, see row_3_77.py."""
import sys

import bounds
import row_3_77
from setting import digest, here, lv, record_box

ROWS = [(3, 40), (3, 77), (3, 123), (3, 155), (7, 2), (7, 17), (7, 57), (8, 71)]


def remaining():
    return {key: row for key, row in bounds.boxes().items() if key not in ROWS}


def main():
    boxes, jobs = bounds.boxes(), []
    entries = lv.load(here / 'exclusions.xz')
    assert [(j, i) for j, i, _, _ in entries] == [key for key in ROWS if key != (3, 77)]
    only = [tuple(map(int, a.split('/'))) for a in sys.argv[1:]]
    for j, i, h, tree in entries:
        if only and (j, i) not in only:
            continue
        b = record_box((j, i), boxes[j, i][1])
        assert digest(b) == h
        lv.visit(lv.domain(j), b, tree, jobs)
    if jobs:
        lv.check(jobs, 'rows ' + ' '.join('%d/%d' % key for key in ROWS if key != (3, 77) and (not only or key in only)) + ' are impossible')
    if not only or (3, 77) in only:
        row_3_77.main()
    if not only:
        assert len(remaining()) == 55
        print('PASS 55 rows are left')


if __name__ == '__main__':
    main()
