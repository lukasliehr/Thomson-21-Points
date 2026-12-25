"""Statement (I1): rows.json contains exactly the refined boxes of the 55 rows that part 4 leaves.

    python3 rows.py            compares, --write writes the file

Each row has the fields case, index, contacts (six symbols for the pairs 1-5, 0-2, 7-16, 11-17, 16-20, 17-19), half (true
if both products at its crossing are below .5, step 4.7) and intervals (in millionths, pairs in lexicographic order)."""
import json
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here.parent / 'part4_boxes'), str(here.parent / 'kernels')]
import crossing_sums
import exclusions
import leaves as lv
from setting import group, labels


def main():
    half = set(crossing_sums.half())
    rows = [dict(case=j, index=i, contacts=w, half=(j, i) in half, intervals=b)
            for (j, i), (w, b) in sorted(exclusions.remaining().items())]
    assert len(rows) == 55 and len(half) == 22
    lv.stored(here / 'rows.json', dict(diagonals=labels.diagonals, relabellings=group, rows=rows))
    envelope = json.loads((here / 'envelope.json').read_text())
    assert sorted(envelope['permutations']) == group
    print('PASS rows.json contains the 55 refined boxes of part 4')


if __name__ == '__main__':
    main()
