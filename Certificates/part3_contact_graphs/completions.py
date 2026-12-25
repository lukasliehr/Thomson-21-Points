"""Step 3.3. Of the 25 completions only the cases 3, 7 and 8 are possible, and for a minimizer with such a
completion all products lie in the box of boxes.json, in every labelling.

completions.xz has one entry for each completion: its record, the digest of its first box, a list of batches of
cuts and a tree. A cut [t, side, v, tree] shows that no minimizer has t < v (side 1) or t >= v (side 0). This
holds in every labelling, so the opposite inequality holds for all images of the pair t under the symmetries of
the triangulation. All cuts of a batch start from the same box. The tree, if there is one, excludes what is left."""
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'kernels'))
import leaves as lv


def main():
    jobs, boxes = [], {}
    data = lv.load(here / 'completions.xz')
    assert len(data) == 25
    for j, (record, digest, batches, tree) in enumerate(data):
        d = lv.domain(j)
        b = d.root
        assert record == d.record and digest == lv.digest(b)
        for batch in batches:
            new = [q.copy() for q in b]
            for t, side, v, sub in batch:
                lv.visit(d, d.child(b, t, side, v), sub, jobs)
                for i in d.orbits[t]:
                    new[i][1 - side] = (max if side else min)(new[i][1 - side], v)
            assert d.refine(new)
            b = new
        if tree is None:
            boxes[j] = b
        else:
            lv.visit(d, b, tree, jobs)
    assert sorted(boxes) == [3, 7, 8]
    lv.check(jobs, '22 of 25 completions are impossible')
    lv.stored(here / 'boxes.json', boxes)


if __name__ == '__main__':
    main()
