"""Steps 3.5 to 3.7. 327 of the 390 contact assignments are impossible.

excluded3.xz, excluded7.xz and excluded8.xz have one entry [index, digest, tree] for each impossible assignment
of the completions 3, 7 and 8. The index is the position in assignments.json, the digest belongs to the box
assignments.exact, and the tree excludes this box."""
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / 'kernels')]
import assignments
import leaves as lv


def excluded():
    return {(j, i): tree for j in (3, 7, 8) for i, _, tree in lv.load(here / f'excluded{j}.xz')}


def main():
    rows, jobs, done = assignments.listed(), [], set()
    for j in (3, 7, 8):
        for i, digest, tree in lv.load(here / f'excluded{j}.xz'):
            _, b = rows[j, i]
            assert (j, i) not in done and digest == lv.digest(b)
            done.add((j, i))
            lv.visit(lv.domain(j), b, tree, jobs)
    assert len(rows) == 390 and len(done) == 327
    lv.check(jobs, '327 of 390 contact assignments are impossible, 63 are left')


if __name__ == '__main__':
    main()
