"""Turn even non-excluding signed trees into a bound on the global minimum."""

from fractions import Fraction
from pathlib import Path
import os, json, lzma, time
import multiprocessing as mp
import kernel, branches
from contacts import inputs, exact, here

U = Fraction(1676416224, 10**7)


def down(q):
    # A strict decimal lower bound, including when q lies exactly on the grid.
    n = (q.numerator * 10**10 - 1) // q.denominator
    return f"{n // 10**10}.{n % 10**10:010d}"


def assess(job):
    j, index, branch = job
    pos = branch[3]
    assert len(pos) == 1391 and 0 < int(pos[991]) <= 2**24
    # Here a nonpositive energy difference is still useful. It cannot
    # discharge an exclusion, so read the signed score from the kernel.
    family, box, cap, vector, high = branch
    assert family == j
    start = time.process_time()
    z = branches.domains[j].score(box, vector, cap, high)
    cpu = time.process_time() - start
    # Returned score is on 2^52 times the energy gap scaled by x[991]/2^24.
    return j, index, U + Fraction(z, int(pos[991]) * 2**28), cpu


def verify(src):
    kernel.init()
    kernel.init_fine()
    data = inputs()
    branches.domains = {j: r[0] for j, r in data.items()}
    active = json.loads((here / "open_patterns.json").read_text())
    obj = json.loads(lzma.decompress(Path(src).read_bytes()))
    assert set(obj) == set(active) == {"3", "7", "8"}
    jobs = []
    start = time.monotonic()
    for j, (d, b, keys) in data.items():
        cert = obj[str(j)]
        group = active[str(j)]
        assert group["record"].encode() + b"\n" == d.row
        for index, (item, S) in enumerate(zip(cert, group["changes"], strict=True)):
            row, node = item
            assert row == S
            leaves = []
            branches.descend(d, exact(d, b, S), node, leaves)
            assert leaves
            jobs.extend((j, index, leaf) for leaf in leaves)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        report = team.map(assess, sorted(jobs, key=lambda p: not p[2][-1]), chunksize=1)
    bounds = {}
    for j in data:
        rows = [(q, i) for k, i, q, t in report if k == j]
        lo, index = min(rows)
        n = len(active[str(j)]["changes"])
        assert {i for q, i in rows} == set(range(n))
        print(
            "Case",
            j,
            "representatives",
            n,
            "leaves",
            len(rows),
            "strict lower",
            down(lo),
            "weakest index",
            index,
        )
        bounds[j] = [down(min(q for q, k in rows if k == i)) for i in range(n)]
    ell = min(q for j, i, q, t in report)
    print("PASS", len(jobs), "signed comparisons. Minimum strictly above", down(ell))
    print(
        "CPU %.2f wall %.2f seconds" % (sum(t for j, i, q, t in report), time.monotonic() - start)
    )
    return bounds


if __name__ == "__main__":
    import sys

    text = json.dumps(verify(here / "lower.xz"), separators=(",", ":")) + "\n"
    f = here / "energy.json"
    if "--save" in sys.argv:
        f.write_text(text)
    else:
        assert f.read_text() == text
