"""Verify complete signed trees using the strengthened mandatory intervals."""

from pathlib import Path
import sys, os, time, json, lzma
from collections import Counter
import multiprocessing as mp

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import states as st
from core.states import proof, ta
from contacts import digest


def collect(folder, prefix=""):
    node = json.loads((folder / ("r" + prefix)).read_text())
    if node[0] == "B":
        assert len(node) == 3
        node.extend([collect(folder, prefix + s) for s in "01"])
    return node


def pack(keys):
    roots = st.original()
    data = []
    for j, i in sorted(keys):
        d = ta.data[j][0]
        b = roots[j, i]
        source = (
            "return"
            if (j, i) in {(7, 57), (8, 70), (3, 155), (8, 71), (8, 72), (8, 23), (3, 77)}
            else "direct"
        )
        node = collect(here / "build" / source / f"{j}.{i}")
        data.append([j, i, d.row.decode().rstrip(), digest(b), node])
    (here / "build" / "complete.xz").write_bytes(
        lzma.compress(json.dumps(data, separators=(",", ":")).encode(), preset=2)
    )


def verify():
    proof.begin()
    roots = st.original()
    seen = set()
    jobs = []
    ids = []
    t0 = time.monotonic()
    for j, i, row, h, node in proof.load(here / "excluded.xz"):
        assert type(j) == type(i) == int and (j, i) in roots and (j, i) not in seen
        d = proof.data[j][0]
        b = roots[j, i]
        assert d.row == row.encode() + b"\n" and digest(b) == h
        assert d.refine([v.copy() for v in b])
        seen.add((j, i))
        n = len(jobs)
        proof.descend(d, b, node, jobs)
        assert len(jobs) > n
        ids.extend([(j, i)] * (len(jobs) - n))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as pool:
        report = pool.map(proof.one, jobs, chunksize=1)
    for k, (v, t, m) in enumerate(report):
        assert v > 0, (ids[k], k, m, v)
    for k in sorted(seen):
        rows = [p for p, id0 in zip(report, ids, strict=True) if id0 == k]
        print(
            "PASS",
            k,
            "leaves",
            len(rows),
            "minimum excess in trillionths",
            min(row[0] * 10**12 // 1 for row in rows),
        )
    print(
        "PASS",
        len(jobs),
        "leaf comparisons",
        sorted(Counter(p[-1] for p in report).items()),
        "CPU %.2f wall %.2f" % (sum(p[1] for p in report), time.monotonic() - t0),
    )
    return seen


if __name__ == "__main__":
    if "--pack" in sys.argv:
        pack([tuple(map(int, f.split("."))) for f in sys.argv[2:]])
    else:
        verify()
