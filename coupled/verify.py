"""Decode interval trees and verify every leaf. No proposals are called."""

import os, sys, time, json, lzma, hashlib, math
from pathlib import Path
from fractions import Fraction
import multiprocessing as mp
import numpy as np

if __package__:
    from . import scalar
else:
    import scalar
import kernel, branches
from contacts import inputs, exact, digest

folder = Path(__file__).resolve().parent
tree = folder.parent
U = Fraction(1676416224, 10000000)


def begin():
    global data, active
    kernel.init()
    kernel.init_fine()
    scalar.init()
    data = inputs()
    active = json.loads((tree / "continuum/open_patterns.json").read_text())
    assert {k: len(v["changes"]) for k, v in active.items()} == {"3": 214, "7": 83, "8": 93}
    branches.domains = {j: r[0] for j, r in data.items()}


def start(j, i):
    d, b, keys = data[j]
    assert type(j) == type(i) == int and j in data
    rec = active[str(j)]
    assert d.row == rec["record"].encode() + b"\n" and 0 <= i < len(rec["changes"])
    s = rec["changes"][i]
    return d, s, exact(d, b, s)


def load(src):
    z = Path(src).read_bytes()
    print("Checking", Path(src).name, hashlib.sha256(z).hexdigest(), flush=True)
    obj = json.loads(lzma.decompress(z))
    assert type(obj) == list and obj
    return obj


def descend(d, b, node, jobs):
    assert isinstance(node, list) and node
    if b is None:
        assert node == ["E"]
        return
    if node[0] == "B":
        tag, t, v, left, right = node
        l, r = branches.children(d, b, t, v)
        descend(d, l, left, jobs)
        descend(d, r, right, jobs)
    elif node[0] == "Q":
        tag, depth, tol, x = node
        assert type(depth) == int and 3 <= depth <= 10
        assert type(tol) in (float, int) and 0 <= tol <= 0.01 and math.isfinite(tol)
        assert len(x) in (1391, 2417)
        jobs.append((d.j, b, depth, x, tol))
    else:
        branches.descend(d, b, node, jobs)


def one(job):
    j, b, arg, x, last = job
    start = time.process_time()
    d = branches.domains[j]
    if type(x) == list:
        s, a = scalar.verify(d, b, x, arg, last)
        assert math.isfinite(s)
        val = Fraction.from_float(s)
        kind = "angular" if len(x) == 2417 else "adaptive"
    else:
        z = d.score(b, x, arg, last)
        assert 0 < int(x[991]) <= 2**24
        val = Fraction(z, int(x[991]) * 2**28)
        kind = "fine" if last else "grid"
    return val, time.process_time() - start, kind


def verify(src=None):
    if src is None:
        src = folder / "proof.xz"
    seen = set()
    jobs = []
    ids = []
    t0 = time.monotonic()
    for j, i, S, graph, h, node in load(src):
        d, s, b = start(j, i)
        assert (j, i) not in seen and s == S
        assert d.row == graph.encode() + b"\n" and h == digest(data[j][1])
        seen.add((j, i))
        n = len(jobs)
        descend(d, b, node, jobs)
        assert len(jobs) > n
        ids.extend([(j, i)] * (len(jobs) - n))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        report = team.map(one, jobs, chunksize=1)
    from collections import Counter

    counts = Counter(r[-1] for r in report)
    for k, (s, t, a) in enumerate(report):
        assert s > 0, (ids[k], k, s)
    for j, i in sorted(seen):
        sub = [r for k, r in zip(ids, report) if k == (j, i)]
        print(
            "PASS",
            j,
            i,
            len(sub),
            "lower excess in trillionths",
            min(z for z, t, _ in sub) * 10**12 // 1,
        )
    print(
        "PASS", len(seen), "complete assignments,", len(jobs), "comparisons", sorted(counts.items())
    )
    print("CPU %.2f wall %.2f seconds" % (sum(t for s, t, _ in report), time.monotonic() - t0))
    return seen


if __name__ == "__main__":
    begin()
    verify(sys.argv[1] if len(sys.argv) > 1 else None)
