"""Verify every terminal and all missing-edge events of the 52-edge graph."""

from collections import Counter
import json
import lzma
import multiprocessing as mp
import os
import time
import numpy as np
from hull import collect, tasks, here, geometry, domain, clipped, weighted
import kernel
import kernels


def visit(d, b, node, checks, slope=None):
    assert isinstance(node, list) and node
    if b is None:
        assert node == ["E"]
        return
    if node[0] == "B":
        _, t, v, left, right = node
        assert type(t) == type(v) == int and 0 <= t < 210 and b[t][0] < v < b[t][1]
        visit(d, d.child(b, t, 1, v), left, checks, slope)
        visit(d, d.child(b, t, 0, v), right, checks, slope)
        return
    tag, cap, price, x = node
    assert tag in ["L", "H"] and type(cap) == int and 0 <= cap <= 4000
    assert type(price) == int and 0 <= price <= 2**24
    assert price == 0 or slope is not None
    assert len(x) == 1391 and all(type(t) == int and abs(t) <= 2**24 for t in x)
    assert x[991] > 0
    checks.append((d.j, b, slope or (0, 1, 0), node))


def run(job):
    j, b, params, node = job
    tag, cap, price, x = node
    fine = tag == "H"
    lib = kernel.fine if fine else kernel.lib
    lib.price(*params, price)
    t0 = time.process_time()
    z = tasks.data[j][0].score(b, np.asarray(x, dtype="<i4"), cap, fine)
    assert z > 0, (tag, cap, j, params, price, z)
    return z * 10**12 // (x[991] * 2**28), time.process_time()-t0


def load():
    items = json.loads(lzma.decompress((here / "cover.xz").read_bytes()))
    tables = {"single": {}, "sums": {}, "narrow": {}, "double": {}}
    for kind, k, obj in items:
        assert all(type(z) == int for z in k)
        key = tuple(k)
        assert key not in tables[kind]
        tables[kind][key] = obj
    return tables


def check():
    t0 = time.monotonic()
    geometry()
    events, needs = collect()
    proof = load()
    singles = {k for k in events if len(k) == 3}
    assert set(proof["single"]).isdisjoint(proof["sums"])
    assert singles == set(proof["single"]) | set(proof["sums"])
    assert proof["narrow"].keys() <= proof["sums"].keys()
    impossible = set(proof["single"]) | set(proof["narrow"])
    # A two-spoke group is needed if even one of its rows can get past
    # both single-spoke tests. Its proof accepts all grouped rows.
    required = {key for key, masks in needs.items() if key[0] == 0 and
                any(not set(M).intersection(impossible) for M in masks)}
    assert required == set(proof["double"])
    checks = []
    counts = Counter()
    for kind, rows in proof.items():
        for key, witness in sorted(rows.items()):
            d = tasks.data[key[1]][0]
            b = domain(key, events[key])
            start = len(checks)
            if kind == "sums":
                assert len(witness) == 2
                for a, subtree in enumerate(witness):
                    c, slope = weighted(key, b, a)
                    visit(d, c, subtree, checks, slope)
            else:
                if kind in ["narrow", "double"]:
                    b = clipped(key, b)
                visit(d, b, witness, checks)
            counts[kind] += len(checks) - start
        print("Coverage", kind, len(rows), "groups,", counts[kind], "comparisons")
    print("Transported singles", sum(len(events[k]) for k in singles),
          "two-spoke groups before the single tests", sum(k[0] == 0 for k in needs))
    print("Spoke slots after the single tests", sorted(k[1:] for k in singles - impossible if k[0] == 0))
    kernels.initialize()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        report = team.map(run, checks, chunksize=1)
    print("PASS", len(report), "strict comparisons, minimum excess in trillionths",
          min(v for v, _ in report))
    print("CPU %.2f wall %.2f seconds" % (sum(t for _, t in report), time.monotonic()-t0))
    return impossible


if __name__ == "__main__":
    check()
