"""Price the sum of the two opposite spokes at 0 on the verified residual cover."""

from pathlib import Path
import json
import lzma
import multiprocessing as mp
import numpy as np
import os
import sys
import time
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from flux import sums
from core import tasks as ta
from kernel import slot

limits = [(950, 1), (1120, -1)]


def cut(d, b, t, u, h, direction):
    c = [r.copy() for r in b]
    for v, w in [(t, u), (u, t)]:
        if direction == 1:
            c[v][1] = min(c[v][1], 1000*h-c[w][0])
        else:
            c[v][0] = max(c[v][0], 1000*h-c[w][1])
    return c if all(lo < hi for lo, hi in c) and d.refine(c) else None


def records():
    doc = json.loads((here / "residual.json").read_text())
    for j, i, entries in doc:
        d = ta.data[j][0]
        p = ta.rec[j, i]["to_record"]
        t, u = slot(p[0], p[2]), slot(p[0], p[15])
        assert t in d.edges and u in d.edges and t != u
        for key, box in entries:
            b = [None] * 210
            for (x, y), interval in zip(ta.pairs, box, strict=True):
                b[slot(p[x], p[y])] = interval
            for h, direction in limits:
                c = cut(d, b, t, u, h, direction)
                if c:
                    yield (j, i, key, h), (j, t, u, h, direction), c


def descend(param, b, node, checks):
    j, t, u, h, direction = param
    d = ta.data[j][0]
    if b is None:
        assert node == ["E"]
        return
    if node[0] == "B":
        _, pos, split, left, right = node
        assert type(pos) == type(split) == int and 0 <= pos < 210
        assert b[pos][0] < split < b[pos][1]
        for side, subtree in [(1, left), (0, right)]:
            c = [z.copy() for z in b]
            c[pos][side] = split
            child = cut(d, c, t, u, h, direction)
            descend(param, child, subtree, checks)
    else:
        tag, cap, w, x = node
        assert tag in ["L", "H"] and type(cap) == int and 0 <= cap <= 4000
        assert type(w) == int and 0 <= w and w*max(1000, h) <= 2**24
        assert len(x) == 1391 and all(type(v) == int and abs(v) <= 2**24 for v in x)
        assert x[991] > 0
        checks.append((param, b, node))


def verify_one(item):
    (j, t, u, h, direction), b, (tag, cap, w, x) = item
    high = tag == "H"
    vec = np.zeros(211, dtype="<i4")
    vec[t] = vec[u] = 1000 * direction * w
    vec[-1] = -h * direction * w
    lib = sums.kernel.fine if high else sums.kernel.lib
    lib.price(vec.ctypes.data)
    z = ta.data[j][0].score(b, np.asarray(x, dtype="<i4"), cap, high)
    assert z > 0
    return Fraction(z, x[991]*2**28)


def check():
    t0 = time.monotonic()
    sums.init()
    doc = json.loads(lzma.decompress((here / "polar.xz").read_bytes()))
    checks = []
    for (key, param, c), (tag, node) in zip(records(), doc, strict=True):
        assert tuple(tag) == key
        descend(param, c, node, checks)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        report = team.map(verify_one, checks, chunksize=1)
    for h, s in limits:
        values = [v for v, (p, b, node) in zip(report, checks, strict=True) if p[3] == h]
        print("PASS", h, "direction", s, "roots", sum(k[3] == h for k, _ in doc),
              "checks", len(values), "minimum excess in trillionths", min(values)*10**12//1)
    print("PASS", len(report), "strict comparisons, wall %.2f seconds" % (time.monotonic()-t0))
    print("PASS .950 <= t(0,2) + t(0,15) < 1.120")


if __name__ == "__main__":
    check()
