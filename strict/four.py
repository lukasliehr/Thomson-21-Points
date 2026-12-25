from pathlib import Path
import numpy as np
import sys

if __package__:
    from . import focus, radial
else:
    import focus, radial
from core.states import ta, slot
import kernel
from collections import Counter

sources = (18, 4, 3, 9)
targets = (8, 10, 11, 19)


def groups():
    keys = sorted(focus.live)
    boxes = focus.st.original()
    for j in [3, 7, 8]:
        d = ta.data[j][0]
        cols = {}
        for u, i in keys:
            if u != j:
                continue
            p = ta.rec[j, i]["to_record"]
            for a, x in enumerate(sources):
                w = [slot(p[x], p[targets[(a + r) % 4]]) for r in (0, 2, 1, 3)] + [
                    slot(p[sources[(a + r) % 4]], p[targets[a]]) for r in (2, 1, 3)
                ]
                sigs = {}
                for k, perm in enumerate(d.perms):
                    h = [perm[q] for q in w]
                    sigs.setdefault(tuple(h[:1] + sorted([h[1], h[4]]) + sorted(h[2:4] + h[5:])), k)
                cols[i, a] = sigs
        while cols:
            votes = Counter(t for z in cols.values() for t in z)
            sig = min(votes, key=lambda t: (-votes[t], t))
            items = []
            for key in sorted(cols):
                if sig not in cols[key]:
                    continue
                g = d.perms[cols.pop(key)[sig]]
                b = boxes[j, key[0]]
                z = [None] * 210
                for t, v in enumerate(b):
                    z[g[t]] = v
                items.append((key, z))
            c = ta.hull(d, items)
            a, r, s, x, y, u, v = sig
            assert (
                c[a][0] >= 440000
                and max(c[r][1], c[s][1]) <= -300000
                and max(c[t][1] for t in (x, y, u, v)) <= 388000
            )
            yield j, sig, c, len(items)


def polynomial(sig, margin=100):
    z, r, s, x, y, u, v = sig
    out = np.zeros(421, "i8")
    out[z] = 4650 * 6
    for t in (x, y, u, v):
        out[t] = -1164 * 3
        out[t + 210] = -1689 * 2
    for t in (r, s):
        out[t] = -520 * 3
        out[t + 210] = -184 * 2
    out[420] = -6 * (1400 + margin + 547 * 2 + 464) - 4 * 1689 - 2 * 184
    return out


def compare(d, b, u, w, pr, high=False):
    a = pr * w
    if w < 1 or max(abs(a)) > 2**24:
        return -(10**30)
    q = np.array(a, "i4")
    (kernel.fine if high else kernel.lib).price(q.ctypes.data)
    return d.score(b, np.array(u, "i4"), 87, high)


import json, lzma
from contacts import digest
from fractions import Fraction as Q
from math import comb
from flint import fmpq as B, fmpq_poly

here = Path(__file__).resolve().parent


def positive(p, lo, hi, N=64):
    m = p.degree()
    for i in range(N):
        a = lo + (hi - lo) * i / N
        q = p(fmpq_poly([a, (hi - lo) / N]))
        assert all(
            sum(q[k] * comb(j, k) / comb(m, k) for k in range(j + 1)) > 0 for j in range(m + 1)
        )


def constants():
    X = fmpq_poly([0, 1])
    g = (4650 * X - 1400) / 1000
    positive(1 - g**2 * (2 - 2 * X) ** 3, B(44, 100), B(7915, 10000))
    for f, hi in [([547, 1164, 1689], 388), ([464, 520, 184], -300)]:
        p = fmpq_poly(f) / 1000
        positive(p, B(-1), B(hi, 1000))
        positive(4 * p**2 * (2 - 2 * X) ** 3 - (3 + X) ** 2, B(-1), B(hi, 1000))
    print("PASS exact univariate force comparisons")


def collect(k, path=""):
    p = here / "build/q100" / str(k) / ("r" + path)
    node = json.loads(p.read_text())
    if node[0] == "B":
        node.extend([collect(k, path + s) for s in "01"])
    return node


def pack():
    data = [[j, s, digest(b), collect(k)] for k, (j, s, b, n) in enumerate(groups())]
    (here / "four.xz").write_bytes(lzma.compress(json.dumps(data, separators=(",", ":")).encode()))


def walk(d, b, node, p):
    if b is None:
        assert node == ["E"]
        return []
    if node[0] == "B":
        _, k, v, L, R = node
        assert type(k) == type(v) == int and 0 <= k < 210 and b[k][0] < v < b[k][1]
        return walk(d, d.child(b, k, 1, v), L, p) + walk(d, d.child(b, k, 0, v), R, p)
    tag, w, u = node
    assert tag in ["L", "H"] and type(w) is int and 0 < w <= 2**24
    assert len(u) == 1391 and u[991] > 0 and all(type(q) is int and abs(q) <= 2**24 for q in u)
    s = compare(d, b, u, w, p, tag == "H")
    assert s > 0, (d.j, w, s)
    return [Q(s, 2**28 * w * 6000)]


def replay():
    constants()
    radial.init()
    blocks = json.loads(lzma.decompress((here / "four.xz").read_bytes()))
    vals = []
    tot = 0
    for (j, s, b, n), (i, t, h, node) in zip(groups(), blocks, strict=True):
        assert j == i and list(s) == t and h == digest(b) and len(set(s)) == 7
        out = walk(ta.data[j][0], b, node, polynomial(s))
        print("PASS", j, s, n, len(out), min(out) * 10**6 // 1)
        vals.extend(out)
        tot += n
    assert tot == 4 * len(focus.live)
    print(
        "PASS gap above .100",
        tot,
        "anchor tests,",
        len(vals),
        "comparisons, minimum in millionths",
        min(vals) * 10**6 // 1,
    )


if __name__ == "__main__":
    if "--pack" in sys.argv:
        pack()
    replay()
