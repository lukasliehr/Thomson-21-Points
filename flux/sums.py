from pathlib import Path
import sys, ctypes as ct, json, itertools

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import tasks as ta
from kernel import slot, pairs
import kernel
import numpy as np
from collections import Counter
import lzma
from contacts import digest

primary = [(0, 4), (9, 2), (20, 17)]


def images(key, P=primary):
    r = ta.rec[key]
    D = r["to_record"]
    b = r["intervals"]
    results = []
    for k, g in enumerate(ta.groups):
        if not all(
            b[slot(g[a], g[z])][1] <= (440000 if a == 0 and z == 2 else 20000)
            for a, _ in P
            for i, z in P
            if a != i
        ):
            continue
        w = [slot(D[g[i]], D[g[j]]) for i, j in P]
        results.append((k, w))
    return results


def options(key):
    d = ta.data[key[0]][0]
    out = {}
    for k, w in images(key):
        for u, B in enumerate(d.perms):
            slots = [B[e] for e in w]
            sig = tuple(sorted(slots[:2]) + [slots[2]])
            out.setdefault(sig, (k, u))
    return out


def cover(j, method="all"):
    keys = [key for key in ta.rec if key[0] == j]
    cols = {k: options(k) for k in keys}
    assert all(cols.values())
    result = {}
    if method == "all":
        while cols:
            h = Counter(s for z in cols.values() for s in z)
            s = min(h, key=lambda k: (-h[k], k))
            cand = sorted(k for k in cols if s in cols[k])
            result[s] = [(k[1], *cols.pop(k)[s]) for k in cand]
    return result


def gather(j, choices, which="joint"):
    d = ta.data[j][0]
    out = []
    for i, m, k in choices:
        r = ta.rec[j, i]
        P = r["to_record"]
        g = d.perms[k]
        b = r["intervals"] if which == "joint" else which[j, i]
        z = [None] * 210
        for e, h in zip(pairs, b):
            z[g[slot(P[e[0]], P[e[1]])]] = h.copy()
        out.append((z,))
    return ta.hull(d, out)


def price(sig, bnd=1650):
    p = np.zeros(211, dtype=np.int32)
    p[list(sig)] = [1000, 1000, 750]
    p[210] = -bnd
    return p


def init():
    base = kernel.here

    class Resolve:
        def __truediv__(self, v):
            return (here if str(v).endswith(".so") else base) / v

    kernel.here = Resolve()
    try:
        kernel.init()
        kernel.init_fine()
    finally:
        kernel.here = base
    for lib in [kernel.lib, kernel.fine]:
        lib.price.argtypes = [ct.c_void_p]
        lib.price.restype = None


def test(j, b, sig, bnd, z, cap, w, high):
    assert type(w) == int and 0 < w <= 2**24 and 0 < bnd <= 2000
    p = price(sig, bnd).astype("i8") * w
    assert 0 <= w and np.max(np.abs(p)) <= 2**24
    q = np.array(p, "i4")
    (kernel.fine if high else kernel.lib).price(q.ctypes.data)
    return ta.data[j][0].score(b, z, cap, high)


def selections():
    for j in [3, 7, 8]:
        for sig, q in sorted(cover(j).items()):
            b = gather(j, q)
            assert b and all(t in ta.data[j][0].edges and b[t][0] >= 440000 for t in sig)
            yield j, sig, q, b


def pack():
    rows = []
    for j, sig, q, b in selections():
        file = here / "build" / ("sum-%d-%d-%d-%d-1650.json" % (j, *sig))
        w, z = json.loads(file.read_text())
        rows.append([j, sig, digest(b), w, z])
    (here / "sum.xz").write_bytes(lzma.compress(json.dumps(rows, separators=(",", ":")).encode()))


def verify():
    init()
    rows = json.loads(lzma.decompress((here / "sum.xz").read_bytes()))
    placements = {}
    for (j, sig, q, b), (j0, L, h, w, z) in zip(selections(), rows, strict=True):
        assert j == j0 and list(sig) == L and digest(b) == h
        assert len(z) == 1391 and all(type(v) is int and abs(v) <= 2**24 for v in z) and z[991] > 0
        u = np.array(z, "<i4")
        v = test(j, b, sig, 1650, u, 85, w, False)
        if v <= 0:
            v = test(j, b, sig, 1650, u, 85, w, True)
        assert v > 0
        for i, k, g in q:
            assert (j, i) not in placements
            placements[j, i] = k
        print("PASS", j, sig, len(q), "rows, excess in trillionths", v * 10**12 // (z[991] * 2**28))
    assert set(placements) == set(ta.rec) and len(placements) == 63
    print("PASS four bounds for the three chosen products on all 63 rows")
    return placements


if __name__ == "__main__":
    if "--pack" in sys.argv:
        pack()
    verify()
