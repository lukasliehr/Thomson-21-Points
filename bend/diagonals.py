from pathlib import Path
import sys

wd = Path(__file__).resolve().parent
repo = wd.parent
sys.path.insert(0, str(repo))
from strict import focus, radial
from core.states import slot, ta
import kernel, numpy as np
from switches import graphs


def singlekeys():
    return [k for k in sorted(focus.live) if len(graphs(ta.rec[k])[3]) == 2]


def quad(j, i):
    T, G, R, m = graphs(ta.rec[j, i])
    p = ta.rec[j, i]["to_record"]
    assert len(m) == 2
    (e,) = [e for e in m if e in T]
    x = slot(p[e[0]], p[e[1]])
    v = slot(p[m[e][0]], p[m[e][1]])
    d = ta.data[j][0]
    _, q, rim = d.hinges[d.edges.index(x)]
    assert v == q
    return x, v, rim


def coeffs(j, i, mode, h):
    p, q, rim = quad(j, i)
    c = np.zeros(421, "i8")
    if mode == "sum":
        c[p] = c[q] = -1000
        c[-1] = h
        N = 1000
    elif mode == "sq":
        # h/1000 - sum(t-.44)^2, denominator 7500*2
        for t in rim:
            c[t] = 13200
            c[t + 210] = -10000
        c[-1] = 15 * h - 4 * (2904 + 5000)
        N = 15000
    elif mode == "gap":
        c[p] = -1000
        c[q] = 1000
        c[-1] = h
        N = 1000
    else:
        raise ValueError
    return c, N


def restrict(j, i, b, mode, h):
    p, q, rim = quad(j, i)
    c = [z.copy() for z in b]
    d = ta.data[j][0]
    if mode == "sum":
        c[p][0] = max(c[p][0], h * 500)
        for t, u in [(p, q), (q, p)]:
            c[t][0] = max(c[t][0], 1000 * h - c[u][1])
    if mode == "gap":
        c[p][0] = max(c[p][0], c[q][0] + 1000 * h)
        c[q][1] = min(c[q][1], c[p][1] - 1000 * h)
    return c if all(l < r for l, r in c) and d.refine(c) else None


import json, lzma, time, os, multiprocessing as mp
from contacts import digest
from fractions import Fraction as Q
from collections import Counter

if not __debug__:
    raise SystemExit("Enable assertions")


def test_constants():
    P = Q(".72")
    x = Q(".307")
    b = Q(".7915")
    assert P * (P + (1 - P) * x) ** 2 > b**2 * (P + (1 - P) * x * x)
    assert (1 - x * x) / (1 + x * x) > Q(".827")
    assert Q(".56") * Q(".827") > Q(".463") and Q(".827") ** 2 > Q(".683")
    print("PASS crossing offset and rim moment constants")


def collect(k, path=""):
    f = wd / "build/diag" / (".".join(map(str, k))) / ("r" + path)
    n = json.loads(f.read_text())
    if n[0] == "B":
        n.extend(collect(k, path + s) for s in "01")
    return n


def keys():
    return [k for k in singlekeys() if k not in [(3, 4), (7, 2)]]


def pack(file, levels):
    blocks = []
    roots = focus.st.original()
    for j, i in keys():
        for h in levels:
            try:
                node = collect((j, i, "sum", h))
            except FileNotFoundError:
                continue
            break
        else:
            raise ValueError((j, i))
        b = restrict(j, i, roots[j, i], "sum", h)
        blocks.append([j, i, h, digest(b), node])
    file.write_bytes(lzma.compress(json.dumps(blocks, separators=(",", ":")).encode(), preset=2))


def walk(j, i, b, n, h, pool):
    if b is None:
        assert n == ["E"]
        return
    if n[0] == "B":
        d = ta.data[j][0]
        _, t, q, L, R = n
        assert type(t) == type(q) == int and 0 <= t < 210 and b[t][0] < q < b[t][1]
        for c, sub in enumerate([L, R]):
            side = d.child(b, t, 1 - c, q)
            if side:
                side = restrict(j, i, side, "sum", h)
            walk(j, i, side, sub, h, pool)
        return
    tag, w, u = n
    assert tag in ["L", "H"] and type(w) is int and 0 < w <= 2**24
    assert len(u) == 1391 and u[991] > 0 and all(type(z) is int and abs(z) <= 2**24 for z in u)
    pool.append((j, i, h, b, w, u, tag))


def check(item):
    j, i, h, b, w, u, tag = item
    p, N = coeffs(j, i, "sum", h)
    assert N == 1000 and max(abs(p * w)) <= 2**24
    z = np.array(p * w, "i4")
    high = tag == "H"
    (kernel.fine if high else kernel.lib).price(z.ctypes.data)
    s = ta.data[j][0].score(b, np.array(u, "i4"), 87, high)
    assert s > 0
    return Q(s, 2**28 * w * 1000)


def verify(file):
    start = time.monotonic()
    test_constants()
    radial.init()
    roots = focus.st.original()
    blocks = json.loads(lzma.decompress(file.read_bytes()))
    pool = []
    levels = {}
    for (j, i), (a, c, h, code, n) in zip(keys(), blocks, strict=True):
        assert (j, i) == (a, c) and type(h) is int and 880 < h <= 940
        b = restrict(j, i, roots[j, i], "sum", h)
        assert b and digest(b) == code
        p, q, rim = quad(j, i)
        assert min(b[t][0] for t in [p, q, *rim]) >= 440000 and len(set([p, q, *rim])) == 6
        levels[j, i] = h
        walk(j, i, b, n, h, pool)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 7))) as team:
        rep = team.map(check, pool, chunksize=1)
    print("PASS sum bounds on crossing diagonals", sorted(Counter(levels.values()).items()))
    print(
        "PASS",
        len(pool),
        "positive comparisons, minimum contradiction in trillionths",
        min(rep) * 10**12 // 1,
        "time",
        round(time.monotonic() - start, 2),
    )
    return levels


if __name__ == "__main__":
    file = wd / "sum.xz"
    if "--pack" in sys.argv:
        pack(file, list(map(int, sys.argv[2:])))
    s = verify(file)
    text = json.dumps([[j, i, h] for (j, i), h in sorted(s.items())], separators=(",", ":")) + "\n"
    dest = wd / "sum.json"
    if "--pack" in sys.argv:
        dest.write_text(text)
    else:
        assert text == dest.read_text()
