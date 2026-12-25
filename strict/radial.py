from pathlib import Path
import sys, json, time, lzma, os, ctypes as ct
from fractions import Fraction as Q
import numpy as np
import multiprocessing as mp

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import states as st
from core.states import slot, pairs, ta
import kernel
from contacts import digest
from gate.screen import tables
from functools import lru_cache

live = json.loads((tree / "flux/live.json").read_text())
keys = [(int(j), i) for j, r in live["surviving_indices"].items() for i in r]


def init():
    base = kernel.here

    class Resolve:
        def __truediv__(self, v):
            return (
                here / "build" / ("regular.so" if str(v).endswith("strict.so") else "fine.so")
                if str(v).endswith(".so")
                else base / v
            )

    kernel.here = Resolve()
    try:
        kernel.init()
        kernel.init_fine()
    finally:
        kernel.here = base
    for lib in [kernel.lib, kernel.fine]:
        lib.price.argtypes = [ct.c_void_p]
        lib.price.restype = None


@lru_cache(maxsize=None)
def centers(j, i):
    c = tables()[0]
    p = ta.rec[j, i]["to_record"]
    z = [None] * 210
    for (a, b), v in zip(pairs, c, strict=True):
        z[slot(p[a], p[b])] = v
    return tuple(z)


def weights(j, i, w, rho):
    assert type(w) is int and 0 < w <= 2**24 and type(rho) is int and 0 < rho <= 20000
    N = 10**12
    c = centers(j, i)
    # P1 and P2 coefficients are floored. Charge the full unit for each
    # nonintegral rounding against the constant since |P_l| <= 1.
    l = [2 * w * v // N for v in c]
    q = -2 * w // 3
    a = w * ((rho - 70000) * N * N - 1000 * sum(v * v for v in c)) // (1000 * N * N)
    a -= sum((2 * w * v) % N != 0 for v in c) + 210 * ((2 * w) % 3 != 0)
    return l + [q] * 210 + [a]


def check(j, i, b, z, tag, cap, w, rho):
    assert type(cap) == int and 0 <= cap <= 4000 and tag in ["L", "H"]
    assert len(z) == 1391 and z[991] > 0 and all(type(v) is int and abs(v) <= 2**24 for v in z)
    pr = weights(j, i, w, rho)
    assert max(map(abs, pr)) <= 2**24
    q = np.array(pr, "i4")
    high = tag == "H"
    (kernel.fine if high else kernel.lib).price(q.ctypes.data)
    return ta.data[j][0].score(b, np.array(z, "i4"), cap, high)


def walk(j, i, b, node, out):
    d = ta.data[j][0]
    if b is None:
        assert node == ["E"]
        return
    if node[0] == "B":
        _, t, q, L, R = node
        assert type(t) == type(q) == int and 0 <= t < 210 and b[t][0] < q < b[t][1]
        walk(j, i, d.child(b, t, 1, q), L, out)
        walk(j, i, d.child(b, t, 0, q), R, out)
        return
    tag, cap, w, rho, z = node
    out.append((j, i, b, z, tag, cap, w, rho))


def one(job):
    j, i, b, z, tag, cap, w, rho = job
    s = check(*job)
    assert s > 0, (j, i, tag, s)
    return Q(rho, 1000) - Q(s, 2**28 * w)


def pack(file, levels):
    blocks = []
    orig = st.original()
    for j, i in keys:
        for rho in levels:
            src = here / "build/radius" / f"{j}.{i}.{rho}.json"
            if src.is_file():
                node = json.loads(src.read_text())
                break
        else:
            raise ValueError((j, i))
        blocks.append([j, i, digest(orig[j, i]), node])
    file.write_bytes(lzma.compress(json.dumps(blocks, separators=(",", ":")).encode(), preset=3))


def run(file):
    start = time.monotonic()
    pool = []
    init()
    original = st.original()
    blocks = json.loads(lzma.decompress(file.read_bytes()))
    for (j, i), (u, h, code, node) in zip(keys, blocks, strict=True):
        assert (j, i) == (u, h) and code == digest(original[j, i])
        k = len(pool)
        walk(j, i, original[j, i], node, pool)
        assert k < len(pool)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 7))) as team:
        rep = team.map(one, pool, chunksize=1)
    result = []
    for j, i in keys:
        a = [v for arg, v in zip(pool, rep, strict=True) if arg[:2] == (j, i)]
        # Enclose the correction due to center truncation and the permutation.
        upper = max(a) + Q(1, 10**7)
        q = upper.numerator * 10**6 // upper.denominator + 1
        result.append([j, i, q, len(a)])
    print(
        "PASS",
        len(keys),
        "rows,",
        len(pool),
        "positive comparisons, maximum squared Gram norm below",
        max(p[2] for p in result),
        "millionths",
    )
    print(
        "Worst", sorted(result, key=lambda p: -p[2])[:8], "time", round(time.monotonic() - start, 2)
    )
    return result


if __name__ == "__main__":
    file = here / "radius.xz"
    if "--pack" in sys.argv:
        pack(file, [int(v) for v in sys.argv[2:]])
    rows = run(file)
    s = json.dumps(rows, separators=(",", ":")) + "\n"
    if "--pack" in sys.argv:
        (here / "radius.json").write_text(s)
    else:
        assert (here / "radius.json").read_text() == s
