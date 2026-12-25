"""Directed angular and pair comparisons on exact contact intervals."""

from pathlib import Path
import sys, ctypes as ct, os, time, json
import numpy as np
from flint import fmpz_mat, ctx

if not __debug__:
    raise RuntimeError("Assertions required")
here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree / "continuum"))
from contacts import inputs, exact
from kernel import slot, rows, F

scale = 2**34
ctx.prec = 106


def init():
    global lib
    lib = ct.CDLL(str(here / "build/strict.so"))
    lib.check.argtypes = [ct.c_void_p] * 3 + [ct.c_int, ct.c_int, ct.c_double, ct.c_void_p]
    lib.check.restype = ct.c_double


def matrix(d, v):
    a = F["cases"][d.j]
    from itertools import combinations

    assert sorted(d.edges) == d.edges and len(set(d.edges)) == 57
    assert a["faces"] == [
        list(f)
        for f in combinations(range(21), 3)
        if all(slot(i, j) in d.edges for i, j in combinations(f, 2))
    ]
    epos = {p: k for k, p in enumerate(d.edges)}
    fslots = [[epos[slot(f[(i + 1) % 3], f[(i + 2) % 3])] for i in range(3)] for f in a["faces"]]
    H = np.zeros((171, 171), dtype=np.int64)
    A = np.zeros((171, 150), dtype=np.int64)
    np.fill_diagonal(A[:57, :57], 1)
    centers = [None] * 57
    angles = [[] for i in range(21)]
    for j, f in enumerate(a["faces"]):
        off = 1391 + 27 * j
        idx = fslots[j] + [57 + 3 * j + i for i in range(3)]
        for i, k in enumerate(f):
            angles[k].append(idx[i + 3])
            p = idx[i]
            val = v[off + 3 + i]
            assert centers[p] is None or centers[p] == val
            centers[p] = val
        q = off + 6
        for i, u in enumerate(idx):
            for w in idx[i:]:
                H[u, w] += v[q]
                if u != w:
                    H[w, u] += v[q]
                q += 1
    n = 57
    for ring in angles:
        for i in ring[:-1]:
            A[i, n] = 1
            A[ring[-1], n] = -1
            n += 1
    assert n == 150 and all(k is not None for k in centers)
    return A.T @ H @ A


def pd(M):
    # The matrix of integers is exact. A rounded inverse factor is only a guess.
    L = np.linalg.cholesky(M / scale)
    P = np.rint(np.linalg.inv(L) * 2**30).astype("i8")
    assert P.max() < 2**55 and P.min() > -(2**55)
    U = fmpz_mat(P.tolist())
    A = U * fmpz_mat(M.tolist()) * U.transpose()
    for i, r in enumerate(A.tolist()):
        assert 2 * int(r[i]) > sum(abs(int(x)) for x in r)


def verify(d, b, vec, depth=7, tol=1.0e-6):
    assert len(vec) in (1391, 2417) and all(type(x) == int and abs(x) <= 2**42 for x in vec)
    lift = len(vec) > 1391
    if lift:
        pd(matrix(d, vec))
    assert 3 <= depth <= 10 and tol >= 0
    assert all(l < h and a <= l and h <= u for (a, u), (l, h) in zip(d.root, b, strict=True))
    v = np.array(vec, "i8")
    bounds = np.array(b, "i4")
    report = np.zeros(251)
    score = lib.check(
        ct.create_string_buffer(d.row),
        bounds.ctypes.data,
        v.ctypes.data,
        int(lift),
        depth,
        tol,
        report.ctypes.data,
    )
    return score, report
