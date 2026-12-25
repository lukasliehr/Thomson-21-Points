"""Directed three-variable bound. Product endpoints are in millionths."""

from pathlib import Path
from bisect import bisect_left, bisect_right
from itertools import combinations
import ctypes as ct
import hashlib, sys, json
import numpy as np

if not __debug__ or sys.byteorder != "little":
    raise RuntimeError("Assertions and little endian required")
here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(1, str(tree / "push/tail"))
import tables

F = json.loads((tree / "advance/final/frontier.json").read_text())
rows = (tree / "advance/compact/open.g6").read_bytes().splitlines(keepends=True)
assert len(rows) == 25 and all(len(r) == 37 for r in rows)
assert (
    hashlib.sha256(b"".join(rows)).hexdigest()
    == "618e865a6a41eef139fd992296f9b0c7746319c78c79273fc214b2790d3cb18f"
)
pairs = list(combinations(range(21), 2))


def slot(i, j):
    a, b = sorted((i, j))
    return (39 - a) * a // 2 + b - 1  # 20+19+...+(21-a), then b-a-1


def init():
    global lib
    lib = ct.CDLL(str(here / "build/strict.so"))
    for f, name, h in [
        (
            lib.read_table,
            "tab96-640.bin",
            "4ee7003aa5b90f2e232b3c50b3ce58dcda7a8385372dba7f378a157199b0672d",
        ),
        (
            lib.read_boundary,
            "bd96.bin",
            "15c72013f0e92c6cbe24face9152c97bf962e0d886ede75523014d1d879b6503",
        ),
        (
            lib.read_extra,
            "extra96.bin",
            "4afc74e445df91ad6d3cbd776f36664394e12ce200252572360fa41ae45f1f44",
        ),
    ]:
        path = here / "build" / name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == h
        f.argtypes = [ct.c_char_p]
        f.restype = None
        f(bytes(path))
    lib.proof.restype = ct.c_int64
    lib.proof.argtypes = [ct.c_void_p] * 3 + [ct.c_int]


def axes(n=96, m=640):
    result = []
    for c in range(19):
        pts = [t * 10**6 for t, s, k in tables.intervals(n if c == 18 else m, c)]
        # For integer L,H, floor and ceil allow direct integer bracketing.
        result.append(
            (
                [-(-t.numerator // t.denominator) for t in pts],
                [t.numerator // t.denominator for t in pts],
            )
        )
    return result


AX = axes()


class Box:
    def __init__(self, j):
        self.j = j
        self.row = rows[j]
        r = F["cases"][j]
        assert self.row == r["record"].encode() + b"\n" and r["index"] == j
        self.root = [t.copy() for t in r["intervals"]]
        self.edges = [slot(*e) for e in r["edges"]]
        self.opp = [slot(*e) for e in r["opposite"]]
        self.a = [set() for _ in range(21)]
        for t in self.edges:
            u, v = pairs[t]
            self.a[u].add(v)
            self.a[v].add(u)
        self.types = []
        for t, (i, k) in enumerate(pairs):
            c = self.a[i] & self.a[k]
            typ = len(c)
            if t in self.edges:
                typ = 18
            elif t in self.opp:
                typ = 1 if any(not (self.a[q] & c) for q in c) else 9 + len(c)
            self.types.append(typ)
        self.axes = [AX[t] for t in self.types]
        for (lo, hi), (u, v) in zip(self.root, self.axes):
            assert u[0] <= lo <= hi <= v[-1], (lo, hi, u[0], v[-1])

    def ranges(self, b, high=False):
        # A lower endpoint of .44 keeps only strong T edges. An upper
        # endpoint of .44 means strictly below .44 for *any* pair.
        r = []
        for (l, h), (u, v) in zip(b, ([AX_FINE[t] for t in self.types] if high else self.axes)):
            i = bisect_right(u, int(l)) - 1
            j = bisect_left(v, int(h))
            assert 0 <= i <= j < len(v) and u[i] <= l < h <= v[j]
            r.append((i, j))
        return np.array(r, "i4")

    def score(self, b, x, cap=0, high=False):
        assert len(b) == 210 and 0 <= cap <= 4000
        assert all(lo <= l < h <= hi for (lo, hi), (l, h) in zip(self.root, b, strict=True))
        r = self.ranges(b, high)
        assert x.dtype == np.dtype("<i4") and x.shape == (1391,) and x.flags.c_contiguous
        z = int(
            (fine if high else lib).proof(
                ct.create_string_buffer(self.row), x.ctypes.data, r.ctypes.data, cap
            )
        )
        assert z > -(1 << 63)
        return z


assert all(slot(i, j) == t for t, (i, j) in enumerate(pairs))


def init_fine():
    global fine, AX_FINE
    fine = ct.CDLL(str(here / "build/fine.so"))
    for f, name, h in [
        (
            fine.read_table,
            "tab156-768.bin",
            "b52a437a42ca25384d239e3327cad662581341c2cc780f82c01f206ac00b0a17",
        ),
        (
            fine.read_boundary,
            "bd156.bin",
            "d35503d099ed82ee5a901596aba3ecf0920d1cca3f7868db91cede781e83202c",
        ),
        (
            fine.read_extra,
            "extra156.bin",
            "ca2d185a93609fdd1a0ce85603e8ef2e9bba2d4583a27cbac26f1ab1c01ced9c",
        ),
    ]:
        path = here / "build/fine" / name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == h
        f.argtypes = [ct.c_char_p]
        f.restype = None
        f(bytes(path))
    fine.proof.restype = ct.c_int64
    fine.proof.argtypes = [ct.c_void_p] * 3 + [ct.c_int]
    AX_FINE = axes(156, 768)
