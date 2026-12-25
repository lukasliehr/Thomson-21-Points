"""Directed evaluation of the new tangential-force prices."""

from pathlib import Path
import sys, ctypes as ct, math
import numpy as np
from fractions import Fraction

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from strict import check as prev
from strict import high
from core.states import ta, proof


def init():
    global lib
    lib = ct.CDLL(str(here / "build/verify.so"))
    lib.check.argtypes = [ct.c_void_p] * 3 + [ct.c_int, ct.c_int, ct.c_double, ct.c_void_p]
    lib.check.restype = ct.c_double
    lib.price.argtypes = [ct.c_void_p]
    lib.price.restype = None
    lib.sample.argtypes = [ct.c_int, ct.c_double, ct.c_void_p]
    lib.sample.restype = None


def settings(par):
    centers, rows = par
    assert len(centers) == 210 and all(
        type(t) is int and -(2**34) <= t and 5 * t <= 4 * 2**34 for t in centers
    )
    assert 0 < len(rows) <= 64
    code = centers + [len(rows)]
    for x, y, r, costs in rows:
        assert type(x) == type(y) == type(r) == int and 0 <= x < 21 and 0 <= y < 21 and x != y
        assert abs(r) <= 2**34 and len(costs) == 19
        code.extend([x, y, r])
        for a, b in costs:
            assert type(a) == type(b) == int and 1 <= min(a, b) <= max(a, b) <= 2**36
            code.extend([a, b])
    assert len(code) == 211 + 41 * len(rows)
    return np.array(code, "i8")


def score(d, b, node):
    tag, depth, tol, w, par = node
    assert tag == "T" and type(tol) in [float, int] and math.isfinite(tol)
    z = settings(par)
    lib.price(z.ctypes.data)
    l0 = getattr(high, "lib", None)
    try:
        high.lib = lib
        v, report = high.score(d, b, w, depth, tol)
    finally:
        high.lib = l0
    assert math.isfinite(v)
    return Fraction.from_float(v)


def price(task):
    if task[0] == "T":
        return score(ta.data[task[1]][0], task[2], task[3]), "force"
    z, _, tag = prev.price(task)
    return z, tag


def visit(d, b, n, work, plain=False):
    if b is None:
        assert n == ["E"]
        return
    if n[0] == "T":
        work.append(("T", d.j, b, n))
    elif n[0] == "B":
        _, k, v, L, R = n
        if plain:
            l, r = d.child(b, k, 1, v), d.child(b, k, 0, v)
        else:
            l, r = prev.branches.children(d, b, k, v)
        visit(d, l, L, work, plain)
        visit(d, r, R, work, plain)
    else:
        prev.visit(d, b, n, work)


def begin():
    proof.begin()
    high.init()
    init()
