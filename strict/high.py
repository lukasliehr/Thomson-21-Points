import numpy as np
import ctypes as ct

if __package__:
    from .layout import *
else:
    from layout import *


def init():
    global lib
    lib = ct.CDLL(str(here / "build/strict.so"))
    lib.check.argtypes = [ct.c_void_p] * 3 + [ct.c_int, ct.c_int, ct.c_double, ct.c_void_p]
    lib.check.restype = ct.c_double


def score(d, b, vec, depth=8, tol=4e-7):
    n = 1391 + extra
    assert len(vec) in (n, n + 27 * 38) and all(type(z) is int and abs(z) <= 2**42 for z in vec)
    lift = int(len(vec) > n)
    if lift:
        from coupled import scalar

        scalar.pd(scalar.matrix(d, [0] * 1391 + vec[n:]))
    assert vec[991 + extra] == 2**34
    assert type(depth) is int and 3 <= depth <= 10 and 0 <= tol <= 0.01
    assert len(b) == 210 and all(l <= a < h <= z for (l, z), (a, h) in zip(d.root, b, strict=True))
    assert all(type(u) is int and -1000000 <= u <= 791500 for p in b for u in p)
    e = np.array(vec, "i8")
    v = np.array(b, "i4")
    report = np.zeros(251)
    raw = lib.check(
        ct.create_string_buffer(d.row),
        v.ctypes.data,
        e.ctypes.data,
        lift,
        depth,
        tol,
        report.ctypes.data,
    )
    return raw, report
