"""Omission domains, affine prices and directed energy comparisons."""

import ctypes as ct
from fractions import Fraction
from pathlib import Path
import sys

import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from strict import focus
from flux import wheels
from core.states import ta
import kernel
from coupled import scalar
from contacts import digest

doubles = {(3, 77), (8, 23), (8, 71), (8, 72)}
assert {k for k in focus.live if ta.rec[k]["map_id"] in (92, 145)} == doubles


def placed():
    """Key, transported bounding box and the original placements it covers."""
    jobs = wheels.tasks(None, lambda j, u, k, i, e: i + 1)
    for (j, t, k, v), rows in sorted(jobs.items()):
        if (j, v - 1) not in focus.live - doubles:
            continue
        d = ta.data[j][0]
        m, q, sides = d.hinges[d.edges.index(t)]
        assert t == m and len(set(sides)) == 4
        # The adaptive bound needs definite statuses on every T edge. A
        # different spoke of the same orbit may use a different transport.
        parts = {}
        for row in rows:
            i, e, a, box = row
            assert i == v - 1 and e in ta.orbits[k]
            assert all(l >= 440000 or h <= 440000 for l, h in box)
            contacts = tuple(w for w, (l, h) in enumerate(box) if l >= 440000)
            parts.setdefault(contacts, []).append(row)
        for pos, items in enumerate(parts.values()):
            b = ta.hull(d, items)
            assert b and b[t][0] >= 440000 and b[t][1] <= 449800
            assert b[q][0] >= 426800 and b[q][1] <= 440000
            for w in sides:
                b[w][0] = max(b[w][0], 551500)
            assert all(l < h for l, h in b) and d.refine(b)
            assert all(l >= 440000 or h <= 440000 for l, h in b)
            key = (j, t, k, v) if len(parts) == 1 else (j, t, k, v, pos)
            yield key, b, items


def cases():
    for key, b, items in placed():
        yield key, b, len(items)


def price(d, t):
    """Coefficients of 1974 + 2000 p - 1000 times the four-side sum."""
    _, _, sides = d.hinges[d.edges.index(t)]
    p = np.zeros(211, "i8")
    p[list(sides)] = -1000
    p[210] = 1974
    p[t] = 2000
    return p


def init():
    wheels.sums.init()
    scalar.lib = ct.CDLL(str(here / "build/strict.so"))
    lib = scalar.lib
    lib.check.argtypes = [ct.c_void_p] * 3 + [ct.c_int, ct.c_int, ct.c_double, ct.c_void_p]
    lib.check.restype = ct.c_double
    lib.price.argtypes = [ct.c_void_p]
    lib.price.restype = None


def check(d, b, t, node, other=None):
    tag, weight, v = node
    assert type(weight) is int and 0 <= weight <= 2**34
    assert len(v) == 1391 and tag in ("Q", "H", "L")
    pr = price(d, t)
    if other is not None:
        pr += price(d, other)
    # Entries before multiplication have magnitude <= 4000, so no overflow.
    pr *= weight
    if tag == "Q":
        assert max(abs(pr)) <= 2**42
        assert all(b[e][0] >= 440000 or b[e][1] <= 440000 for e in d.edges)
        scalar.lib.price(pr.ctypes.data)
        return scalar.verify(d, b, v, 8, 7e-7)[0]
    assert max(abs(pr)) <= 2**24
    assert all(type(u) is int and abs(u) <= 2**24 for u in v) and v[991] > 0
    high = tag == "H"
    a = np.array(pr, "i4")
    (kernel.fine if high else kernel.lib).price(a.ctypes.data)
    return Fraction(d.score(b, np.array(v, "i4"), 85, high), 2**28 * v[991])
