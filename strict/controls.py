"""Independent polynomial, geometry and coefficient controls for the new comparisons."""

import ctypes as ct
from fractions import Fraction as Q
from math import comb
import json

if __package__:
    from . import check as pro, radial
else:
    import check as pro, radial
from core import exterior as ex
from gate.screen import tables
from core.states import ta

here = pro.here


def exact(k, t, n):
    # Rodrigues' formula, independent of the recurrence used by the verifier.
    return sum(
        Q((-1) ** i * comb(k, i) * comb(2 * k - 2 * i, k) * comb(k - 2 * i, n), 2**k)
        * (2 if n == 2 else 1)
        * t ** (k - 2 * i - n)
        for i in range((k - n) // 2 + 1)
    )


def samples():
    pro.high.init()
    samp = pro.high.lib.sample
    samp.argtypes = [ct.c_int, ct.c_double, ct.c_void_p]
    samp.restype = None
    data = (ct.c_double * 4)()
    count = 0
    for k in range(1, 12):
        for v in range(-256, 203):
            t = Q(v, 256)
            samp(k, float(t), data)
            for n in (0, 2):
                score = exact(k, t, n)
                assert data[n] <= score <= data[n + 1] and data[n + 1] - data[n] < 0.000001
            count += 1
    print("PASS", count, "rational tests of P_k and P_k'' in the compiled library")


def geometry():
    X = [
        list(map(int, r.split())) for r in (pro.tree / "bridge/saddle.txt").read_text().splitlines()
    ]
    assert len(X) == 21 and all(len(row) == 3 for row in X)
    # Row normalization cancels all square roots in the second moment.
    lam = Q(699, 100)
    R = [
        [sum(Q(x[i] * x[j], sum(a * a for a in x)) for x in X) - lam * (i == j) for j in range(3)]
        for i in range(3)
    ]
    for i in range(3):
        assert R[i][i] > 0
        for j in range(i + 1, 3):
            f = R[j][i] / R[i][i]
            for k in range(i, 3):
                R[j][k] -= f * R[i][k]
    z = tables()[0]
    assert all(ex.pull(z, p) == z for p in ta.groups)
    assert 210 * (4 * 10**12 + 1) < 10**17
    rho = Q(33, 10)
    r = Q(698, 1000) ** 2
    assert r < 3 * rho / lam < lam
    assert r * (lam - Q(5, 12) * r) > rho
    limits = json.loads((here / "radius.json").read_text())
    assert [(j, i) for j, i, s, n in limits] == radial.keys
    assert all(0 < s <= 3300000 and n > 0 for j, i, s, n in limits)
    print("PASS exact second moment, invariant centers and corrected distance < .698")


def coefficient():
    for j, i in radial.keys:
        c = radial.centers(j, i)
        assert all(type(u) is int and abs(u) <= 10**12 for u in c)
        for w in [1, 3, 111111]:
            v = radial.weights(j, i, w, 3300)
            q = [Q(z, 10**12) for z in c]
            loss = sum(abs(z - 2 * w * u) for z, u in zip(v[:210], q, strict=True))
            loss += sum(abs(z + Q(2 * w, 3)) for z in v[210:-1])
            assert v[-1] + loss <= w * (Q(33, 10) - 70 - sum(t * t for t in q))
    d = ta.data[3][0]

    def rejects(f):
        try:
            f()
        except AssertionError:
            return
        raise AssertionError("damaged input accepted")

    rejects(lambda: radial.weights(3, 0, -1, 3300))
    rejects(lambda: pro.high.score(d, d.root, [0] * (1391 + pro.high.extra)))
    rejects(lambda: pro.visit(d, None, ["B"], []))
    print("PASS rational rounding tests and damaged input controls")


if __name__ == "__main__":
    samples()
    coefficient()
    geometry()
