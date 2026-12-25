"""Independent differentiation at sample points and negative tests of the proof reader."""

import ctypes as ct
from random import Random
from flint import arb, arb_series, ctx
import numpy as np

if __package__:
    from . import verify as proof
else:
    import verify as proof
from kernel import F
from fractions import Fraction


def reference(x, c, weak, lifted, axis):
    # Evaluate from the definitions using truncated power series, without
    # access to the second derivative expressions in the interval code.
    p = [arb_series([arb(t), int(i == axis)]) for i, t in enumerate(x)]
    coeff = list(map(arb, c))
    a, b, w = p
    d = (1 + 2 * a * b * w - a * a - b * b - w * w).sqrt()
    val = 0
    ang = []
    for i, t in enumerate(p):
        u, v = p[(i + 1) % 3], p[(i + 2) % 3]
        f = coeff[17 * i : 17 * i + 17]
        r = f[0] * (2 - 2 * t).sqrt().inv() + f[1] * t
        prev, z = 1, t
        for n in range(2, 7):
            prev, z = z, ((2 * n - 1) * t * z - (n - 1) * prev) * (arb(1) / n)
            r += f[n] * z
        if not i:
            radial = r - coeff[-2] * (2 - 2 * t).sqrt() - coeff[-1] * (2 + 2 * t).sqrt()
        val += r * 0.5
        y = t - arb(65) / 100
        val += (-1 if i == 1 else 1) * sum(y ** (k + 1) * f[k + 7] for k in range(3))
        alpha = ((t - u * v) * ((1 - u * u) * (1 - v * v)).sqrt().inv()).acos()
        ang.append(alpha)
        val += (
            f[10] * alpha
            + f[11] * (u + v) * (2 + 2 * t).sqrt().inv()
            + f[12] * (v - u) * (2 - 2 * t).sqrt().inv()
            + f[13] * d * (1 - t * t).sqrt().inv()
        )
        R = u + v - 1 - t
        if i == weak:
            val += R * d.inv() * (f[14] + (f[15] / 141) * (440 - 1000 * t))
        elif t[0] * 100 < 59:
            val += R * f[16] * ((59 - 100 * t) * (arb(1) / 15)) ** 2
    if lifted:
        v = [t - m for t, m in zip(p + ang, coeff[51:57], strict=True)]
        n = 57
        for i in range(6):
            for j in range(i, 6):
                val -= (1 if i == j else 2) * v[i] * v[j] * coeff[n]
                n += 1
        assert n == 78
    return val[0], 2 * val[2], radial[0], 2 * radial[2]


def derivatives():
    ctx.prec = 160
    ctx.cap = 3
    rng = Random(353051)
    lib = ct.CDLL(str(proof.folder / "build/sample.so"))
    lib.sample.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_int, ct.c_int, ct.c_void_p]
    lib.sample.restype = None
    for k in range(180):
        weak = (k % 4) - 1
        lift = (k // 4) % 2
        x = [
            rng.uniform(0.299272, 0.44) if i == weak else rng.uniform(0.44, 0.7915)
            for i in range(3)
        ]
        if k < 8:
            x = [0.299272 if i == weak else 0.7915 for i in range(3)]
        elif k < 16:
            x = [
                0.439999999999 if i == weak else 0.59 + (1 if i == 0 else -1) * 1.0e-11
                for i in range(3)
            ]
        c = [rng.randint(-64, 64) / 128 for _ in range(80)]
        s = np.array(x)
        coeff = np.array(c)
        out = np.zeros(6)
        lib.sample(s.ctypes.data, coeff.ctypes.data, weak, lift, out.ctypes.data)
        for i in range(3):
            v, h, r, g = reference(x, c, weak, lift, i)
            assert v > float(out[0]) and v - float(out[0]) < 1.0e-8
            assert h < float(out[1 + i]) and out[1 + i] >= 0, (i, h, out)
            if not i:
                assert r > float(out[4]) and r - float(out[4]) < 1.0e-8
                assert g < float(out[5]) and float(out[5]) - g < 1.0e-8
    print(
        "PASS 180 faces, 540 pure second derivative upper bounds, 180 radial controls by Arb series"
    )


def reject(f):
    try:
        f()
    except (AssertionError, ValueError, np.linalg.LinAlgError):
        return
    raise AssertionError("Corruption accepted")


def negative():
    def first(node):
        if node[0] == "B":
            return first(node[3]) or first(node[4])
        if node[0] == "Q" and len(node[3]) == 2417:
            return node[3]

    for j, i, S, _, _, node in proof.load(proof.folder / "w4.xz"):
        x = first(node)
        if x:
            break
    assert x
    d, s, b = proof.start(j, i)
    assert s == S
    scalar = proof.scalar
    scalar.pd(scalar.matrix(d, x))
    y = x.copy()
    y[1391 + 3] += 1
    reject(lambda: scalar.matrix(d, y))
    y = x.copy()
    y[1391 + 6] = -(2**42)
    reject(lambda: scalar.pd(scalar.matrix(d, y)))
    reject(lambda: proof.descend(d, b, ["E"], []))
    reject(lambda: proof.descend(d, b, ["B", 0, 200000, []], []))
    reject(lambda: proof.descend(d, b, ["Q", 7, 1.0e-6, x[:-1]], []))
    reject(lambda: proof.descend(d, b, ["Q", 10, float("nan"), x], []))
    reject(lambda: scalar.verify(d, b, [2**42 + 1] + x[1:]))
    print(
        "PASS rejection of inconsistent centers, indefinite form, invalid tree and invalid parameters"
    )


if __name__ == "__main__":
    proof.begin()
    derivatives()
    negative()
