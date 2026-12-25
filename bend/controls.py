"""Independent Arb series evaluation of the new radial comparison."""

from flint import arb as A, arb_series as S, ctx
from random import Random
import ctypes as ct
import json, lzma

if __package__:
    from . import law
else:
    import law
from core.states import slot


def first(n):
    if n[0] == "T":
        return n[-1]
    if n[0] == "B":
        return first(n[3]) or first(n[4])


def g(t):
    x = (2 - 2 * t).sqrt()
    return 1 / (x * x * x)


def reference(par, t):
    T, R = par
    a = [A(v) / 2**34 for v in T]
    h = g(t)
    out = [S([0]) for j in range(210)]
    for x, y, r, costs in R:
        r = A(r) / 2**34
        w = slot(x, y)
        q = a[w]
        out[w] += r * h * (1 - t * t)
        for k, (l, m) in zip((k for k in range(21) if k not in [x, y]), costs, strict=True):
            u, v = slot(y, k), slot(x, k)
            U, V = a[u], a[v]
            G = g(V)
            l = A(l) / 2**24
            m = A(m) / 2**24
            out[v] += (
                r * h * (U - q * t) - abs(r) * (l * (h - G) ** 2 + m * (t * h - V * G) ** 2) / 2
            )
            out[u] += r * G * (t - U) - abs(r) * (t - U) ** 2 / (2 * l)
            out[w] -= r * V * G * (t - q) + abs(r) * (t - q) ** 2 / (2 * m)
    return out


def samples(par):
    code = law.settings(par)
    law.lib.price(code.ctypes.data)
    data = (ct.c_double * 4)()
    for x in [-1.0, -0.875, -0.325, 0.0, 0.44, 0.68, 0.7915]:
        y = reference(par, S([A(x), 1]))
        for i, v in enumerate(y):
            law.lib.sample(i, x, data)
            for k, t in [(0, v[0]), (2, 2 * v[2])]:
                assert data[k] <= t <= data[k + 1], (x, i, k, t, list(data))
                assert data[k + 1] - data[k] < 1.0e-6


def controls():
    ctx.prec = 200
    ctx.cap = 3
    law.init()
    rows = json.loads(lzma.decompress((law.here / "cross58.xz").read_bytes()))
    par = next(p for *_, n in rows if (p := first(n)))
    samples(par)
    R = Random(584)
    t = [R.randrange(-(2**34), 12 * 10**9) for _ in range(210)]
    m = [
        (
            k,
            (k * 8 + 2) % 21,
            (-1) ** k * R.randrange(1, 10**8),
            [[R.randrange(120000, 2**25), R.randrange(120000, 2**25)] for i in range(19)],
        )
        for k in range(21)
    ]
    samples([t, m])
    print("PASS 2940 force comparison values and curvatures by independent Arb series")
    for p in [
        [t, m[:2] + [(1, 1, 1, m[1][-1])]],
        [t, [(2, 3, 1, [[1, -1]] * 19)]],
        [t[:-1], m],
        [t, [(2, 3, 1, [[0, 1]] * 19)]],
        [t, [(2, 3, 1, [[1, 1]] * 18)]],
    ]:
        try:
            law.settings(p)
        except AssertionError:
            continue
        raise AssertionError("malformed force price accepted")
    print("PASS five input corruption controls")


if __name__ == "__main__":
    controls()
