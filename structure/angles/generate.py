import os

for k in (
    "RAYON_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
):
    os.environ[k] = "1"
import numpy as np, scipy.sparse as sp, clarabel as cl
from numpy.polynomial import Legendre
from numpy.polynomial.legendre import legvander as P
from math import comb, factorial
from pathlib import Path
import json

U = 167.64162241


def solve(
    t,
    m,
    l,
    ylo=0.2,
    d=11,
    cap=0.795,
    grid=34,
    pgrid=2001,
    yhi=None,
    refine=0,
    out=None,
    slope=False,
):
    if yhi == None:
        yhi = cap
    p = (1 + t) * 0.5
    q = 1 - p
    I = np.eye(2 * d + 1 + d * (d + 3) // 2 + 2 + 3)
    H = I[: d + 1]
    C = I[d + 1 : 2 * d + 1]
    A = I[2 * d + 1 : -5]
    b1, b2, c1, c2, lam = I[-5:]
    obj = (
        -171 * H[0]
        + 9.5 * H[1:].sum(axis=0)
        + C.sum(axis=0)
        - (19 - m) * b1
        - m * b2
        - (c1 + c2) * (1 - t * t) * (2 - 2 * t) ** -1.5
    )
    g = np.linspace(-1, 0.8, pgrid)
    M0 = P(g, d) @ H
    T0 = (2 - 2 * g) ** -0.5
    con = []
    ps = 0
    for i in range(1, d + 1):
        con.append(
            np.vstack(
                [-(C[i - 1] + H[i]), H[i] - C[i - 1], np.sqrt(2) * A[ps : ps + i + 1]]
            )
        )
        ps += i + 1

    def terms(x, y, b):
        u, v = (x + y) / (2 * np.sqrt(p)), (x - y) / (2 * np.sqrt(q))
        mat = []
        for i in range(1, d + 1):
            for j in range(i + 1):
                poly = sum(
                    (-1) ** k
                    * comb(j, 2 * k)
                    * v ** (j - 2 * k)
                    * (1 - u * u - v * v) ** k
                    for k in range(j // 2 + 1)
                )
                mat.append(
                    np.sqrt((1 + (j > 0)) * factorial(i - j) / factorial(i + j))
                    * Legendre.basis(i).deriv(j)(u)
                    * poly
                )
        row = (
            b[None, :]
            - np.array(mat).T @ A
            - ((y - t * x) * (2 - 2 * x) ** -1.5)[:, None] * c1
            - ((x - t * y) * (2 - 2 * y) ** -1.5)[:, None] * c2
        )
        if b is b2 and slope:
            row += (x - l)[:, None] * lam
        return row, (2 - 2 * x) ** -0.5 + (2 - 2 * y) ** -0.5

    def initial(box, n):
        a, b, u, v = box
        return np.array(
            np.meshgrid(np.linspace(a, b, n), np.linspace(u, v, n))
        ).reshape(2, -1)

    boxes = [(-1, cap, -1, cap), ((0.64 if slope else l), cap, ylo, yhi)]
    samples = [initial(boxes[0], grid), initial(boxes[1], 19)]
    for step in range(refine + 1):
        rows = [M0, [(-lam if slope else lam)]]
        rhs = [T0, np.zeros(1)]
        for s, b in zip(samples, [b1, b2]):
            r, fs = terms(*s, b)
            rows.append(r)
            rhs.append(fs)
        n = sum(len(x) for x in rhs)
        cones = [cl.NonnegativeConeT(n)] + [cl.SecondOrderConeT(len(b)) for b in con]
        cfg = cl.DefaultSettings()
        cfg.verbose = False
        cfg.max_threads = 1
        solver = cl.DefaultSolver(
            sp.csc_matrix((len(I), len(I))),
            obj,
            sp.csc_matrix(np.vstack(rows + con)),
            np.concatenate(rhs + [np.zeros(len(b)) for b in con]),
            cones,
            cfg,
        )
        rr = solver.solve()
        z = np.array(rr.x)
        margin = -rr.obj_val - U + (2 - 2 * t) ** -0.5
        print(
            "case",
            t,
            m,
            l,
            "step",
            step,
            rr.status,
            "margin",
            round(margin, 7),
            np.round(z[-5:], 6),
            flush=True,
        )
        if step == refine:
            break
        at = pgrid + 1
        for j, (s, (a, b, u, v)) in enumerate(zip(samples, boxes)):
            r = len(s[0])
            act = np.where(np.array(rr.z)[at : at + r] > 2e-6)[0]
            at += r
            stepper = 0.018 / 3**step
            augment = []
            for i1 in (-1, 0, 1):
                for i2 in (-1, 0, 1):
                    if i1 or i2:
                        new = s[:, act] + np.array([[stepper * i1], [stepper * i2]])
                        x, y = new
                        augment.append(
                            new[:, (x >= a) & (x <= b) & (y >= u) & (y <= v)]
                        )
            samples[j] = np.hstack([s] + augment)
    if out:
        h = H @ z
        w = A @ z
        h[h < 1e-8] = 0
        g = np.linspace(-1, 0.8, 100001)
        h[0] -= max(0, (P(g, d) @ h - (2 - 2 * g) ** -0.5).max() + 1e-7)
        ws = {}
        k = 0
        for i in range(1, d + 1):
            for j in range(i + 1):
                if h[i] > 0:
                    val = (
                        w[k]
                        * np.sqrt((1 + (j > 0)) * factorial(i - j) / factorial(i + j))
                        / (p ** (0.5 * (i - j % 2)) * q ** (0.5 * j))
                    )
                    ws[f"{i},{j}"] = round(float(val), 20)
                k += 1
        data = dict(
            t=t,
            rise=(-0.15 if slope else 0),
            m=m,
            lo=l,
            ylo=ylo,
            yhi=yhi,
            h=[round(float(v), 13) for v in h],
            c=[round(float(x), 14) for x in z[-3:-1]],
            beta=round(float(z[-4] - margin / (m + 0.1) * 0.5), 13),
            s=round(float(z[-1]), 14) if slope else 0,
            ws=ws,
        )
        Path(out).write_text(json.dumps(data, indent=2))


if __name__ == "__main__":
    import sys

    outdir = Path(sys.argv[1])
    outdir.mkdir(parents=True, exist_ok=True)
    for t,name in [(.786,'two440'),(.7915,'two440_hi')]:
        solve(t,1,.779,ylo=.44,cap=.7915,refine=4,out=outdir/(name+'.json'))
