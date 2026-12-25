"""Certified width test in the mixed 31-variable chart around the exchange table."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from strict.inverse import (
    chart,
    r,
    A,
    ctx,
    cross,
    dot,
    norm,
    encode,
    frame,
    anchors,
    target,
    kept,
    retained,
)
from flux.taylor import Linear, weight
from core.turns import derivatives
from itertools import permutations
from collections import defaultdict, deque


def paths(plan):
    adj = defaultdict(list)
    for t in plan["steps"]:
        for i, j, k in permutations(t):
            adj[i, j].extend([(j, i), (i, k)])
    start = tuple(plan["steps"][0][:2])
    ways = {start: [start]}
    todo = deque(ways)
    while todo:
        e = todo.popleft()
        for f in adj[e]:
            if f not in ways:
                ways[f] = ways[e] + [f]
                todo.append(f)
    return ways


def planar(x, y, z, u, v):
    a = 1 + u * u + v * v
    p = [(2 * i + 2 * u * j + 2 * v * k) / a - i for i, j, k in zip(x, y, z)]
    return [
        [2 * (b - t * (d + q)) / a for b, d, q in zip(axis, x, p)] for axis, t in [(y, u), (z, v)]
    ]


def boxes(plan, X, w):
    ways = paths(plan)
    vals = encode(plan, X)
    planes = {i: (k, a, b, s) for k, (i, a, b, s) in enumerate(plan["planes"])}
    coords = list(map(tuple, plan["coordinates"]))
    T = dict(zip(coords, vals[:21], strict=True))
    W = {e: v + A(0, w.upper()) for e, v in T.items()}
    for v in W.values():
        assert v > A(".44") and v < A(".7915")
    assert all(dot(cross(X[i], X[j]), X[k]) > 0 for i, j, k in plan["steps"])
    Y = {}
    for i in kept:
        path = (
            ways[planes[i][1:3]]
            if i in planes
            else min((p for e, p in ways.items() if e[0] == i), key=len)
        )
        J = [[A(0)] * 33 for _ in range(3)]
        L = B = A(0)
        for e, f in zip(path, path[1:]):
            x, y = X[e[0]], X[e[1]]
            z = cross(x, y)
            if f == e[::-1]:
                axis = [v / norm(z) for v in z]
            else:
                sign = dot(z, X[f[1]])
                assert sign > 0 or sign < 0
                axis = x if sign > 0 else [-v for v in x]
            grad = cross(axis, X[i])
            D = derivatives(e, f, T)
            for k, d in derivatives(e, f, W).items():
                a = coords.index(k)
                for h in range(3):
                    J[h][a] += w * grad[h] * D[k]
                L += w * abs(d)
                B += w * abs(d - D[k])
        rem = [(B + L * L / 2).upper() for h in range(3)]
        if i in planes:
            k, a, b, s = planes[i]
            n = 21 + 2 * k
            u, v = vals[n : n + 2]
            t = A(0, w.upper())
            axes = frame(X, a, b, s)
            D = planar(*axes, u, v)
            D1 = planar(*axes, u + t, v + t)
            for h in range(3):
                for f in range(2):
                    J[h][n + f] = w * D[f][h]
                    rem[h] += w * abs(D[f][h] - D1[f][h])
                rem[h] += 3 * w * L
        Y[i] = [Linear(a, v, c.upper()) for a, v, c in zip(X[i], J, rem)]
    for i in target:
        Y[i] = [Linear(a) for a in X[i]]
    return Y


def forces(Y):
    F = []
    for a in anchors:
        block = [Linear(A(0)) for _ in range(3)]
        for j in range(21):
            if a == j:
                continue
            u, v = Y[a], Y[j]
            t = dot(u, v)
            assert t.ball() < A(".7915")
            g = weight(t)
            for h in range(3):
                block[h] = block[h] + (v[h] - u[h] * t) * g
        F.extend(block)
    return F


def proposal(plan, X):
    # This floating point solve only chooses a trial polynomial.
    import numpy as np

    Y = boxes(plan, X, A(1) / 10000)
    B = np.array([[float(x) * 10000 for x in l.b] for l in forces(Y)])
    Q = np.array([[float(v) for v in x] for x in X])

    def jac(x, y):
        t = x @ y
        return (
            ((np.eye(3) - np.outer(x, x)) + (3 / (2 - 2 * t)) * np.outer(y - t * x, x))
            @ (np.eye(3) - np.outer(y, y))
            / (2 - 2 * t) ** 1.5
        )

    L = np.block([[jac(Q[a], Q[v]) for v in target] for a in anchors])
    return np.rint(-np.linalg.pinv(L, rcond=1e-8) @ B * 2**24).astype(int).tolist()


def trial(Y, X, J, w):
    for i, k in enumerate(target):
        z = X[k]
        B = [[w * v / 2**24 for v in row] for row in J[3 * i : 3 * i + 3]]
        proj = [dot(z, u) for u in zip(*B)]
        D = [[a - b * v for a, b in zip(row, proj)] for v, row in zip(z, B)]
        R = [sum(abs(x) for x in row).upper() for row in D]
        T = sum(q * q for q in R).upper()
        Y[k] = [Linear(v, row, (T * (abs(v) / 2 + r0 / 4)).upper()) for v, row, r0 in zip(z, D, R)]


def distance(plan, X, w, J):
    Y = boxes(plan, X, w)
    trial(Y, X, J, w)
    res = [v.ball() for v in forces(Y)]
    err = norm(res).upper()
    es = [norm(res[3 * i : 3 * i + 3]).upper() for i in range(4)]
    T = [[dot(Y[a], Y[v]).ball() for v in target] for a in anchors]

    def K(t):
        return (3 + t) / (2 * (2 - 2 * t).sqrt() ** 3)

    for i in range(4):
        assert T[i][i] > A(".44")
    eta = min(
        (
            A("4.65") * T[i][i]
            - A("1.4")
            - sum(K(T[i][j]) + K(T[j][i]) for j in range(4) if j != i) / 2
        ).lower()
        for i in range(4)
    )
    assert eta > 0
    delta = (2 * err / (eta + A(".1"))).upper()
    fixed = norm([v.width for i in kept for v in Y[i]]).upper()
    guess = norm([v.width for i in target for v in Y[i]]).upper()

    def g(t):
        return 1 / (2 - 2 * t).sqrt() ** 3

    rad = [delta] * 4
    for _ in range(36):
        rad = [t.min(delta).upper() for t in rad]

        def G(i):
            z = T[i][i]
            return g((z + A(".44").max(z - rad[i])) / 2).lower()

        def H(i, j):
            t = T[i][j]
            cap = A("-.30" if (i - j) % 4 == 2 else ".388")
            return ((K(t) + K((t + rad[j]).min(cap))) / 2).upper()

        m = min(
            (G(i) - sum(H(i, j) + H(j, i) for j in range(4) if j != i) / 2).lower()
            for i in range(4)
        )
        if m > 0:
            delta = delta.min(err / m).upper()
        rad = [
            rad[i].min((es[i] + sum(H(i, j) * rad[j] for j in range(4) if j != i)) / G(i)).upper()
            for i in range(4)
        ]
        delta = delta.min(norm(rad)).upper()
    print(
        "Upper bounds on trial shift, correction, retained shift, residual",
        *[q.str(10) for q in (guess, delta, fixed, err)],
    )
    return norm([delta + guess, fixed]).upper()


if __name__ == "__main__":
    ctx.prec = 256
    plan = chart()
    X = r.oriented(r.load("bridge/saddle.txt"), plan)
    import json

    dst = Path(__file__).with_name("trial.json")
    if "--save" in sys.argv:
        dst.write_text(json.dumps(proposal(plan, X), separators=(",", ":")) + "\n")
    J = json.loads(dst.read_text())
    assert len(J) == 12 and all(
        len(row) == 33 and all(type(t) is int for t in row) and row[31:] == [0, 0] for row in J
    )
    w = A(".00076")
    value = distance(plan, X, w, J)
    print("Aligned distance", value.str(11))
    assert value < A(".172")
    # Check every signed direction against direct geometric reconstruction.
    box = boxes(plan, X, w)
    v = encode(plan, X)
    for k in range(31):
        for sign in [1, -1]:
            x = v.copy()
            x[k] += sign * w
            Y = retained(plan, x)
            for i in kept:
                for q, f in zip(Y[i], box[i]):
                    assert abs(q - f.a - sign * f.b[k]) < f.c + A("1e-60")
    print("PASS 62 separate perturbations and simultaneous width .00076, distance below .172")
