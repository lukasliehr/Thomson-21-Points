"""Width test on the 33 contact products via rotations and three force residuals."""

if __package__:
    from .inverse import *
else:
    from inverse import *
from core.turns import derivatives
from itertools import permutations
from collections import defaultdict, deque


class Linear:
    # f0 + sum coeff[i] eps[i] + error, eps[i] in [-1,1].
    def __init__(self, a, b=None, c=None):
        self.a = a
        self.b = b if b is not None else [A(0)] * 33
        self.c = c if c is not None else A(0)
        self.width = (sum(abs(v) for v in self.b) + self.c).upper()

    def __add__(self, z):
        if not isinstance(z, Linear):
            z = Linear(z)
        return Linear(
            self.a + z.a, [q + p for q, p in zip(self.b, z.b, strict=True)], (self.c + z.c).upper()
        )

    __radd__ = __add__

    def __neg__(self):
        return Linear(-self.a, [-q for q in self.b], self.c)

    def __sub__(self, z):
        return self + (-z)

    def __mul__(self, z):
        if not isinstance(z, Linear):
            z = Linear(z)
        v = (abs(self.a) * z.c + abs(z.a) * self.c + self.width * z.width).upper()
        return Linear(
            self.a * z.a, [self.a * p + z.a * q for q, p in zip(self.b, z.b, strict=True)], v
        )

    def ball(self):
        return self.a + A(0, self.width)


def weight(z):
    h = 1 / (2 - 2 * z.a).sqrt()
    k = 1 / (2 - 2 * (z.a + z.width)).sqrt()
    return Linear(
        h**3, [3 * h**5 * v for v in z.b], (3 * h**5 * z.c + 15 * k**7 * z.width**2 / 2).upper()
    )


def retain(plan, X, w):
    # Frames are directed. A reversal changes arc length and a turn changes a face angle.
    arcs = defaultdict(list)
    for t in plan["steps"]:
        for i, j, k in permutations(t):
            arcs[i, j].extend([(j, i), (i, k)])
    source = tuple(plan["steps"][0][:2])
    paths = {source: [source]}
    todo = deque(paths)
    while todo:
        e = todo.popleft()
        for f in arcs[e]:
            if f not in paths:
                paths[f] = paths[e] + [f]
                todo.append(f)
    coords = list(map(tuple, plan["coordinates"]))
    T = {e: dot(X[e[0]], X[e[1]]) for e in coords}
    W = {e: T[e] + A(0, w.upper()) for e in coords}
    assert all(dot(cross(X[i], X[j]), X[k]) > 0 for i, j, k in plan["steps"])
    Y = {}
    for i in rest:
        path = min((p for e, p in paths.items() if e[0] == i), key=len)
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
                n = coords.index(k)
                for h in range(3):
                    J[h][n] += w * grad[h] * D[k]
                L += w * abs(d)
                B += w * abs(d - D[k])
        Y[i] = [Linear(a, v, (B + L * L / 2).upper()) for a, v in zip(X[i], J, strict=True)]
    for i in removed:
        Y[i] = [Linear(v) for v in X[i]]
    return Y


def radius(plan, X, w):
    Y = retain(plan, X, w)
    D = [norm([q.ball() - q.a for q in Y[i]]).upper() for i in range(21)]
    residual = []
    contacts = []
    L = [[A(0)] * 3 for _ in range(3)]

    def K(t):
        return ((3 + t) / 2 / (2 - 2 * t).sqrt() ** 3).upper()

    for i, a in enumerate(anchors):
        F = [Linear(A(0)) for _ in range(3)]
        for j in range(21):
            if a == j:
                continue
            u, v = Y[a], Y[j]
            t = dot(u, v)
            h = weight(t)
            assert t.ball() < A(".7915")
            if j in removed and j != removed[i]:
                cap = A(".44" if (a, j) == (0, 2) else ".02")
                assert t.ball() < cap
                L[i][removed.index(j)] = cap
            if j == removed[i]:
                assert t.ball() > A(".44")
                contacts.append(t.ball())
            for k in range(3):
                F[k] = F[k] + (v[k] - u[k] * t) * h
        residual.append(norm([v.ball() for v in F]).upper())
    assert contacts[0] + contacts[1] + A(".75") * contacts[2] > A("1.89")
    for sweep in range(14):
        M = [[A(0)] * 3 for _ in range(3)]
        delta = []
        for i, (a, k) in enumerate(zip(anchors, removed)):
            s = contacts[i]
            low = A(".44") if not sweep else A(".44").max(s - D[k])
            R = ((2 - s - low).sqrt() ** 3).upper()
            delta.append((R * residual[i]).upper())
            for j, h in enumerate(removed):
                if j == i:
                    continue
                q = L[i][j]
                if sweep:
                    q = q.min(dot(Y[a], Y[h]).ball() + D[h])
                M[i][j] = (R * (K(q) + K(dot(Y[a], Y[h]).ball())) / 2).upper()
        x, y, z = M
        det = (
            1 - x[1] * y[0] - x[2] * z[0] - y[2] * z[1] - x[1] * y[2] * z[0] - x[2] * y[0] * z[1]
        ).max(A(".317"))
        for i, k in enumerate(removed):
            j, l = (i + 1) % 3, (i + 2) % 3
            # Bound diagonal adjugate terms by 1. No lower estimates of M are needed.
            rad = (
                delta[i]
                + (M[i][j] + M[i][l] * M[l][j]) * delta[j]
                + (M[i][l] + M[i][j] * M[j][l]) * delta[l]
            )
            t = (rad / det).upper()
            D[k] = t if not sweep else D[k].min(t).upper()
    return sum(v * v for v in D).sqrt().upper()


if __name__ == "__main__":
    ctx.prec = 192
    plan = chart()
    X = r.oriented(r.load("bridge/saddle.txt"), plan)
    assert all(dot(cross(X[i], X[j]), X[k]) > 0 for i, j, k in plan["steps"])
    z = radius(plan, X, A(".00070"))
    print("Width .00070 on the 33 products gives aligned distance below", z.str(8))
    assert z < A(".234")
    print("PASS 33-product width entry using the .24499 aligned criterion")
