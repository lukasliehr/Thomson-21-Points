"""Transport products along a chain of oriented contact triangles."""

if __package__:
    from . import forces as r
else:
    import forces as r

from itertools import permutations
from collections import defaultdict, deque

A, dot, cross, edge = r.A, r.dot, r.cross, r.edge


def walk(plan, i, j):
    adj = defaultdict(list)
    for a, b, c in plan["steps"]:
        for v, w, x in permutations((a, b, c)):
            adj[v, w].extend([(w, v), (v, x)])
    paths = {e: [e] for e in adj if e[0] == i}
    todo = deque(paths)
    while todo:
        e = todo.popleft()
        if e[0] == j:
            return paths[e]
        for f in adj[e]:
            if f not in paths:
                paths[f] = paths[e] + [f]
                todo.append(f)
    raise ValueError("no frame path")


def derivatives(e, f, T):
    a, b = e
    h = edge(a, b)
    t = T[h]
    if f == (b, a):
        return {h: -1 / (1 - t * t).sqrt()}
    assert f[0] == a and f[1] != b
    u, v = edge(a, f[1]), edge(b, f[1])
    p, q = T[u], T[v]
    H = (1 + 2 * t * p * q - t * t - p * p - q * q).sqrt()
    assert H > 0
    return {h: (p - t * q) / ((1 - t * t) * H), u: (t - p * q) / ((1 - p * p) * H), v: -1 / H}


def bound(plan, X, widths, i, j):
    """Signed linear coefficients and a uniform remainder around X."""
    path = walk(plan, i, j)
    coord = set(map(tuple, plan["coordinates"]))
    T = {e: dot(X[e[0]], X[e[1]]) for e in coord}
    W = {e: T[e] + A(0, widths[e].upper()) for e in T}
    axis_grad = cross(X[j], X[i])
    coef = defaultdict(lambda: A(0))
    total = err = A(0)
    for e, f in zip(path, path[1:]):
        x, y = X[e[0]], X[e[1]]
        z = cross(x, y)
        if f == e[::-1]:
            axis = [v / r.norm(z) for v in z]
        else:
            sign = dot(z, X[f[1]])
            assert sign > 0 or sign < 0
            axis = x if sign > 0 else [-v for v in x]
        g = dot(axis_grad, axis)
        central = derivatives(e, f, T)
        for k, d in derivatives(e, f, W).items():
            coef[k] += g * central[k]
            total += abs(d) * widths[k]
            err += abs(g) * abs(d - central[k]) * widths[k]
    return dict(coef), (err + total * total / 2).upper()


def check():
    r.ctx.prec = 288
    plan = r.chart()
    X = r.oriented(r.load("bridge/saddle.txt"), plan)
    assert all(dot(cross(X[a], X[b]), X[c]) > 0 for a, b, c in plan["steps"])
    coords = list(map(tuple, plan["coordinates"]))
    T = {e: dot(X[e[0]], X[e[1]]) for e in coords}
    # Regression test of signed axes and all input derivatives.
    step = A("1e-22")
    for e in T:
        Y = r.build(plan, [T[f] + (step if e == f else 0) for f in coords])
        for i, j in [(9, 13), (13, 19)]:
            widths = {k: step if k == e else A(0) for k in T}
            c, err = bound(plan, X, widths, i, j)
            residual = dot(Y[i], Y[j]) - dot(X[i], X[j]) - step * c.get(e, A(0))
            assert abs(residual) < A("1e-40") and abs(residual) < err + A("1e-65")
    print("PASS 70 signed perturbations of the two recovered spoke products")
    for w, B, A0 in [(".00046", ".629", ".658"), (".00107", ".619", ".648")]:
        widths = {e: A(w) for e in T}
        for e, floor in [((8, 14), B), ((3, 12), A0)]:
            orbit = {edge(p[e[0]], p[e[1]]) for p in r.previous["permutations"]}
            assert len(orbit) == 8
            for i, j in sorted(orbit):
                if (i, j) in T:
                    assert T[i, j] - widths[i, j] > A(floor)
                    continue
                assert (i, j) in [(9, 13), (13, 19)]
                c, err = bound(plan, X, widths, i, j)
                linear = sum(abs(v) * widths[f] for f, v in c.items())
                lo = dot(X[i], X[j]) - err - linear
                print(
                    w,
                    i,
                    j,
                    "linear",
                    linear.upper().str(7),
                    "remainder",
                    err.str(7),
                    "lower",
                    lo.lower().str(10),
                )
                assert lo > A(floor)
        print("PASS 35 product widths", w, "imply all 16 floors", B, A0)


if __name__ == "__main__":
    check()
