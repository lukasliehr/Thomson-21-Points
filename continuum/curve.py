"""Entry from 39 products alone via angular velocities in a tree of faces."""

from export import *
from flint import arb as A, arb_mat as Mat, ctx

ctx.prec = 128


def dot(x, y):
    return sum(u * v for u, v in zip(x, y))


def cross(x, y):
    return [x[i - 2] * y[i - 1] - x[i - 1] * y[i - 2] for i in range(3)]


def unit(x):
    d = dot(x, x).sqrt()
    assert d > 0
    return [t / d for t in x]


def pair(u, v):
    return tuple(sorted([u, v]))


def skew(x):
    a, b, c = x
    return Mat([[0, -c, b], [c, 0, -a], [-b, a, 0]])


def frames(path):
    # Order the triangles so each new one adds a point at a previously used edge.
    perm = {int(j): p for j, p in json.loads((here / "final_maps.json").read_text()).items()}
    assert sorted(perm) == [3, 7, 8] and perm[8] == F["reference_to_record"]
    assert all(sorted(p) == list(range(21)) for p in perm.values())
    g = [edges_for(j, p) for j, p in perm.items()]
    fc = set(triangles(set.intersection(*g)))
    fs = [tuple(t) for t in json.loads((here / "net.json").read_text())]
    assert set(fs) <= fc and len(fs) == 19
    i, j, k = fs[0]
    dirs = [orient(E, fs[0]) for E in g]
    assert all(all(o[f] == dirs[0][f] for f in fc) for o in dirs)
    x = [unit([A(int(v)) for v in line.split()]) for line in (tree / path).read_text().splitlines()]
    pos = [dot(cross(x[a], x[b]), x[c]) for a, b, c in (dirs[0][f] for f in fc)]
    assert all(v > 0 for v in pos) or all(v < 0 for v in pos)
    known = {i, j}
    edges = [(i, j)]
    steps = []
    for f in fs:
        (k,) = set(f) - known
        a, b = sorted(set(f) - {k})
        assert (a, b) in edges
        s = dot(cross(x[a], x[b]), x[k])
        assert abs(s) > A(".1")
        steps.append((a, b, k, 1 if s > 0 else -1))
        edges += [pair(a, k), pair(b, k)]
        known.add(k)
    assert len(known) == 21 and len(set(edges)) == len(edges) == 39
    return x, edges, steps


def velocity(x, n, r, A0):
    # Return matrices mapping the vector of 39 changes to instantaneous derivatives.
    g = {e: G[e] + A(0, r) for e in E}

    def directed(i, j):
        return Mat([[t if i < j else -t] for t in n[pair(i, j)]])

    def rev(w, i, j):
        e = pair(i, j)
        return w - directed(i, j) * basis[e] / (1 - g[e] ** 2).sqrt()

    w = {}
    v = {}
    h = {}

    def setframe(i, j, u):
        w[i, j] = u
        w[j, i] = rev(u, i, j)
        e = pair(i, j)
        assert e not in h
        h[e] = -skew(n[e]) * u

    i, j = E[0]
    setframe(i, j, A0)
    v[i] = -skew(x[i]) * w[i, j]
    v[j] = -skew(x[j]) * w[j, i]
    for i, j, k, s in steps:
        for a, b, sign in [(i, j, s), (j, i, -s)]:
            e, f, t = pair(a, b), pair(a, k), pair(b, k)
            u, p, q = g[e], g[f], g[t]
            a0, b0, c0 = G[e], G[f], G[t]
            D0 = 1 + 2 * a0 * b0 * c0 - a0 * a0 - b0 * b0 - c0 * c0
            D = D0 + A(0, 2 * r * (abs(u - p * q) + abs(p - u * q) + abs(q - u * p)).upper())
            assert D > 0
            ang = (
                (
                    basis[e] * ((p - q * u) / (1 - u * u))
                    + basis[f] * ((u - q * p) / (1 - p * p))
                    - basis[t]
                )
                * sign
                / D.sqrt()
            )
            setframe(a, k, w[a, b] + Mat([[z] for z in x[a]]) * ang)
        v[k] = -skew(x[k]) * w[k, i]
    return v, h


def stack(v):
    return Mat([r for i in range(21) for r in v[i].tolist()])


def setup(path):
    global X, E, steps, G, N, basis, C, H0
    X, E, steps = frames(path)
    G = {e: dot(X[e[0]], X[e[1]]) for e in E}
    N = {e: unit(cross(X[e[0]], X[e[1]])) for e in E}

    def coordinate(e):
        return Mat([[int(t == e) for t in E]])

    basis = {e: coordinate(e) for e in E}
    L = Mat([r for x in X for r in (-skew(x)).tolist()])
    # Use the midpoint only to propose a fixed real rotation for each input direction.
    C = -(L.transpose() * L).inv() * L.transpose() * stack(velocity(X, N, A(0), Mat(3, 39))[0])
    C = Mat([[t.mid() for t in row] for row in C.tolist()])
    D = stack(velocity(X, N, A(0), C)[0])
    H0 = D.transpose() * D


def box(c, v, r):
    return {
        i: [u + A(0, r * sum(abs(z).upper() for z in row)) for u, row in zip(c[i], m.tolist())]
        for i, m in v.items()
    }


def limit(r):
    # The first enclosures cover all unit vectors. Every contraction is a
    # fresh bound by integration on the complete parameter segment.
    x = {i: [A(0, 1)] * 3 for i in range(21)}
    n = {e: [A(0, 1)] * 3 for e in E}
    for _ in range(6):
        v, h = velocity(x, n, r, C)
        x = box(X, v, r)
        n = box(N, h, r)
    J = stack(velocity(x, n, r, C)[0])
    H = J.transpose() * J
    return min(
        (charge + sum(abs(a).upper() for a in (H - H0).entries())).upper(),
        sum(abs(a).upper() for a in H.entries()).upper(),
    ).sqrt()


def distance(width, parts):
    return (
        sum(limit(A(width) * k / (10**6 * parts)) for k in range(1, parts + 1))
        * width
        / (parts * 10**6)
    )


def diagonal(vals):
    global charge
    assert len(vals) == 39 and min(vals) > 0
    charge = A(sum(vals)) / 1000
    # Positive LDL pivots prove diag(vals/1000)-H0 positive definite.
    m = [[A(vals[i]) / 1000 * (i == j) - H0[i, j] for j in range(39)] for i in range(39)]
    for i in range(39):
        assert m[i][i] > 0
        for j in range(i + 1, 39):
            c = m[j][i] / m[i][i]
            for k in range(i + 1, j + 1):
                m[j][k] -= c * m[k][i]


paths = ["local/reference.txt", "bridge/saddle.txt", "push/stationary/second.txt"]


def verify():
    data = json.loads((here / "diags.json").read_text())
    for path, diag, w, t in zip(
        paths, data, [3900, 4500, 3400], [".17399", ".20999", ".14999"], strict=True
    ):
        setup(path)
        assert all(type(v) == int for v in diag)
        diagonal(diag)
        d = distance(w, 16)
        assert d < A(t)
        print(
            "PASS",
            path,
            "39-product radius",
            w,
            "millionths, aligned distance below",
            t,
            "upper",
            d.upper(),
        )


if __name__ == "__main__":
    verify()
