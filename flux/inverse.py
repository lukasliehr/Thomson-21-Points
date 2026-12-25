"""Unique three-point recovery and the residuals in 33 contact products."""

import json, sys
from itertools import combinations
from math import comb
from fractions import Fraction as Q
from pathlib import Path

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import forces as r
from core.forces import A, ctx, norm, diff, dot, cross, edge

if not __debug__:
    raise SystemExit("enable assertions")

anchors = [0, 9, 20]
removed = [4, 2, 17]
rest = sorted(set(range(21)) - set(removed))


def check_constants():
    # Bound the cross derivatives, then symmetrize the first two diagonal products.
    x, y = Q(".551"), Q("1.452")
    for s, M in [(Q(".02"), x), (Q(".44"), y)]:
        assert (3 + s) ** 2 < 4 * M * M * (2 - 2 * s) ** 3
    assert 2 - 2 * Q(".7915") == Q(".417")
    assert Q(".645") ** 2 < Q(".417")
    assert (2 - 2 * Q(".44")) ** 3 < Q("1.186") ** 2
    assert x * x * Q("1.186") < 2 * Q(".417") * Q(".645") * x * y
    from flint import fmpq as B, fmpq_poly

    t = fmpq_poly([B(44, 100), B(3515, 10000)])
    u = B(35, 100) + B(75, 100) * t
    v = 2 - 2 * t
    x, y = B(551, 1000), B(1452, 1000)
    p = x * y * u**3 + x * x * (u * (u + 1) + (x + y) * u**3) * v * (1 + v) / 2
    assert p.degree() == 5
    beta = [sum(p[k] * comb(i, k) / comb(5, k) for k in range(i + 1)) for i in range(6)]
    assert max(beta) < B(988, 1000)
    # One reconstruction can be a guess much closer to the table.
    u = B(23, 100) + B(75, 100) * t
    p = x * y * u**3 + x * x * (u * (u + 1) + (x + y) * u**3) * v * (1 + v) / 2
    tighter = [sum(p[k] * comb(i, k) / comb(5, k) for k in range(i + 1)) for i in range(6)]
    assert max(tighter) < B(683, 1000)
    print("Second upper bounds", [int((b * 10**6).ceil()) for b in tighter])
    assert Q(".988") < Q(".996") ** 3
    print("PASS Bernstein upper numerators in millionths", [int((b * 10**6).ceil()) for b in beta])


def chart():
    old = json.loads((tree / "joint/chart.json").read_text())
    faces = {tuple(sorted(f)): tuple(f) for f in old["faces"]}
    C = set(map(tuple, r.previous["graph"]))
    skip = {(0, 15, 18), (7, 10, 12), (8, 14, 20)}
    F = sorted(
        f
        for f in faces
        if not set(f) & set(removed) and set(combinations(f, 2)) <= C and f not in skip
    )
    first = (9, 14, 19)
    path = [first]
    seen = set(first)
    for g in path:
        for h in F:
            if len(set(h) & set(g)) == 2 and len(set(h) - seen) == 1:
                path.append(h)
                seen.update(h)
    assert seen == set(rest) and len(path) == 16
    i, j, k = faces[first]
    seen = {i, j}
    coords = [edge(i, j)]
    steps = []
    for h in path:
        f = faces[h]
        (v,) = set(f) - seen
        a, b = [f[(f.index(v) + d) % 3] for d in (1, 2)]
        assert edge(a, b) in coords and a in seen and b in seen
        steps.append((a, b, v))
        coords.extend((edge(a, v), edge(b, v)))
        seen.add(v)
    assert len(set(coords)) == len(coords) == 33 and set(coords) <= C
    assert set(edge(a, b) for a, b in zip(anchors, removed)) <= C
    for p in r.previous["permutations"]:
        signs = set()
        for a, b, v in steps:
            f = (p[a], p[b], p[v])
            g = faces[tuple(sorted(f))]
            signs.add(f in [g, g[1:] + g[:1], g[2:] + g[:2]])
        assert len(signs) == 1
    gauges = [14, 19]
    assert set(gauges).isdisjoint(anchors) and tuple(gauges) in C
    eq = [
        (i, min(w for w in rest if edge(i, w) in C)) for i in range(21) if i not in gauges + anchors
    ]
    assert len(eq) == 16
    return dict(
        coordinates=coords, steps=steps, unknowns=removed, anchors=anchors, gauges=gauges, torque=eq
    )


def predicted(X):
    # This proposal is optional. Only its full-box force residual enters the bound.
    G = {i: [A(0)] * 3 for i in removed}
    for _ in range(48):
        nextG = {}
        for i, a in zip(removed, anchors):
            x = X[a]
            L = [r.term(x, X[j], ".7915") for j in rest if j != a]
            L += [r.term(x, G[j], ".44" if (a, j) == (0, 2) else ".02") for j in removed if j != i]
            f = [sum(c) for c in zip(*L)]
            s = 1 - 4 / (1 + (1 + 64 * norm(f) ** 2).sqrt())
            v = [
                (s * b - (2 - 2 * s).nonnegative_part().sqrt() ** 3 * y).mid() for b, y in zip(x, f)
            ]
            if not norm(v) > 0:
                return None
            nextG[i] = [b / norm(v) for b in v]
        G = nextG
    return G


def force(X, i):
    def bounded(x, y):
        t = dot(x, y).max(A(-1)).min(A(".7915"))

        # Evaluate both endpoints. Cubing a very wide interval before
        # inverting it can introduce a spurious zero in the denominator.
        def slope(v):
            return 1 / (2 - 2 * v).sqrt() ** 3

        g = slope(t.lower()).union(slope(t.upper()))
        return [g * (b - t * a) for a, b in zip(x, y)]

    L = [bounded(X[i], X[j]) for j in range(21) if j != i]
    return [sum(c) for c in zip(*L)]


def recover(plan, values):
    """Enclosures for admissible stationary completions. Values are 33 Arb balls."""
    X = r.build(plan, values)
    # Triangle boxes can wrap many times over a full event. Each coordinate
    # of a unit vector stays in [-1,1], which also keeps chord bounds finite.
    for i, x in X.items():
        X[i] = [
            q.max(A(-1)).min(A(1)) if q.is_finite() and q.abs_upper() < 1000 else A(0, 1) for q in x
        ]
    wide = {i: [A(0, 1)] * 3 for i in removed}
    G = predicted(r.build(plan, [v.mid() for v in values]))
    if G is None:
        return {**X, **wide}
    Z = {**X, **G}
    t = [dot(X[a], G[k]) for a, k in zip(anchors, removed)]
    if not all(A(".44") <= s and s < A(".7915") for s in t) or not t[0] + t[1] + A(".75") * t[
        2
    ] > A("1.65"):
        return {**X, **wide}
    for a, i in zip(anchors, removed):
        for j in removed:
            if i != j and not dot(X[a], G[j]) < A(".44" if (a, j) == (0, 2) else ".02"):
                return {**X, **wide}
    # One point is the admissible solution, the other is the proposal. Their
    # averages satisfy the sum test. Bound each factor by the individual floor.
    R = [((2 - A(".44") - s).sqrt() ** 3).upper() for s in t]
    rhs = [(q * norm(force(Z, a))).upper() for q, a in zip(R, anchors)]
    M = [
        [v * A("1.452" if i == 0 and j == 1 else ".551") if i != j else A(0) for j in range(3)]
        for i, v in enumerate(R)
    ]
    x, y, z = M
    floor = A(".317") if t[0] + t[1] + A(".75") * t[2] > A("1.89") else A(".012")
    det = (
        1 - x[1] * y[0] - x[2] * z[0] - y[2] * z[1] - x[1] * y[2] * z[0] - x[2] * y[0] * z[1]
    ).max(floor)
    for i, k in enumerate(removed):
        j, l = (i + 1) % 3, (i + 2) % 3
        v = rhs[i] + (M[i][j] + M[i][l] * M[l][j]) * rhs[j] + (M[i][l] + M[i][j] * M[j][l]) * rhs[l]
        rad = (v / det).upper()
        X[k] = [q + A(0, rad) for q in G[k]] if rad < 2 else wide[k]
    return X


def residuals(plan, X):
    H = {i: cross(X[i], force(X, i)) for i in range(21) if i not in anchors}
    out = []
    for i, j in plan["torque"]:
        out.extend((dot(H[i], X[j]), dot(H[i], cross(X[i], X[j]))))
    i, j = plan["gauges"]
    out.append(dot(H[i], cross(X[i], X[j])))
    assert len(out) == 33
    return out


def save(path, data):
    s = json.dumps(data, separators=(",", ":")) + "\n"
    if "--save" in sys.argv:
        path.write_text(s)
    else:
        assert path.read_text() == s


def check():
    ctx.prec = 448
    check_constants()
    r.constants()
    plan = chart()
    save(here / "force33.json", plan)
    print("PASS 33 contact products, 16 oriented triangles and 33 torque equations")
    for name in ["bridge/saddle.txt", "local/reference.txt"]:
        X = r.oriented(r.load(name), plan)
        assert all(dot(cross(X[i], X[j]), X[k]) > 0 for i, j, k in plan["steps"])
        v = [dot(X[i], X[j]) for i, j in plan["coordinates"]]
        Y = recover(plan, v)
        err = max(norm(diff(X[k], Y[k])).upper() for k in range(21))
        print(name, "max coordinate vector error enclosure", err.str(6))
        assert err.is_finite()
        assert err < A("1e-8")
        assert all(abs(q) < A("1e-6") for q in residuals(plan, Y))
        if name == "bridge/saddle.txt":
            Y = recover(plan, [u + A(0, "1e-7") for u in v])
            h = sum(norm(diff(X[i], Y[i])) ** 2 for i in range(21)).nonnegative_part().sqrt()
            assert h < A(".10")
            print("Width 1e-7, aligned distance below", h.upper().str(7))
    print("PASS reconstruction controls")


if __name__ == "__main__":
    check()
