"""Stationary reconstruction from 21 contact products and five planar coordinate pairs."""

if __package__:
    from . import four
else:
    import four
from core import forces as r
from core.forces import A, ctx, norm, diff, dot, cross, edge
from flux.inverse import force, save
from itertools import combinations

here = four.here
target = four.targets
anchors = four.sources
ta = four.ta
kept = sorted(set(range(21)) - set(target))
modes = [(17, 0, 1, -1), (6, 15, 0, 1), (7, 12, 5, 1), (16, 13, 2, 1), (20, 14, 1, 1)]


def chart():
    C = ta.C
    for p in ta.groups:
        s = [anchors.index(p[i]) for i in anchors]
        assert [p[j] for j in target] == [target[k] for k in s]
        assert all((s[i] + 2) % 4 == s[(i + 2) % 4] for i in range(4))
    eye = set(kept) - {v for v, a, b, sign in modes}
    faces = {tuple(sorted(f)): tuple(f) for f in ta.chart["faces"]}
    F = sorted(f for f in faces if set(f) <= eye and set(combinations(f, 2)) <= C)
    path = [(0, 1, 18)]
    visited = set(path[0])
    for h in path:
        for f in F:
            if len(set(f) & set(h)) == 2 and len(set(f) - visited) == 1:
                path.append(f)
                visited.update(f)
    assert eye == visited and len(path) == 10
    i, j, k = faces[path[0]]
    coords = [edge(i, j)]
    steps = []
    seen = {i, j}
    for h in path:
        f = faces[h]
        (v,) = set(f) - seen
        a, b = [f[(f.index(v) + d) % 3] for d in [1, 2]]
        assert a in seen and b in seen and edge(a, b) in coords
        steps.append((a, b, v))
        coords.extend((edge(a, v), edge(b, v)))
        seen.add(v)
    assert len(set(coords)) == len(coords) == 21 and set(coords) <= C
    assert {edge(a, v) for a, v in zip(anchors, target, strict=True)} <= C
    B = four.focus.old["envelope"]
    for v, a, b, sign in modes:
        assert sign in [1, -1] and a in eye and b in eye and edge(a, b) in C
        l, h = B[four.slot(a, v)]
        assert (
            l >= 440000 and (1000000 - l) * 10**6 <= 624**2 * (1000000 + l)
            if sign == 1
            else h <= 20000 and (1000000 + h) * 10**6 <= 1021**2 * (1000000 - h)
        )
    gauges = [0, 1]
    assert set(gauges).isdisjoint(anchors) and tuple(gauges) in C
    eq = [
        (i, min(j for j in kept if edge(i, j) in C))
        for i in range(21)
        if i not in anchors and i not in gauges
    ]
    assert len(eq) == 15
    return dict(
        coordinates=coords,
        steps=steps,
        planes=modes,
        anchors=anchors,
        unknowns=target,
        gauges=gauges,
        torque=eq,
    )


def frame(X, a, b, sign):
    x = [sign * v for v in X[a]]
    t = dot(X[b], x)
    y = [(v - t * w) / (1 - t * t).max(A(".373")).sqrt() for v, w in zip(X[b], x)]
    return x, y, cross(x, y)


def encode(plan, X):
    values = [dot(X[i], X[j]) for i, j in plan["coordinates"]]
    for v, a, b, s in plan["planes"]:
        x, y, z = frame(X, a, b, s)
        values.extend(dot(X[v], e) / (1 + dot(X[v], x)) for e in [y, z])
    return values


def retained(plan, values):
    assert len(values) == 31
    X = r.build(plan, values[:21])
    for n, (v, a, b, s) in enumerate(plan["planes"]):
        x, y, z = frame(X, a, b, s)
        u, w = values[21 + 2 * n : 23 + 2 * n]
        q = (u * u + w * w).nonnegative_part()
        X[v] = [((1 - q) * h + 2 * u * f + 2 * w * g) / (1 + q) for h, f, g in zip(x, y, z)]
    return X


def bounds(plan, box):
    out = [list(box[four.slot(*e)]) for e in plan["coordinates"]]
    for v, a, b, s in plan["planes"]:
        m = 624000 if s == 1 else 1021000
        out.extend([[-m, m], [-m, m]])
    return out


def predicted(X):
    G = {v: [A(0)] * 3 for v in target}
    for _ in range(64):
        out = {}
        for i, (a, k) in enumerate(zip(anchors, target)):
            x = X[a]
            terms = [r.term(x, X[j], ".7915") for j in kept if j != a]
            terms += [
                r.term(x, G[v], "-.30" if (j - i) % 4 == 2 else ".388")
                for j, v in enumerate(target)
                if v != k
            ]
            F = [sum(q) for q in zip(*terms)]
            s = 1 - 4 / (1 + (1 + 64 * norm(F) ** 2).sqrt())
            y = [
                (s * c - (2 - 2 * s).nonnegative_part().sqrt() ** 3 * u).mid() for c, u in zip(x, F)
            ]
            l = norm(y)
            if not l.is_finite() or not l > 0:
                return None
            out[k] = [w / l for w in y]
        G = out
    return G


def floor(Z):
    t = [[dot(Z[a], Z[v]) for v in target] for a in anchors]

    def K(t):
        return (3 + t) / (2 * (2 - 2 * t).sqrt() ** 3)

    vals = []
    for i in range(4):
        if not A(".44") <= t[i][i] < A(".7915"):
            return None
        for j in range(4):
            if i != j and not t[i][j] < A("-.3" if (i - j) % 4 == 2 else ".388"):
                return None
        vals.append(
            A("4.65") * t[i][i]
            - A("1.4")
            - sum(K(t[i][j]) + K(t[j][i]) for j in range(4) if j != i) / 2
        )
    val = min(w.lower() for w in vals)
    return val if val > 0 else None


def recover(plan, values):
    X = retained(plan, values)
    for k, Y in X.items():
        X[k] = [
            a.max(A(-1)).min(A(1)) if a.is_finite() and a.abs_upper() < 1000 else A(0, 1) for a in Y
        ]
    wide = {j: [A(0, 1)] * 3 for j in target}
    G = predicted(retained(plan, [v.mid() for v in values]))
    if G is None:
        return {**X, **wide}
    Z = {**X, **G}
    eta = floor(Z)
    if eta is None:
        return {**X, **wide}
    err = norm([v for a in anchors for v in force(Z, a)])
    rad = (2 * err / (A(".100") + eta)).upper()
    if not rad < 2:
        return {**X, **wide}
    return {**X, **{k: [w + A(0, rad) for w in y] for k, y in G.items()}}


def residuals(plan, X):
    H = {i: cross(X[i], force(X, i)) for i in range(21) if i not in anchors}
    out = []
    for i, j in plan["torque"]:
        out.extend((dot(H[i], X[j]), dot(H[i], cross(X[i], X[j]))))
    i, j = plan["gauges"]
    out.append(dot(H[i], cross(X[i], X[j])))
    assert len(out) == 31
    return out


def test():
    ctx.prec = 320
    r.constants()
    plan = chart()
    save(here / "force31.json", plan)
    print("PASS 21 contacts and five planar pairs, 31 torque tests")
    for name in ["bridge/saddle.txt", "local/reference.txt"]:
        X = r.oriented(r.load(name), plan)
        assert all(dot(cross(X[i], X[j]), X[k]) > 0 for i, j, k in plan["steps"])
        v = encode(plan, X)
        Y = retained(plan, v)
        assert all(norm(diff(X[k], Y[k])) < A("1.e-70") for k in kept)
        assert floor(X) > A(".10")
        print("PASS retained vectors to 1e-70 and trial bound", name, float(floor(X)))
    v = [s + A(0, "1e-13") for s in v]
    T = recover(plan, v)
    assert all(norm(diff(T[k], X[k])) < A(".0001") for k in range(21))
    assert all(z.contains(0) for z in residuals(plan, T))
    for j in range(31):
        u = v.copy()
        u[j] += A(".0001")
        Y = recover(plan, u)
        assert any(z > 0 or z < 0 for z in residuals(plan, Y)), j
    vals = [A(l).union(A(h)) / 10**6 for l, h in bounds(plan, four.focus.old["envelope"])]
    T = recover(plan, vals)
    assert all(v.is_finite() for v in residuals(plan, T))
    print("PASS reference box, all 31 perturbations rejected, wide input finite")


if __name__ == "__main__":
    test()
