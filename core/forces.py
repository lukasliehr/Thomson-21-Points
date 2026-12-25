"""Stationarity at 0 and 6 eliminates points 5 and 17 on the old 63-row cover."""

from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json, sys

from flint import arb as A, ctx

if not __debug__:
    raise SystemExit("enable assertions")

here = Path(__file__).resolve().parent
tree = here.parent
pairs = list(combinations(range(21), 2))
anchor = {5: 0, 17: 6}
rest = sorted(set(range(21)) - anchor.keys())
previous = json.loads((tree / "joint/events.json").read_text())
box = dict(zip(pairs, previous["envelope"], strict=True))


def edge(i, j):
    return (i, j) if i < j else (j, i)


def chart():
    # Build only from the older oriented faces. No quadrilateral is split here.
    C = set(map(tuple, previous["graph"]))
    old = json.loads((tree / "joint/chart.json").read_text())
    faces = {tuple(sorted(f)): tuple(f) for f in old["faces"]}
    F = sorted(f for f in faces if not anchor.keys() & set(f) and set(combinations(f, 2)) <= C)
    # This subtree reads both representative edges and 14 of the 16
    # products constrained by the two sufficient floor tests directly.
    skip = {(0, 1, 18), (1, 2, 9), (2, 9, 13), (6, 8, 15), (9, 13, 19), (9, 14, 19), (13, 16, 19)}
    F = [f for f in F if f not in skip]
    first = (4, 10, 15)
    seen = set(first)
    path = [first]
    for g in path:
        for h in F:
            if len(set(h) & set(g)) == 2 and len(set(h) - seen) == 1:
                path.append(h)
                seen.update(h)
    assert seen == set(rest) and len(path) == 17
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
    assert len(set(coords)) == len(coords) == 35 and set(coords) <= C
    pivots = {(3, 12), (8, 14)}
    S = {edge(p[i], p[j]) for p in previous["permutations"] for i, j in pivots}
    assert pivots <= set(coords) and len(S) == 16 and S - set(coords) == {(9, 13), (13, 19)}
    assert len(previous["permutations"]) == 8
    for p in previous["permutations"]:
        assert sorted(p) == list(range(21))
        assert all(box[edge(p[a], p[b])] == box[a, b] for a, b in pairs)
        signs = set()
        for a, b, v in steps:
            f = (p[a], p[b], p[v])
            g = faces[tuple(sorted(f))]
            signs.add(f in [g, g[1:] + g[:1], g[2:] + g[:2]])
        assert len(signs) == 1
    assert all(440000 <= box[e][0] and box[e][1] <= 791500 for e in coords)
    assert all(h <= 791500 for l, h in box.values())
    for i, a in anchor.items():
        assert box[edge(i, a)][0] >= 440000
        assert box[edge(other(i), a)][1] <= 20000
    i, j, _ = steps[0]
    gauges = [i, j]
    assert set(gauges).isdisjoint(anchor.values()) and edge(i, j) in C
    torque = []
    for v in range(21):
        if v not in gauges and v not in anchor.values():
            a = min(w for w in rest if edge(v, w) in C)
            assert box[edge(v, a)][0] >= 440000
            torque.append((v, a))
    assert len(torque) == 17
    return dict(
        coordinates=coords,
        steps=steps,
        unknowns=list(anchor),
        anchors=list(anchor.values()),
        gauges=gauges,
        torque=torque,
    )


def constants():
    for t, p, q in product([Q(".44"), Q(".7915")], repeat=3):
        assert 1 - t * t > Q(".373") and 1 + 2 * t * p * q - t * t - p * p - q * q > Q(".104")
    cap = Q(".02")
    D2 = (1 + Q(9, 4) / (1 - cap) ** 2) / (2 - 2 * cap) ** 3
    assert D2 * (2 - 2 * Q(".44")) ** 3 < Q(".80") ** 2
    assert D2 * (2 - 2 * Q(".521")) ** 3 < Q(".63") ** 2


def other(i):
    (j,) = anchor.keys() - {i}
    return j


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def cross(x, y):
    return [x[i - 2] * y[i - 1] - x[i - 1] * y[i - 2] for i in range(3)]


def norm(x):
    return sum(a * a for a in x).nonnegative_part().sqrt()


def diff(x, y):
    return [a - b for a, b in zip(x, y, strict=True)]


def load(name):
    raw = (tree / name).read_text().splitlines()
    X = [list(map(A, map(int, row.split()))) for row in raw]
    return [[u / norm(x) for u in x] for x in X]


def oriented(X, plan):
    i, j, k = plan["steps"][0]
    x = X[i]
    y = diff(X[j], [v * dot(x, X[j]) for v in x])
    y = [v / norm(y) for v in y]
    z = cross(x, y)
    if dot(z, X[k]) < 0:
        z = [-v for v in z]
    assert dot(z, X[k]) > 0
    return [[dot(v, d) for d in [x, y, z]] for v in X]


def build(plan, values):
    """Enclose the retained 19 unit vectors for the 35 ordered inputs."""
    T = dict(zip(map(tuple, plan["coordinates"]), values, strict=True))
    i, j, _ = plan["steps"][0]
    t = T[edge(i, j)]
    X = {i: [A(1), A(0), A(0)], j: [t, (1 - t * t).max(A(".373")).sqrt(), A(0)]}
    for a, b, k in plan["steps"]:
        t, p, q = T[edge(a, b)], T[edge(a, k)], T[edge(b, k)]
        den = (1 - t * t).max(A(".373"))
        w = (1 + 2 * t * p * q - t * t - p * p - q * q).max(A(".104")).sqrt()
        x, y = X[a], X[b]
        X[k] = [
            ((p - t * q) * z + (q - t * p) * v + w * u) / den for z, v, u in zip(x, y, cross(x, y))
        ]
    return X


def term(x, y, cap):
    t = dot(x, y)
    w = 1 / (2 - 2 * t.min(A(cap))).sqrt() ** 3
    return [w * (b - t * a) for a, b in zip(x, y)]


def update(X, guess, strong=False):
    """Simultaneously update the two guesses in the closed unit balls."""
    out = {}
    for i, a in anchor.items():
        x = X[a]
        L = [term(x, X[j], ".7915") for j in rest if j != a]
        L.append(term(x, guess[other(i)], ".02"))
        force = [sum(c) for c in zip(*L)]
        r2 = sum(v * v for v in force).nonnegative_part()
        t = (1 - 4 / (1 + (1 + 64 * r2).sqrt())).max(A(".521" if strong else ".44"))
        w = (2 - 2 * t).nonnegative_part().sqrt() ** 3
        out[i] = [t * z - w * f for z, f in zip(x, force)]
    return out


def recover(plan, values, guess, strong=False):
    """Each guess encloses a point in the unit ball in the same frame.
    Return the 19 enclosures and a common error bound on both guesses.
    The strong mode also assumes the proved outer-edge floors.
    """
    X = build(plan, values)
    Y = update(X, guess, strong)
    scale = A(100) / 37 if strong else A(5)
    radius = (scale * max(norm(diff(Y[k], guess[k])).upper() for k in anchor)).upper()
    return X, radius


def enclose(plan, values, strong=False, rounds=18):
    """Use midpoint iterations only to choose guesses. Certify the residual on the box."""
    X = build(plan, [v.mid() for v in values])
    G = {k: [A(0)] * 3 for k in anchor}
    for _ in range(rounds):
        Y = update(X, G, strong)
        for k, y in Y.items():
            u = [a.mid() for a in y]
            scale = norm(u).max(A(1))
            G[k] = [v / scale for v in u]
    Z, rad = recover(plan, values, G, strong)
    for k in anchor:
        Z[k] = [v + A(0, rad) for v in G[k]]
    return Z


def equations(plan, X):
    """Necessary zero residuals for tuples in the cover. Uses the separation cap."""

    def torque(i):
        x = X[i]
        terms = [term(x, X[j], ".7915") for j in range(21) if j != i]
        return cross(x, [sum(c) for c in zip(*terms)])

    result = []
    for i, j in plan["torque"]:
        w = torque(i)
        result.extend((dot(w, X[j]), dot(w, cross(X[i], X[j]))))
    i, j = plan["gauges"]
    result.append(dot(torque(i), cross(X[i], X[j])))
    assert len(result) == 35
    return result


def check():
    ctx.prec = 448
    constants()
    plan = chart()
    output = json.dumps(plan, separators=(",", ":")) + "\n"
    if "--save" in sys.argv:
        (here / "force35.json").write_text(output)
    else:
        assert (here / "force35.json").read_text() == output
    print("PASS 17 oriented triangles, 35 products and all 8 permutations of the 63-row cover")
    print("PASS global contraction below .80, below .63 with the stronger outer floors")
    for name in ["local/reference.txt", "bridge/saddle.txt", "push/stationary/second.txt"]:
        X = load(name)
        T = oriented(X, plan)
        values = [dot(X[a], X[b]) for a, b in plan["coordinates"]]
        guess = {i: T[i] for i in anchor}
        Y, r = recover(plan, values, guess)
        assert all(norm(diff(T[i], Y[i])) < A("1e-95") for i in rest)
        assert all(dot(cross(T[a], T[b]), T[c]) > 0 for a, b, c in plan["steps"])
        assert r < A("1e-10")
        print(name, "five times residual", r.str(5))
        if name == "local/reference.txt":
            assert r < A("1e-95")
            bad = {i: [A(0)] * 3 for i in anchor}
            assert recover(plan, values, bad)[1] > 1
            assert all(abs(z) < A("1e-95") for z in equations(plan, T))
            Z = enclose(plan, values, rounds=50)
            assert all(norm(diff(T[i], Z[i])) < A("1e-15") for i in range(21))
            assert all(abs(z) < A("1e-12") for z in equations(plan, Z))
            print("PASS 35 torque residuals on the trial and interval reconstruction from zero")
        if name == "bridge/saddle.txt":
            Z, h = recover(plan, [v + A(0, "1e-6") for v in values], guess)
            err = (sum(norm(diff(Z[i], T[i])) ** 2 for i in rest) + 2 * h * h).sqrt()
            assert err < A(".10")
            print("35-product half-width 1e-6 aligned distance upper", err.upper().str(7))
    print("PASS force reconstruction controls")


if __name__ == "__main__":
    check()
