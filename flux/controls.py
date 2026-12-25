"""Independent checks for the updated exporter and the analytic force comparison."""

from front import *
from inverse import A, ctx, r, dot, edge, norm, diff, cross
from taylor import retain
from radii.screen import reasons


def check():
    ctx.prec = 224
    for part in ["all", "near", "middle", "outer"]:
        for n in [0, 1]:
            row = query(n, part, (8, 0, 2))
            assert row and len(row["force_intervals"]) == 33 and len(row["inequalities"]) == 15
            g = row["force_to_event"]
            expected = groups[fixed_names()[8, 0]]
            assert [groups[2][q] for q in g] == expected
            for (a, b), bounds in zip(plan["coordinates"], row["force_intervals"], strict=True):
                assert row["intervals"][slot(g[a], g[b])] == bounds and bounds[0] >= 440000
            pivot = tuple(row["edge"])
            box = row["intervals"]
            v = box[slot(*pivot)]
            m = ex.M[pivot]
            w = ex.w[pivot]
            assert (
                v
                == dict(
                    all=[440000, m],
                    near=[m - w, m],
                    middle=[m - 2 * w, m - w],
                    outer=[440000, m - 2 * w],
                )[part]
            )
            assert not reasons(box)
            vals = [A(a).union(A(b)) / 10**6 for a, b in row["force_intervals"]]
            wide = inverse.recover(plan, vals)
            assert all(q.is_finite() for q in inverse.residuals(plan, wide))
    print("PASS 8/0 trigger endpoints, 33 product transport and event controls")
    for k in range(8):
        test = query(1, "outer", (8, 70, k))
        p = groups[k]
        assert [(ex.move(a, p), ex.move(b, p)) for a, b in test["strictly_larger"]] == [
            ((7, 16), (11, 17)),
            ((16, 20), (17, 19)),
        ]
    print("PASS strict diagonal transport on 8/70")
    try:
        query(0, "near", (7, 17, 0))
    except ValueError:
        pass
    else:
        raise AssertionError("an excluded case was accepted")
    X = r.oriented(r.load("bridge/saddle.txt"), plan)
    val = [dot(X[a], X[b]) for a, b in plan["coordinates"]]
    w = A(".0007")
    checks = retain(plan, X, w)
    for k in range(33):
        Y = r.build(plan, [a + (w if k == i else 0) for i, a in enumerate(val)])
        for i in inverse.rest:
            for j in range(3):
                h = checks[i][j]
                assert abs(Y[i][j] - h.a - h.b[k]) < h.c + A("1e-49")
    print("PASS 33 direct perturbations against all retained rotation bounds")
    P = r.oriented(r.load("local/reference.txt"), plan)
    v = [dot(P[a], P[b]) for a, b in plan["coordinates"]]
    X1 = inverse.recover(plan, [a + A(0, "1e-13") for a in v])
    assert all(norm(diff(P[i], X1[i])) < A(".0001") for i in range(21))
    assert all(y.contains(0) for y in inverse.residuals(plan, X1))
    v[3] += A("0.001")
    X2 = inverse.recover(plan, [a + A(0, "1e-13") for a in v])
    assert any(q > 0 or q < 0 for q in inverse.residuals(plan, X2))
    print("PASS local trial box retained and perturbed box rejected by force balance")


if __name__ == "__main__":
    check()
