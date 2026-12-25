"""Boundary and labelling checks for the two branches of the exterior."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from strict import front as f
from core.states import slot, ta
from fractions import Fraction as Q


def test():
    assert f.orbits == [ta.orbit(x) for x in f.R]
    for n in range(2):
        for k, part in enumerate(f.parts):
            e = f.R[n]
            row = f.query(n, part)
            lo, hi, L = f.products(n, part)
            assert row["intervals"][slot(*e)] == [lo, hi]
            assert len(L) == 15 and len(set(tuple(x[:2]) for x in L)) == 15
            x, y = f.knots[k], f.knots[k + 1]
            for a, b, u, v, t in L:
                if (a, b) in f.orbits[n]:
                    assert (u, v, t) == (1, 1, 0)
                else:
                    assert (a, b) in f.orbits[1 - n]
                    assert u * x[1 - n] - v * x[n] == t == u * y[1 - n] - v * y[n]
            for h in [lo, Q(lo + hi, 2), hi - Q(1, 10)]:
                other = x[1 - n] + (h - x[n]) * Q(y[1 - n] - x[1 - n], y[n] - x[n])
                for a, b, u, v, t in L:
                    expect = h if (a, b) in f.orbits[n] else other
                    assert u * expect - v * h == t
            for cut in [[hi, hi + 1], [lo - 1, lo]]:
                box = list(f.focus.old["envelope"])
                box[slot(*e)] = cut
                assert f.restrict(box, n, part)[0] is None
            for s, p in enumerate(ta.groups):
                key = (8, 0, 0, s)
                v = f.query(n, part, key)
                assert v and len(v["input31_bounds"]) == 31 and v["inequalities"] == L
                m = v["force33_to_event"]
                assert [p[j] for j in m] == ta.groups[f.lp[8, 0]]
                for i, j, z in v.get("any_below", []):
                    idx = f.D1.index(f.ex.move((i, j), p))
                    assert (8, 0, 0, idx) in f.possible and z == 559000
    for j, i in f.focus.removed:
        try:
            f.query(0, "outer", (j, i, 0, 0))
        except KeyError:
            pass
        else:
            raise AssertionError
    for j, i in [(8, 71), (8, 72), (3, 77), (8, 23)]:
        for s in range(8):
            assert all(
                f.query(n, part, (j, i, 0, s)) is None
                for n in (0, 1)
                for part in ["near", "extended"]
            )
            row = f.query(1, "outer", (j, i, 0, s))
            p = ta.groups[s]
            assert {f.ex.move(e, p) for e in row["genuine_hull_edges"]} == f.base
            if (j, i) in [(8, 71), (8, 72)]:
                assert len(row["strictly_larger"]) == 2
                for a, b in row["strictly_larger"]:
                    assert (
                        a in row["original_triangulation"]
                        and b not in row["original_triangulation"]
                    )
    print("PASS strict endpoints, 15 affine constraints, all transports and diagonal controls")


if __name__ == "__main__":
    test()
