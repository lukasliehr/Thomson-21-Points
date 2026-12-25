"""Replay a small-spoke labelled certificate and all 210 interval inclusions."""

from fractions import Fraction as Q
import sys, json, time
from pathlib import Path

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import tasks as ta
from stability.verify import Z, P, A, pairs, ball, codec, check16, groups
from kernel import slot

if not __debug__:
    raise SystemExit("enable assertions")
corefloors = [545000, 537000, 540000, 521000, 501000]


def test(name, restrictions, coef, goal, outer_edges=True):
    assert set(restrictions) <= set(range(5, 9))
    ct = codec.unpack(here / (name + ".xz"))
    assert ct.N == 21 and ct.sizes == [1] * 21 and set(ct.edges) == set(pairs)
    c, centers = check16.penalty_form(ct)
    c = check16.as_fraction(c)
    assert c == Q(coef)
    assert ta.orbits[:9] == [ta.orbit(e) for e in ta.orbit_reps[:9]]
    floors = {e: v for k, v in enumerate(corefloors) for e in ta.orbits[k]}
    special = {e: v for k, v in restrictions.items() for e in ta.orbits[k]}
    assert all(
        ta.orbit(e) == sorted(groups[8 - k]) for k, e in enumerate(ta.orbit_reps[:9]) if k >= 5
    )
    assert not set(floors) & set(special) and len(floors) == 28
    if not outer_edges:
        floors = {}
    assert all(P[e].lower() > A(l) / 10**6 for e, l in {**floors, **special}.items())
    outer = (
        json.loads((here / "outer.json").read_text())
        if outer_edges
        else [[j, i, row["intervals"]] for (j, i), row in sorted(ta.rec.items())]
    )
    assert len(outer) == 63 and {(j, i) for j, i, c in outer} == set(ta.rec)
    for j, i, b in outer:
        for e, q in floors.items():
            assert b[slot(*e)][0] >= q
        assert all(l <= a < h <= u for (a, h), (l, u) in zip(b, ta.ev["envelope"], strict=True))
    for p in ta.groups:
        for D in (floors, special):
            assert {tuple(sorted((p[i], p[j]))): v for (i, j), v in D.items()} == D
        assert sorted(p) == list(range(21))
        assert [ta.ev["envelope"][slot(p[i], p[j])] for i, j in pairs] == ta.ev["envelope"]
    assert len(ta.groups) == 8 and len(special) == 16
    assert set(special) == set(ta.orbit((8, 14))) | set(ta.orbit((3, 12)))
    for e, (l, h) in zip(pairs, ta.ev["envelope"], strict=True):
        assert abs(Z[e] - ball(centers[e])) < A("1e-9")
        a, b = (check16.as_fraction(ct.pair[e][key]) for key in ("lo", "hi"))
        l = max(l, floors.get(e, -(10**6)), special.get(e, -(10**6)))
        assert l < h and a <= Q(l, 10**6) and b >= Q(h, 10**6), (e, l, h, a, b)
    B = check16.as_fraction(check16.verify(ct)["bound"])
    print(name, "strict lower", check16.dec_floor(B, 18), "coefficient", c, flush=True)
    assert Q("167.6416224") - B < c * (Q(goal) - Q("0.00000002")) ** 2
    assert Q(goal) <= Q(".6462" if outer_edges else ".43035")
    print(
        "PASS 210 pairs on 63 domains. Additional floors",
        restrictions,
        "on",
        len(special),
        "spokes imply Gram distance below",
        goal,
    )
    return special


def main():
    if "--short" in sys.argv:
        test("short8", {5: 658000, 7: 629000}, ".008", ".427", False)
    else:
        from gate.bounds import limits

        assert limits()["gram"] >= 646200
        test("final8", {5: 648000, 7: 619000}, ".0068", ".643")


if __name__ == "__main__":
    main()
