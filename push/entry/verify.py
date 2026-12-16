"""Verify the entry criteria. Python 3, python-flint and optionally gmpy2."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
import sys
from flint import arb as A, ctx
import check16
import codec

if not __debug__:
    raise RuntimeError("Enable assertions")

base = Path(__file__).resolve().parent
pairs = list(combinations(range(21), 2))
exchange = [1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6]


def load(label):
    x = [[A(int(k)) for k in row.split()] for row in (base / label).read_text().splitlines()]
    assert len(x) == 21 and all(len(r) == 3 for r in x)
    return [[v / sum(a*a for a in row).sqrt() for v in row] for row in x]


def gram(x):
    return [sum(a*b for a, b in zip(x[i], x[j])) for i, j in pairs]


def norm(a, b):
    return sum((x-y)**2 for x, y in zip(a, b)).sqrt()


def ball(q):
    x = check16.as_fraction(q)
    return A(x.numerator) / x.denominator


def verify(name, anchor, mode, width, radius, coefficient):
    ct = codec.unpack(base / (name + ".xz"))
    assert ct.N == 21 and ct.sizes == [1]*21
    c, centers = check16.penalty_form(ct)
    assert check16.as_fraction(c) == Q(coefficient)
    assert sorted(exchange) == list(range(21))
    X = load("reference.txt")
    g = gram(X)
    z = gram(load("saddle.txt"))
    other = gram([X[i] for i in exchange])
    e0 = g if anchor == "P" else z
    assert sum(1/(2-2*t).sqrt() for t in g) < A("167.6416224")
    assert set(ct.edges) == set(pairs)
    assert all(abs(t-ball(centers[e])) < A("1e-9") for e, t in zip(pairs, e0))

    if mode == "profile":
        table = json.loads((base / (name + ".json")).read_text())
        assert len(table) == 210 and all(type(w) == int and w >= 1 for w in table)
        radii = [A(w)/1000 for w in table]
    else:
        radii = [A(width)]*210

    mandatory, possible = [], []
    for e, t, w in zip(pairs, e0, radii):
        lo = check16.as_fraction(ct.pair[e]["lo"])
        hi = check16.as_fraction(ct.pair[e]["hi"])
        lower, upper = Q(-1), Q(".792")
        if mode == "graph":
            assert abs(t-A(".44")) > A(".0001")
            if t > A(".44"):
                lower = Q(".44")
            else:
                upper = Q(".44")
        else:
            assert mode in ("full", "profile")
        assert lo <= lower or ball(lo) < t-w, (e, t, lo)
        assert hi >= upper or ball(hi) > t+w, (e, t, hi)
        if mode != "graph":
            if t-w > A(".44"):
                mandatory.append(e)
            elif not t+w < A(".44"):
                possible.append(e)
    if mode != "graph":
        print(name, "mandatory contacts", len(mandatory), "undecided", possible, flush=True)
    if name == "centered":
        assert len(mandatory) == 52
        assert possible == [(0,2),(1,5),(6,7),(6,20),(7,16),(8,17),(10,17),(11,17),(16,20),(17,19)]

    val = check16.as_fraction(check16.verify(ct)["bound"])
    print(name, "bound", check16.dec_floor(val, 18), "coefficient", check16.as_fraction(c), flush=True)
    U = Q("167.6416224")
    assert U-val < Q(coefficient)*(Q(radius)-Q("0.00000002"))**2
    print("PASS: Gram distance to", anchor, "<", radius)
    r = A(radius)
    if anchor == "Z":
        m = [(a+b)/2 for a, b in zip(g, other)]
        assert norm(g,z) < A(".14175") and norm(other,z) < A(".14175") and norm(m,z) < A(".0068")
        r = (r*r + 2*r*A(".0068") + A(".14175")**2).sqrt()
    assert r < A(".4595")
    print("Distance bound to nearest candidate", r.str(12), flush=True)


if __name__ == "__main__":
    ctx.prec = 160
    check16.use_gmpy2()
    tests = {
        "centered": ("Z", "full", ".12", ".416", ".001"),
        "candidate": ("P", "graph", ".085", ".311", ".0007"),
        "shape5": ("Z", "profile", None, ".429", ".0019"),
        "shape6": ("Z", "profile", None, ".366", ".0019"),
    }
    for key in sys.argv[1:] or tests:
        verify(key, *tests[key])
