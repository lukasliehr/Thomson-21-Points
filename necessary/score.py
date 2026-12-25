"""Rational Bernstein check of three univariate majorizations, in millionths."""

from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
degree = 12
boxes = [(-479800, 775000), (-563719, 775000), (440000, 791500)]
powers = list(range(degree + 1))
one = [Q(1)] + [Q(0)] * degree
zero = [Q(0)] * (degree + 1)


def diff(x, y):
    return [s - t for s, t in zip(x, y, strict=True)]


def cheb(row, box, lo, hi):
    # Polynomial in y on [0,1] at the product (lo + y (hi-lo))/10^6.
    a, b = box
    m, s = Q(2*lo - b - a, b-a), Q(2*(hi-lo), b-a)
    prev, now = zero, one
    ans = zero.copy()
    for i, t in enumerate(row):
        ans = [ans[j] + Q(t, 10**9)*now[j] for j in powers]
        nxt = [(1 if i == 0 else 2)*(m*now[j] + (s*now[j-1] if j else 0)) - prev[j]
               for j in powers]
        prev, now = now, nxt
    return ans


def nonnegative(poly):
    # Powers y^i have Bernstein coefficients binom(j,i)/binom(degree,i).
    b = [sum(poly[i]*Q(comb(j, i), comb(degree, i)) for i in range(j+1)) for j in powers]

    def visit(row, depth):
        if min(row) >= 0:
            return 1
        assert depth and min(row[0], row[-1]) >= 0
        left, right = [], []
        while row:
            left.append(row[0])
            right.append(row[-1])
            row = [(u+v)/2 for u, v in zip(row, row[1:])]
        return visit(left, depth-1) + visit(right[::-1], depth-1)
    return visit(b, 30)


def check():
    rows = json.loads((here / "score.json").read_text())
    assert len(rows) == 3 and all(len(r) == degree+1 and all(type(t) == int for t in r) for r in rows)

    def p(i, lo, hi):
        return cheb(rows[i], boxes[i], lo, hi)
    leaves = [nonnegative(p(2, *boxes[2]))]
    for i, cut in enumerate([635000, 440000]):
        lo, hi = boxes[i]
        leaves += [nonnegative(diff(one, p(i, lo, hi))),
                   nonnegative(diff(zero, p(i, lo, cut))),
                   nonnegative(diff(p(2, 440000, hi), p(i, 440000, hi)))]
    print("PASS 7 univariate comparisons, Bernstein leaf counts", leaves)
    for pair, box in zip(["ring", "q"], boxes[:2], strict=True):
        coeff = json.loads((here / (pair + ".json")).read_text())
        assert len(coeff) == degree+1 and all(type(t) == int for t in coeff)
        lo, hi = box
        tests = [nonnegative(diff(one, cheb(coeff, box, lo, hi))),
                 nonnegative(diff(zero, cheb(coeff, box, lo, 620000)))]
        print("PASS .620 threshold polynomial", pair, "Bernstein leaf counts", tests)

    # Constants in the four-sector argument.
    b, c, t, s = Q(".7915"), Q(".675"), Q(".565"), Q("2.955")
    assert 4*c + Q(".255") == s
    u, v = Q("1.24"), Q("2.72")
    assert (1 - Q(".44")**2)*u < 1
    assert v**2*((1-b*b)**2-(b*b-t)**2) > 1
    assert s*s < 16*t
    assert 2*b < s-c and b*(s-c-b)-2*t < b*b-t
    assert u*(4*t-s*s/4) > (v-u)*(b*b-t)
    print("PASS winding constants for ring threshold .565")


if __name__ == "__main__":
    check()
