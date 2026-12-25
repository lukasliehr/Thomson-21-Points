"""Step 1.3. No three points have products >= .786, >= .779 and >= .44.

triple_786.json and triple_7915.json contain the certificates for the products t = .786 and t = .7915 of the first pair: the
coefficients h, ws, c = [c, e], and beta, rise, s, which define the number eta(t) = beta + rise (t - .786) and an additional
slope s >= 0. The program proves both inequalities of AnalyticArguments/part1_minimizers.md, Section 4."""
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from marked_pair import P, check, layers, minorant, r, s, split, squares, t, taylor, u, v

if not __debug__:
    raise RuntimeError('Assertions required')
here = Path(__file__).resolve().parent / 'certificates'
U, CAP = F('167.64162241'), F('.7915')
START = F('.6457')  # below the chord of the product .7915
FIRST, SECOND, THIRD = F('.786'), F('.779'), F('.44')


def inequalities(cert):
    """r^3 s^3 times A + eta + 18 F, and r^3 s^3 times F - eta - s (u - .779)."""
    h, (c, e) = cert['h'], cert['c']
    check(c >= 0 and e >= 0 and cert['s'] >= 0, 'signs')
    minorant(h)
    L, C = squares(h, cert['ws'], 1)
    base = (1 + (c + e) * F(1, 2) * (1 + t)) * taylor(FIRST) + 171 * h[0] - F(19, 2) * sum(h[1:]) - U - C
    R, S = r * r * r, s * s * s
    point = R * S * L + r * r * S + s * s * R + c * (v - t * u) * S + e * (u - t * v) * R
    eta = cert['beta'] + cert.get('rise', F(0)) * (t - FIRST)
    return R * S * (base + eta) + 18 * point, point - R * S * (eta + cert['s'] * (u - SECOND))


def positive(q, lo, hi, bot, top, depth=0):
    """Number of boxes. The products with a third point differ by at most the distance of the pair, below 4/5."""
    if bot * bot - hi * hi > F(8, 5) or lo * lo - top * top > F(8, 5):
        return 0
    if all(min(row) > 0 for row in q):
        return 1
    check(depth < 36, 'not positive')
    a, b = zip(*(split(row) for row in q))
    mid = (bot + top) / 2
    return positive(list(zip(*a)), bot, mid, lo, hi, depth + 1) + positive(list(zip(*b)), mid, top, lo, hi, depth + 1)


def chord(x):
    """An upper bound for sqrt(2 - 2x)."""
    return F(isqrt(int(10**14 * (2 - 2 * x))) + 1, 10**7)


def main():
    lower, upper = (json.loads((here / name).read_text(), parse_float=F) for name in ('triple_786.json', 'triple_7915.json'))
    check(lower['t'] == FIRST and upper['t'] == CAP and lower['lo'] == upper['lo'] == SECOND and lower['ylo'] == THIRD
          and lower['m'] == upper['m'] == 1, 'labels')
    check(2 - 2 * FIRST <= F(16, 25) and START**2 <= 2 - 2 * CAP, 'constants')
    boxes = 0
    for a, b, top_r, top_s in zip(inequalities(lower), inequalities(upper), (F(2), chord(SECOND)), (F(2), chord(THIRD))):
        p = P((CAP - t) * a + (t - FIRST) * b)
        for q in layers(p, FIRST, CAP, (START, top_r), (START, top_s)):
            boxes += positive(q, START, top_r, START, top_s)
    print(f'PASS no triple with products >= .786, .779, .44, {boxes} boxes')


if __name__ == '__main__':
    main()
