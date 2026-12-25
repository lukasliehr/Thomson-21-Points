"""Step 1.2. All products are below .7915, and two points without a common contact have no product in [.11, .60].

separation.json  upper: a list of [T, certificate]. The certificate excludes products in [T, previous bound]
gap_60.json      rows: a list of [T, certificate], which excludes the products between the previous end point and T
A certificate consists of the coefficients h, c and ws (the weights w_lk) of Section 3, or of two such sets for the two ends."""
import json
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path

from marked_pair import P, check, layers, minorant, r, s, split, squares, t, taylor, u, v

if not __debug__:
    raise RuntimeError('Assertions required')
here = Path(__file__).resolve().parent / 'certificates'
U = F('167.64162241')
CONTACT = F('.44')


def chord(x):
    """A lower bound for sqrt(2 - 2x)."""
    return F(isqrt(int((2 - 2 * x) * 10**20)), 10**10)


def inequality(cert, T):
    """r^3 s^3 times the expression of Section 3, with M = 19."""
    h, c = cert['h'], cert['c']
    check(c >= F(-1, 2), 'signs')
    minorant(h)
    L, C = squares(h, cert['ws'], 2)
    base = (1 + c * (1 + t)) * taylor(T) + 171 * h[0] - F(19, 2) * sum(h[1:]) - U - C
    R, S = r * r * r, s * s * s
    return R * S * (base + 19 * L) + 19 * (r * r * S + s * s * R + c * ((v - t * u) * S + (u - t * v) * R))


def positive(q, tlo, thi, rlo, rhi, slo, shi, depth=0):
    """Number of boxes that prove q > 0. Boxes with (u + v)^2 > 2 + 2t or (u - v)^2 > 2 - 2t are impossible."""
    if all(min(row) > 0 for row in q):
        return 1
    al, bl, ah, bh = 1 - rhi * rhi / 2, 1 - shi * shi / 2, 1 - rlo * rlo / 2, 1 - slo * slo / 2
    if max(al + bl, -ah - bh, 0)**2 > 2 + 2 * thi or max(al - bh, bl - ah, 0)**2 > 2 - 2 * tlo:
        return 1
    check(depth < 36 and (depth < 13 or min(q[0][0], q[-1][0], q[0][-1], q[-1][-1]) > 0), 'not positive')
    a, b = zip(*(split(row) for row in zip(*q)))  # halve r and exchange the two variables
    mid = (rlo + rhi) / 2
    return positive(a, tlo, thi, slo, shi, rlo, mid, depth + 1) + positive(b, tlo, thi, slo, shi, mid, rhi, depth + 1)


def interval(lo, hi, first, second, cert):
    """Excludes products in [lo, hi] if the products with a third point are below first and second."""
    check(-1 < lo < hi < 1, 'interval')
    p = ((hi - t) * inequality(cert[0], lo) + (t - lo) * inequality(cert[1], lo)) if isinstance(cert, list) else inequality(cert, lo)
    a, b = chord(first), chord(second)
    return sum(positive(q, lo, hi, a, F(2), b, F(2)) for q in layers(P(p), lo, hi, (a, F(2)), (b, F(2))))


def main():
    data, gap = (json.loads((here / name).read_text(), parse_float=F) for name in ('separation.json', 'gap_60.json'))
    first = data['initial']
    h, gain, bound = first['h'], F(first['gain']), F(first['top'])
    check(gain >= 0 and comb(21, 2) * h[0] - F(21, 2) * sum(h[1:]) + gain > U, 'initial bound')
    minorant(h)
    minorant(h, gain, chord(bound) + F(1, 10**10))
    boxes = 0
    for lo, cert in data['upper']:
        boxes += interval(F(lo), bound, bound, bound, cert)
        bound = F(lo)
    check(bound == F('.7915'), 'result')
    print(f'PASS all products below .7915, {boxes} boxes', flush=True)
    lo, boxes = F('.11'), 0
    for hi, cert in gap['rows']:
        boxes += interval(lo, F(hi), CONTACT, bound, cert)
        lo = F(hi)
    check(lo == F('.60'), 'result')
    print(f'PASS no product in [.11, .60] without a common contact, {boxes} boxes')


if __name__ == '__main__':
    main()
