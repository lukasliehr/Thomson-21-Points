"""Step 1.10. Two points without a common contact have no product in [.02, .11].
AnalyticArguments/part1_minimizers.md, Section 10.3.

gap_020.json, ..., gap_110.json contain the certificates for t_0 = .02, .035, .05, .08, .11. The numbers are integers in units
of 2^-52:
    bound, tau  b_0 and tau
    opening     the multiplier of the force identity of the marked pair
    force       Chebyshev coefficients of F
    leg         l_1, ..., l_16
    blocks      positive definite matrices of order 16 - k for k = 0, ..., 14. The leading block of order 15 - k is G_k, the last
                column consists of c_k and h_k"""
import multiprocessing as mp
import os
import subprocess
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import comb, isqrt

from triple_sums import N, Q, X, Y, Z, cheb, determinant, here, legendre, loss, one, rational, read

M, K, UNIT, TRIPLES = N - 2, 14, 2**52, comb(N, 3)
TOP, CONTACT = Q(7915, 10**4), Q(44, 100)
KNOTS = ('020', '035', '050', '080', '110')


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def below(x, unit=10**10):
    """A rational lower bound for the square root of x."""
    return Q(isqrt(int(x.numerator) * unit * unit // int(x.denominator)), unit)


def positive(G):
    """G is positive definite, by elimination with rational numbers."""
    A = [list(map(Fraction, row)) for row in G]
    assert all(row == list(col) for row, col in zip(A, zip(*A)))
    while A:
        assert A[0][0] > 0
        A = [[u - v * z[0] / A[0][0] for u, v in zip(z[1:], A[0][1:])] for z in A[1:]]


def certificate(name):
    d = read('gap_' + name)
    assert all(type(x) is int for x in [d['bound'], d['tau'], d['opening'], *d['force'], *d['leg']])
    assert TRIPLES * Fraction(d['bound'], UNIT) > Fraction('167.64162241')
    assert len(d['force']) == 14 and len(d['leg']) == 16 and min(d['leg']) >= 0 and len(d['blocks']) == K + 1
    for k, G in enumerate(d['blocks']):
        assert len(G) == K + 2 - k and all(type(x) is int for row in G for x in row)
        positive(G)
    return d


def ordinary(d, T, R):
    """2^52 (r_1 r_2 r_3)^3 L for three products T with the chords R."""
    B = [cheb((2 * t + 1 - TOP) * Q(1) / (1 + TOP), K) for t in T]
    F = [dot(d['force'], b) for b in B]
    cubes = [(R[1] * R[2])**3, (R[0] * R[2])**3, (R[0] * R[1])**3]
    scale = (R[0] * R[1] * R[2])**3
    P = -(d['bound'] + d['tau']) * scale
    for i, j, l in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        a, b, c = T[i], T[j], T[l]
        P += Q(UNIT, M) * R[i]**2 * cubes[i]
        P -= Q(2, M) * (1 - a * a) * F[i] * cubes[i] + (c - a * b) * (cubes[i] * F[j] + cubes[j] * F[i])
        P -= scale * sum(q * (Q(2, M) * p + Q(N, 3 * TRIPLES)) for q, p in zip(d['leg'], legendre(a, 16)[1:]))
        q, last = one, 0 * one
        for k, G in enumerate(d['blocks']):
            m = K + 1 - k
            row = [dot(G[h][:m], B[i]) for h in range(m)]
            P -= 2 * scale * (q * dot(row, B[j]) + Q(1, M) * (1 - a * a)**k * dot(row, B[i]))
            q, last = (2 if k else 1) * (c - a * b) * q - (1 - a * a) * (1 - b * b) * last, q
    return P


def everywhere(name):
    """L >= 0 for all triples. The chords are (529 + 271 x)/400 with x in [-1, 1]."""
    R = [(529 + 271 * x) * Q(1, 400) for x in (X, Y, Z)]
    P = ordinary(certificate(name), [1 - r * r * Q(1, 2) for r in R], R).to_dict()
    lines = [str(len(P))] + [f'{i} {j} {k} {int(c.numerator) // int(c.denominator)}' for (i, j, k), c in P.items()]
    run = subprocess.run(here / 'build/gap_all', input='\n'.join(lines), text=True, check=True, capture_output=True)
    return int(run.stdout)


def with_pair(d, W, R):
    """(r_1 r_2 r_3)^3 L_* for a point z with the products W[0], W[1] with the marked pair, whose product is W[2] = t."""
    a, b, t = W
    scale, D = (R[0] * R[1] * R[2])**3, determinant(a, b, t)
    P = ordinary(d, W, R) + scale * d['tau'] * Q(TRIPLES, M)
    P += d['opening'] * ((b - t * a) * (R[1] * R[2])**3 + (a - t * b) * (R[0] * R[2])**3 + (1 + t) * Q(1, M) * R[2]**2 * (R[0] * R[1])**3)
    B = [cheb((2 * x + 1 - TOP) * Q(1) / (1 + TOP), K) for x in W]
    t0 = rational(d['t'])
    base = below(1 / (1 - t0 * t0), 10**15)  # the number d of Section 10.3
    power = [(one, 0 * one)] * 2  # (x + i sqrt(D))^k = first + i sqrt(D) second for x = b - t a and x = a - t b
    for k, G in enumerate(d['blocks']):
        m, dk = K + 1 - k, base**k
        for i, x in enumerate((b - t * a, a - t * b)):
            re, im = power[i]
            P += 2 * scale * dk * dot(G[m][:m], B[i]) * re
            power[i] = x * re - D * im, re + x * im
        P += scale * Q(2, M) * (1 - t * t)**k * (2 * dk * dot(G[m][:m], B[2]) - dk**2 * G[m][m])
    return P * Q(1, UNIT)


def pair(names):
    """L_* >= 0 if the product of the marked pair lies between the two knots and A.z <= .44. Number of boxes."""
    data = [certificate(name) for name in names]
    lo, hi = (rational(d['t']) for d in data)
    starts = below(2 - 2 * CONTACT), below(2 - 2 * TOP), below(2 - 2 * hi)
    ends = Q(2), Q(2), below(2 - 2 * lo) + Q(1, 10**10)
    R = [a + (b - a) * x for a, b, x in zip(starts, ends, (X, Y, Z))]
    W = [1 - r * r * Q(1, 2) for r in R]
    P, S = (with_pair(d, W, R) for d in data)
    value, boxes = loss(((hi - W[2]) * P + (W[2] - lo) * S) * (1 / (hi - lo)), determinant(*W))
    assert value == 0
    return boxes


def main():
    with ProcessPoolExecutor(int(os.getenv('WORKERS', 4)), mp.get_context('fork')) as pool:
        pairs = pool.map(pair, zip(KNOTS, KNOTS[1:]))  # starts at once
        print('PASS ordinary triples,', sum(pool.map(everywhere, KNOTS)), 'boxes', flush=True)
        print('PASS triples with the marked pair,', sum(pairs), 'boxes')
    print('PASS no product in [.02, .11] without a common contact')


if __name__ == '__main__':
    main()
