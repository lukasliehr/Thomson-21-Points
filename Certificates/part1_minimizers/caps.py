"""Step 1.8. AnalyticArguments/part1_minimizers.md, Section 8.

cap.json        every unit vector y has a product above .806 with a point of the configuration
crowding.json   sum over j of (t_ij - .675)_+ < .255 for every point i
degree_9.json   no point has nine products >= .299 with other points

The first two files contain integers in units of 1/d: force, the Chebyshev coefficients of the multiplier l; F, the matrices
F_k of the rooted forms; Z, the numbers z_l >= 0; lambda, the number mu."""
import multiprocessing as mp
import os
from concurrent.futures import ProcessPoolExecutor

from triple_sums import MarkedPoint, Q, X, Y, Z, cheb, determinant, gram, legendre, loss, one, read

CAP, TOP, CUT = Q(806, 1000), Q(795, 1000), Q(675, 1000)
SHORT = Q(6403124, 10**7)  # below the chord of the product .795
BELOW, ABOVE = Q(8062257, 10**7), Q(8062258, 10**7)  # bounds for the chord of the product .675
assert 0 < SHORT and SHORT**2 <= 2 - 2 * TOP and SHORT < BELOW and BELOW**2 <= 2 - 2 * CUT <= ABOVE**2
ENERGY = Q(167642, 1000)


def inequality(name, near=None):
    """The inequality of Section 8, multiplied by the cubes of the chords, on a cube. In the second one near = (i, j) tells
    which of the products u and v are above .675."""
    data = read(name)
    d = data['d']
    assert type(d) is int and d > 0
    force, zonal = ([Q(y, d) for y in data[k]] for k in ('force', 'Z'))
    F = [gram(A, d) for A in data['F']]
    assert min(zonal) >= 0 and all(len(A) == len(F) - k for k, A in enumerate(F))
    bound = CAP if near is None else TOP  # for the products with the root

    def B(t):
        return cheb(2 * (t + 1) * Q(1) / (1 + bound) - 1, max(len(force), len(F)))

    def K(u, v, t):
        a, b, p, q, out = B(u), B(v), one, t - u * v, 0
        for A in F:
            out += p * sum(x * sum(c * y for c, y in zip(row, b)) for x, row in zip(a, A))
            p, q = q, 2 * (t - u * v) * q - (1 - u * u) * (1 - v * v) * p
        return out

    def l(t):
        return sum(x * y for x, y in zip(force, B(t)))

    r = SHORT + (2 - SHORT) * Z
    t = 1 - r * r * Q(1, 2)
    others = 20 if near is None else 19  # m - 1, where m points lie outside of the root
    kernel = 2 * sum(w * (p + Q(1, others)) for w, p in zip(zonal, legendre(t, len(zonal))[1:]))
    if near is None:
        u, v = ((1 + bound) * x - 1 for x in (X, Y))
        kernel += 2 * K(u, v, t) + (K(u, u, one) + K(v, v, one)) * Q(1, others)
        P = r**2 - l(u) * (v - t * u) - l(v) * (u - t * v) - r**3 * (kernel + ENERGY / 210)
    else:
        mu = Q(data['lambda'], d)
        assert mu >= 0

        def slot(close, x):
            lo, hi = (SHORT, ABOVE) if close else (BELOW, Q(2))
            chord = lo + (hi - lo) * x
            product = 1 - chord * chord * Q(1, 2)
            return chord, product, product - CUT if close else 0
        (s, u, du), (q, v, dv) = slot(near[0], X), slot(near[1], Y)
        kernel += 2 * K(u, v, t) + (K(u, u, one) + K(v, v, one) + mu * (du + dv)) * Q(1, others)
        P = s * q * (r**2 - l(u) * (v - t * u) - l(v) * (u - t * v) - r**3 * (kernel + (ENERGY - mu * Q(255, 1000)) / 190))
        P += r**3 * (q * (1 - l(u) * (1 + u) * Q(1, 2)) + s * (1 - l(v) * (1 + v) * Q(1, 2))) * Q(1, others)
    return P, determinant(u, v, t)


def prove(case):
    if case == ('degree_9',):
        f = MarkedPoint(*case)
        assert (f.d, f.theta) == (9, Q(299, 1000))
        return f.prove()
    value, boxes = loss(*inequality(*case))
    assert value == 0
    return boxes


def main():
    cases = [('cap',), ('crowding', (1, 1)), ('crowding', (0, 1)), ('crowding', (0, 0)), ('degree_9',)]
    with ProcessPoolExecutor(int(os.getenv('WORKERS', 4)), mp.get_context('fork')) as pool:
        boxes = list(pool.map(prove, cases))
    print('PASS every direction has a product above .806,', boxes[0], 'boxes')
    print('PASS crowding above .675 is below .255,', sum(boxes[1:4]), 'boxes')
    print('PASS no point has nine products >= .299,', boxes[4], 'boxes')


if __name__ == '__main__':
    main()
