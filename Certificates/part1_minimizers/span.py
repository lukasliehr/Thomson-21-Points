"""Step 1.10. The common neighbours of two points U, V that are no edge of the completion.
AnalyticArguments/part1_minimizers.md, Section 10.6."""
import multiprocessing as mp
import os
from concurrent.futures import ProcessPoolExecutor
from math import isqrt

import numpy as np

from link_angles import ANGLE, B, COS, H2, LOW, UNIT, A, Faces, angle_below, chain


def base_angles(r, t, upper):
    """Bounds for F_t(p, q), the sum of the angles at U and V between the base UV and a point with products p, q in r."""
    p = r[:, None]
    den = np.array([isqrt(UNIT * UNIT - int(k)**2) for k in r], dtype=np.int64)
    base = isqrt(UNIT * UNIT - t * t)
    num = UNIT * (r * UNIT - p * t)
    small, large = (den * base)[:, None], ((den + 1) * (base + 1))[:, None]
    if upper:
        cosine = num // np.where(num >= 0, large, small)
        g = np.searchsorted(-COS - 2, -cosine, side='left')
        g = np.where(g < len(COS), g, (ANGLE * 22 + 6) // 7)
    else:
        g = angle_below(-((-num) // np.where(num >= 0, small, large)))
    return g + g.T


def chains(lam, step, least, H):
    """(bins, D) with a lower bound D for chains of least to seven faces, with the weights of both end edges."""
    f = Faces(lam, 2, step, two_weak=H > 0)
    costs = f.cost + f.add[:, None]
    total = costs
    best = total + f.add[None, :] if least == 1 else np.full(total.shape, 10**8, dtype=np.int64)
    for faces in range(2, 8):
        total = chain(total, costs)
        if faces >= least:
            best = np.minimum(best, total + f.add[None, :])
    return f, best


def budget(lam, W):
    return (ANGLE * lam * W + 999999) // 1000000


def same_side(lam, W, H, lowest, least):
    """No two common neighbours on the same side of UV are separated by at least `least` faces at U and at V, if the product
    of U and V lies between lowest and .546. W/1000 is the budget. Returns the number of intervals."""
    f, D = chains(lam, 3000, least, H)

    def test(t0, t1):
        inner, outer = base_angles(f.hi, t0, False), base_angles(f.lo, t1, True)
        if (chain(chain(D, inner), D.T) - outer).min() > budget(lam, W):
            return 1
        assert t1 - t0 >= 2000
        middle = (t0 + t1) // 2
        return test(t0, middle) + test(middle, t1)
    return test(lowest, 546000)


def around(lam, H, highest, least):
    """The outermost common neighbours on both sides, separated by at least `least` faces at U and at V. Then the product of
    U and V is above highest."""
    f, D = chains(lam, 4000, least, H)
    E = -base_angles(f.lo, highest, True)
    return int((chain(chain(D, E), D.T) + E).min()) > budget(lam, 1696 if H else 2081)


def run(task):
    name, *arguments = task
    return {'same_side': same_side, 'around': around}[name](*arguments)


def main():
    # .546 is smaller than the largest possible product for all products of a common neighbour, and F_t is monotone.
    assert (546000 * UNIT - LOW * B)**2 < (UNIT**2 - LOW**2) * (UNIT**2 - B**2)
    assert 546000 * UNIT + B * (B - LOW) < UNIT**2
    assert 2 * LOW**2 > (UNIT - 821000) * UNIT
    tasks = [('same_side', 145, 2081, 1, -821000, 2)]
    # Three common neighbours: two on one side. Four: two such pairs, and one has at most half of the budget.
    tasks += [('same_side', lam, W, H, t, 1) for H, W, lam, t in ((0, 2081, 125, 485000), (1, 1696, 170, 460000), (0, 1041, 270, 400000), (1, 848, 330, 380000))]
    tasks += [('around', lam, H, t[H], least) for H in (0, 1) for least, lam, t in ((2, 100, (-730000,) * 2), (3, 150, (-454000,) * 2), (4, 175, (230000, 290000)))]
    with ProcessPoolExecutor(int(os.getenv('WORKERS', 4)), mp.get_context('fork')) as pool:
        out = list(pool.map(run, tasks))
    assert all(out)
    print('PASS two common neighbours on the same side are adjacent,', out[0], 'intervals')
    print('PASS products with three and with four common neighbours,', sum(out[1:5]), 'intervals')
    print('PASS lower bounds for the products by the number of faces around the common neighbours')
    # Two adjacent common neighbours. A face with two weak edges at U or V has the sum of products at least .71.
    least = 710000
    assert (2 * H2 - least)**2 > 2 * (UNIT - H2) * (UNIT + B - 2 * H2)
    for total, bound in ((2 * (LOW + A), -696000), (LOW + A + least, -707000)):
        assert total**2 > 4 * (UNIT + bound) * (UNIT + B)
    print('PASS two adjacent common neighbours: product above -.696, and above -.707 with a pentagon')


if __name__ == '__main__':
    main()
