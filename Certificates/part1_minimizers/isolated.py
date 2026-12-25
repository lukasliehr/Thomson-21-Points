"""Step 1.10. Common neighbours of U and V in the completion that are adjacent to no other common neighbour.
AnalyticArguments/part1_minimizers.md, Section 10.5."""
import numpy as np

from link_angles import ANGLE, COS, UNIT, Faces, chain


def largest_product(H, budget, lam, count):
    """An upper bound for U.V in units of 10^-12, if there are count isolated common neighbours, and the sum of w is at most
    budget/1000. lam/1000 is the number lambda."""
    f = Faces(lam, 1, 1500, two_weak=H > 0)
    costs = f.cost + f.add[:, None]
    total, out = costs, []
    lower, upper = f.corners[-1][1], f.corners[0][1]  # bounds for sqrt((1-p^2)(1-q^2))
    pq = f.corners[-1][0]
    for faces in range(2, 6):
        total = chain(total, costs)
        if faces < 3:
            continue
        angle = total + (count - 1) * f.add[:, None] + count * f.add[None, :] - (lam * ANGLE * budget + 999999) // 1000000
        assert angle.min() >= 0
        cosine = COS[np.minimum(angle, len(COS) - 1)] + 2
        bound = pq - ((-cosine * np.where(cosine < 0, lower, upper + 1)) // UNIT)
        bound[angle * 7 > 22 * ANGLE] = -UNIT**2  # an angle above pi does not belong to the shorter path
        out.append(int(bound.max()))
    return max(out)


def main():
    for H, budget, rows in ((0, 2081, ((200, 388), (175, 334), (165, 306))), (1, 1696, ((195, 398), (175, 351), (165, 325)))):
        for count, (lam, bound) in enumerate(rows, 1):
            value = largest_product(H, budget, lam, count)
            assert value < bound * 10**9
            print(f'PASS H = {H}, {count} isolated common neighbours: product below .{bound}, found .{value // 10**6:06}', flush=True)


if __name__ == '__main__':
    main()
