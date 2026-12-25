"""Step 1.10, the sum of twelfth powers and the diagonals of a crossing.
AnalyticArguments/part1_minimizers.md, Sections 10.1 and 10.2.

power_0.json, power_1.json   certificates of triple_sums.OneClass for H_0 = htarget, with rho = weight and mu = hmult"""
import multiprocessing as mp
from concurrent.futures import ProcessPoolExecutor

from triple_sums import N, OneClass, Q, U, X, Y, Z

CONTACT, CAP = Q(44, 100), Q(7915, 10**4)
BOUND = {0: Q(2081, 1000), 1: Q(1696, 1000)}


class PowerSum(OneClass):
    def __init__(self, name):
        super().__init__(name)
        data, unit = self.data, 2**self.data['scale']
        assert self.box == [(Q(-1), CONTACT), (CONTACT, CAP)] and data['power'] == 12 and not any(self.linear)
        self.rho, self.mu, self.H = Q(data['weight'], unit), Q(data['hmult'], unit), data['htarget']
        assert self.rho > 0 and self.mu >= 0 and self.H in BOUND

    def triple(self, j):
        P, D = super().triple(j)
        P -= self.rho * sum(w**12 for w in (X, Y, Z)[3 - j:]) * Q(1, N - 2)
        P -= self.mu * (int(j == 3) - Q(2 * j, N - 2) + Q(76 - self.H, self.count))
        return P, D


def power(name):
    f = PowerSum(name)
    losses, boxes = f.losses([Q(16, 10**7)] * 4)
    # U >= E >= base - count * loss + rho W_12 + mu (H - H_0)
    assert U - f.base() + f.count * max(losses) < f.rho * BOUND[f.H]
    return f.H, boxes


def crossing(H, side, omitted, retained):
    """Four sides with 4 w(sqrt((1+u)(1+v))/2) <= W_12 imply sqrt((1+u)(1+v))/2 < side for the diagonals u and v."""
    side, omitted, retained = (Q(x, 10**5) for x in (side, omitted, retained))
    assert 4 * (side - CONTACT)**12 > BOUND[H] * (CAP - CONTACT)**12
    assert 2 * side - 1 <= omitted and 4 * side**2 <= (1 + CONTACT) * (1 + retained)


def main():
    with ProcessPoolExecutor(2, mp.get_context('fork')) as pool:
        for H, boxes in pool.map(power, ['power_0', 'power_1']):
            print(f'PASS sum of twelfth powers below {("2.081", "1.696 with a pentagon")[H]}, {boxes} boxes')
    assert 3 * (1 - CAP) > 1 - CONTACT  # the quotient in Section 10.2 is increasing
    crossing(0, 77290, 54580, 65940)
    crossing(1, 76725, 53450, 63530)
    print('PASS omitted diagonals below .5458 and .5345, retained diagonals below .6594 and .6353')


if __name__ == '__main__':
    main()
