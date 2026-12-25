"""Steps 1.5 and 1.7. Degrees, and inequalities between the numbers of contacts, contact triangles and 4-cliques.

degree_3.json, degree_8.json                    every point has between 4 and 7 contacts
H440.json, m440.json, v440.json                 H <= 1, m >= 50, n_4 + n_7 <= 8
m2q.json, Hq.json, m3q.json                     m - 2q >= 50, H + q <= 5, m - 3q >= 47
AnalyticArguments/part1_minimizers.md, Section 6. H = T_3 - 2m + 76, V = n_4 + n_7."""
import multiprocessing as mp
import os
from concurrent.futures import ProcessPoolExecutor

from triple_sums import N, MarkedPoint, OneClass, Q, U, X, Y, Z

CONTACT, CAP = Q(44, 100), Q(7915, 10**4)


def affine(name):
    """(a, b, c, d) with a m + b H + c V >= d for all configurations with E <= U."""
    f = OneClass(name)
    assert f.box == [(Q(-1), CONTACT), (CONTACT, f.box[1][1])]
    micro, weighted = {'H440': (10, False), 'm440': (3, True), 'v440': (2, True)}[name]
    l, boxes = f.losses([Q(micro, 10**6)] * 4)
    a, b, c, d = f.linear
    if weighted:  # the four classes have 1330 - 19 m + W - T, 19 m - 2 W + 3 T, W - 3 T and T triples
        a += (N - 2) * (l[1] - l[0])
        b += -l[0] + 3 * l[1] - 3 * l[2] + l[3]
        c += l[0] - 2 * l[1] + l[2]
        most = l[0]
    else:
        most = max(l)
    # E + (a + 2b + 10c) m + b H + c V + d - 76 b - 315 c >= bound
    bound = f.base() - f.count * most
    return (a + 2 * b + 10 * c, b, c, bound - U - d + 76 * b + 315 * c), boxes


def holds(cut, *x):
    return sum(c * v for c, v in zip(cut, x)) >= cut[-1]


def crossing_constants():
    """The inequality (4) for the six products of a crossing."""
    p, c, t, lam = (1 + CONTACT) / 2, Q(1336, 10000), Q(307, 1000), Q(823, 1000)
    h = t * t
    assert 0 < t < 1 and 0 < c and p > CAP * CAP and CAP >= p
    assert p * (p + (1 - p) * t)**2 > CAP * CAP * (p + (1 - p) * h)
    assert (1 - p)**2 - 2 * c * p < 0
    assert p * (1 - p) - 2 * c * p + ((1 - p)**2 - 2 * c * p) * h / 2 - 2 * c * c * h * (1 + h / 2)**2 > 0
    assert 0 < lam <= (1 - h) * p / CAP
    return p, c, lam


def with_cliques(name):
    """(a, b, c, e, d) with a m + b H + c V + e q >= d."""
    p, c, lam = crossing_constants()
    f = OneClass(name)
    assert f.box == [(Q(-1), CONTACT), (CONTACT, CAP)]
    mu, debit = (Q(f.data[k], 2**f.data['scale']) for k in ('mu', 'debit'))
    assert mu >= 0 and debit > 0

    def g(x):
        return x - p + (x - p)**2 / (4 * c)
    P, D = f.triple(3)
    u, v, w = [CONTACT + (CAP - CONTACT) * r for r in (X, Y, Z)]
    marked = P - debit - mu * (g(v) + g(w) - lam * (u - CONTACT))  # u is the product of the diagonal
    micro = {'m2q': 3, 'Hq': 4, 'm3q': 2}[name]
    l, boxes = f.losses([Q(micro, 10**6)] * 5, [(marked, D)])
    a, b, c, d = f.linear
    a += (N - 2) * (l[1] - l[0])
    b += -l[0] + 3 * l[1] - 3 * l[2] + l[3]
    c += l[0] - 2 * l[1] + l[2]
    bound = f.base() - f.count * l[0]
    return (a + 2 * b + 10 * c, b, c, 4 * (l[4] - l[3] - debit), bound - U - d + 76 * b + 315 * c), boxes


def degree(name):
    f = MarkedPoint(name)
    assert (f.d, f.theta) == {'degree_3': (3, CONTACT), 'degree_8': (8, Q(43, 100))}[name]
    return None, f.prove()


def run(name):
    return degree(name) if name.startswith('degree') else affine(name) if name.endswith('440') else with_cliques(name)


def main():
    names = ['degree_3', 'degree_8', 'H440', 'm440', 'v440', 'm2q', 'Hq', 'm3q']
    with ProcessPoolExecutor(int(os.getenv('WORKERS', 4)), mp.get_context('fork')) as pool:
        out = dict(zip(names, pool.map(run, names)))
    cut = {name: c for name, (c, _) in out.items()}
    print('PASS degrees 4 to 7')
    # The inequalities are affine, so it is enough to test the end points of the ranges.
    assert cut['H440'][1] < 0 and not any(holds(cut['H440'], m, 2, v) for m in (0, 210) for v in (0, 2205))
    assert not any(holds(cut['m440'], m, h, v) for m in (0, 49) for h in (-22, 1) for v in (0, 21))
    assert cut['v440'][2] < 0 and not any(holds(cut['v440'], m, h, 9) for m in (50, 73) for h in (-70, 1))
    print('PASS H <= 1, m >= 50, n_4 + n_7 <= 8')
    bad = {'m2q': lambda m, h, q: m - 2 * q < 50, 'Hq': lambda m, h, q: h + q > 5, 'm3q': lambda m, h, q: q <= 5 and m - 3 * q < 47}
    for name, wrong in bad.items():
        assert not any(holds(cut[name], m, h, v, q) for m in range(50, 74) for h in (0, 1) for v in (0, 8)
                       for q in range(m // 2 + 1) if wrong(m, h, q))
    print('PASS m - 2q >= 50, H + q <= 5, m - 3q >= 47;', sum(n for _, n in out.values()), 'boxes')


if __name__ == '__main__':
    main()
