"""A test of the formulas of step 6.1 in floating point. It is not part of the proof.

    python3 evaluate.py [NAME]        default Nrr

At six configurations near the saddle point Z the program evaluates all weighted squares of the clusters directly. Their sum
must agree with the polynomials that certificate.cluster_sums distributes over the triples, up to the sum of the rests. At the
configurations in the cell it tests the inequality of step 6.1."""
import sys
from itertools import combinations

import numpy as np
from numpy.polynomial.chebyshev import chebvander

from certificate import SIDES, Certificate, basis, bound, cluster_sums, expand, here, load, pairs


def main(name):
    ct, clusters = Certificate(expand(load(name + '.xz'))), load(name + '.clusters.xz')
    moved, rest = cluster_sums(ct, clusters)
    B, G = float(bound(ct, clusters)['bound']), clusters['permutations']
    Z = np.loadtxt(here / '../part5_balls/Z.txt')
    Z /= np.linalg.norm(Z, axis=1)[:, None]
    rng = np.random.default_rng(5)
    for trial in range(6):
        Y = Z + rng.normal(size=Z.shape) * .015 * trial
        Y /= np.linalg.norm(Y, axis=1)[:, None]
        t = Y @ Y.T
        x = np.zeros((21, 21))
        for i, j in pairs:
            x[i, j] = x[j, i] = (t[i, j] - float(ct.pair[i, j]['mid'])) / float(ct.pair[i, j]['rad'])
        direct = 0.
        for c in clusters['clusters']:
            for p in G:
                v = [p[a] for a in c['v']]
                y = np.array([x[v[a], v[b]] for a, b in SIDES])
                values = chebvander(y, 3)
                for block in c['blocks']:
                    b = np.prod(values[np.arange(6), np.array(basis(6, block['deg'])[0])], axis=1)
                    square = np.sum((np.array(block['F']['m'], float) / 2.**block['F']['e'] @ b)**2)
                    w = block['w']
                    if w[0] == 'box':
                        square *= 1 - y[w[1]]**2
                    elif w[0] == 'minor':
                        square *= np.linalg.det(t[np.ix_([v[a] for a in w[1]], [v[a] for a in w[1]])])
                    direct += square / len(G)
        through = 0.
        for triple, h in moved.items():
            T = [chebvander(np.array([x[e]]), 6)[0] for e in combinations(triple, 2)]
            through += sum(float(q) * T[0][i] * T[1][j] * T[2][k] for (i, j, k), q in h.items())
        energy = sum((2 - 2 * t[e])**-.5 + sum(float(q) * t[e]**n for n, q in enumerate(ct.pair[e]['extra'])) for e in pairs)
        inside = all(abs(x[e]) <= 1 for e in pairs)
        print(f'{"inside " if inside else "outside"} squares {direct:.9f}, through the triples {through:.9f}, allowed difference {float(rest):.1e}, '
              f'left side minus B {energy - B:.6f}', flush=True)
        assert not inside or abs(direct - through) <= float(rest) + 1e-9 and energy >= B
    print('PASS the formulas of', name, 'agree with a direct evaluation')


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'Nrr')
