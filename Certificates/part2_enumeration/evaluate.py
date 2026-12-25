"""The family inequality directly from its formula, in floating point. This documents the formula of
AnalyticArguments/part2_enumeration.md, Section 4, and is not part of the proof.

    python3 evaluate.py [FILE [COUNT]]        after kernels/build.sh family

For COUNT triangulations of a file in vectors/ the right side of the theorem is computed with minima over fine grids of
admissible points. It is compared with the integer S of kernels/family.cpp. S 2^-52 must be smaller. The difference is the
interpolation loss of the tables."""
import sys
from itertools import combinations
from pathlib import Path

import numpy as np

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent / 'kernels')]
import vectors
from graphs import triangulation

U, H2 = 167.6416224, .806**2
ROWS = [0, 9, 12, 16, 19, 21, 25]  # F_l has the rows ROWS[l-1] to ROWS[l] - 1


def split(x):
    """The coefficients by their names in the theorem."""
    x = np.asarray(x, float) / 2**24
    F = x[:525].reshape(25, 21)
    c = dict(F=F, Z=[F[a:b].T @ F[a:b] for a, b in zip(ROWS, ROWS[1:])], Lambda=x[525:546], V=x[546:603], p=x[945:966], beta=x[987:991],
             kappa=x[991], g=x[992:1049], h=x[1049:1106], delta=x[1106:1163], omega=x[1163:1220])
    uv = x[603:945].reshape(57, 2, 3)
    return c | dict(u=uv[:, 0], v=uv[:, 1])


def radial(t, kappa, z):
    """kappa f(t) - 2 sum z_l P_l(t)"""
    P = [np.ones_like(t), t]
    for k in range(1, 6):
        P.append(((2 * k + 1) * t * P[k] - k * P[k - 1]) / (k + 1))
    return kappa / np.sqrt(2 - 2 * t) - 2 * sum(z[l] * P[l + 1] for l in range(6))


def interval(adjacent, i, j, opposite):
    """The interval of a pair that is no edge."""
    common = adjacent[i] & adjacent[j]
    c = len(common)
    if opposite and not (c >= 3 and any(not adjacent[k] & common for k in common)):
        top = .546
    else:
        c = 1 if opposite else c
        top = {0: .02, 1: .398, 2: .351}.get(c, .325)
    return 2 * c * .299**2 / (1 + (c - 1) * .792) - 1 if c else -1., top


def face_minimum(c, face, sides, edges, contacts, weak):
    """The minimum of B_F over a grid. contacts and weak are the nodes on the two sides of .44."""
    least = np.inf
    for state in np.ndindex(2, 2, 2):  # 1: this side is weak
        if sum(state) == 3:
            continue
        t = np.meshgrid(*[weak if s else contacts for s in state], indexing='ij')
        D = 1 + 2 * t[0] * t[1] * t[2] - t[0]**2 - t[1]**2 - t[2]**2
        value = 0.
        for a in range(3):
            (e, s), tau = sides[a], (1, -1, 1)[a]
            i, j = edges[e]
            ta, tb, tc = t[a], t[(a + 1) % 3], t[(a + 2) % 3]
            u, v, R = c['u'][e], c['v'][e], tb + tc - 1 - ta
            price = c['beta'][0] + c['beta'][1] - c['p'][i] - c['p'][j]
            value = value + .5 * (radial(ta, c['kappa'], [Z[i, j] for Z in c['Z']]) + price * state[a]) + s * c['V'][e] * (ta - .65)
            value = value + c['Lambda'][face[a]] * np.arccos((ta - tb * tc) / np.sqrt((1 - tb**2) * (1 - tc**2)))
            value = value + (s * u[0] + v[0]) * (tb + tc) / np.sqrt(2 + 2 * ta) + tau * (s * u[1] + v[1]) * (tc - tb) / np.sqrt(2 - 2 * ta)
            value = value + (u[2] + s * v[2]) * np.sqrt(D / (1 - ta**2))
            if state[a]:
                value = value + s * (c['g'][e] + c['h'][e] * (ta - .44)) + c['delta'][e] * R / np.sqrt(D)
            else:
                value = value + c['omega'][e] * R
        if sum(state):  # condition (1)
            y, r = [q - H2 for q in t], 1 - H2
            value = np.where(r**3 + 2 * y[0] * y[1] * y[2] - r * (y[0]**2 + y[1]**2 + y[2]**2) >= 0, value, np.inf)
        least = min(least, value.min())
    return least


def right_side(record, x):
    c = split(x)
    adjacent, edges, faces, opposite = triangulation(record)
    third = [sorted(q) for q in opposite]
    b, p, z = c['beta'], c['p'], c['beta'][3]
    total = -c['kappa'] * U - (c['F']**2).sum() - 2 * np.pi * c['Lambda'].sum() - 10 * b[0] - 7 * b[1] - 5 * b[2] - 8 * z
    total += sum(p[i] * (len(adjacent[i]) - (6 if p[i] >= 0 else 5)) - max(0, abs(p[i]) - z) for i in range(21))
    size_u, size_v = np.linalg.norm(c['u'], axis=1), np.linalg.norm(c['v'], axis=1)
    for i, j in combinations(range(21), 2):
        if j in adjacent[i]:
            continue
        on = [e for e in range(57) if third[e] == [i, j]]
        low, high = interval(adjacent, i, j, on)
        price, least = 2 * b[0] + b[1] + b[2] + p[i] + p[j], np.inf
        for l, h, omitted in ((low, min(high, .44), 0), (.44, high, 1)):
            if l <= h:
                t = np.linspace(l, h, 2000)
                N = radial(t, c['kappa'], [Z[i, j] for Z in c['Z']]) - size_u[on].sum() * np.sqrt(2 - 2 * t) - size_v[on].sum() * np.sqrt(2 + 2 * t)
                least = min(least, (N + omitted * price).min())
        total += least
    seen = set()
    triples = [f for f in combinations(range(21), 3) if all(j in adjacent[i] for i, j in combinations(f, 2))]
    for face, sides in zip(triples, faces, strict=True):
        signed = [(e, -1 if e in seen else 1) for e in sides]
        seen.update(sides)
        total += face_minimum(c, face, signed, edges, np.linspace(.44, .792, 36), np.linspace(.299, .44, 14))
    return total


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else sorted((here / 'vectors').glob('*.xz'))[0]
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    records, nodes, x = next(vectors.blocks(path))
    for i in np.linspace(0, len(records) - 1, count).astype(int):
        S = vectors.library(nodes[i]).proof(records[i].ctypes.data, x[i].ctypes.data) / 2**52
        value = right_side(records[i].tobytes().decode().strip(), x[i])
        print(f'triangulation {i}, {nodes[i]} nodes: S = {S:.5f}, formula {value:.5f}, difference {value - S:.5f}', flush=True)
        assert value >= S
    print('PASS the integer values are below the formula')
