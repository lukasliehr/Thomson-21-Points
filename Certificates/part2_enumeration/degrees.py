"""Step 2.1, and the tables for step 2.3. One inequality for all triangulations.

    python3 degrees.py        writes degree_table.h and shared_table.bin into build/, after kernels/build.sh family

degree_coefficients.json has the coefficients in units of 10^-8: angle[d-4] for a vertex of degree d, z[l-1] for the Legendre
degree l, link = price of a weak edge and of a crossing, weak = multiplier of the inequality of step 1.11 at weak edges.
The program computes lower bounds in the same units with integers and balls:
    base        all terms that do not depend on the triangulation, among them 153 times the minimum over a pair that is no edge
    vertex[d]   -2 pi angle[d-4]
    face[...]   the minimum over a face with given degrees, for the 35 sorted triples of degrees
If base + the sum over the vertices + the sum over the faces is positive, the triangulation is no completion of a minimizer.
degree_table.json contains these numbers. shared_table.bin contains for every triple of degrees the minima on a coarse
partition of the products into 6 weak and 14 strong intervals, for agree.cpp."""
import itertools
import json
import math
import sys
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from flint import arb as A
from flint import ctx

here = Path(__file__).resolve().parent
kernels = here.parent / 'kernels'
sys.path.insert(0, str(kernels))
from tables import intervals

if not __debug__ or sys.byteorder != 'little':
    raise RuntimeError('Assertions and a little-endian machine required')
ctx.prec = 128
S, U, P = 10**8, 16764162240, 1 << 28  # units of the coefficients, 167.6416224 in these units, units of the tables
NODES = 96
TRIPLES = list(itertools.combinations_with_replacement(range(5), 3))


def down(x):
    return int(x.lower().floor().unique_fmpz())


def up(x):
    return int(x.upper().ceil().unique_fmpz())


def radial(grid, z, unit):
    """Lower values of f - 2 sum z_l P_l at the nodes, minus the interpolation loss of the adjacent cells."""
    weight = [2 * A(k) / S for k in z]
    third = [0 if k < 3 else math.factorial(k + 3) // (48 * math.factorial(k - 3)) for k in range(1, len(z) + 1)]
    out = []
    for i, (u, h, _) in enumerate(grid):
        x, step = A(u.numerator) / u.denominator, A(h.numerator) / h.denominator
        after = grid[min(i + 1, len(grid) - 1)][0]
        assert u - grid[max(0, i - 1)][0] <= h and after - u <= h
        b = A(after.numerator) / after.denominator
        y, d1, d2 = [A(1), x], [A(0), A(1)], [A(0), A(0)]  # P_k, P_k', P_k''
        for k in range(1, len(z)):
            y.append(((2 * k + 1) * x * y[-1] - k * y[-2]) / (k + 1))
            d1.append(((2 * k + 1) * (y[-2] + x * d1[-1]) - k * d1[-2]) / (k + 1))
            d2.append(((2 * k + 1) * (2 * d1[-2] + x * d2[-1]) - k * d2[-2]) / (k + 1))
        second = 3 / (2 - 2 * b)**2 / (2 - 2 * b).sqrt() + sum(w * (step * v - s) for w, v, s in zip(weight, third, d2[1:]))
        value = 1 / (2 - 2 * x).sqrt() - sum(w * s for w, s in zip(weight, y[1:]))
        out.append(down(value * unit) - max(0, up(second * step**2 * unit / 8)))
    return out


def face_tables(folder):
    """The tables of kernels/tables.py for the faces: angles, losses, multiplier terms, admissible nodes, segments."""
    n = NODES
    with open(folder / f'tab{n}-640.bin', 'rb') as f:
        assert np.fromfile(f, 'i4', count=3)[:2].tolist() == [n, 640]
        f.seek(12 + (640 * 18 + n) * 29 * 4)
        V = np.fromfile(f, 'i4').reshape(n**3, 16)
    X = np.fromfile(folder / f'extra{n}.bin', 'i4').reshape(n**3, 6)
    with open(folder / f'bd{n}.bin', 'rb') as f:
        size, m = np.fromfile(f, 'i4', count=2)
        state, cross = np.fromfile(f, 'i4', count=n**3), np.fromfile(f, 'i4').reshape(m, 3)
    assert size == n and np.abs(X.astype('i8')).max() <= 4 * P and np.abs(V.astype('i8')).max() <= 4 * P
    inside = V[:, 12] >= 0
    a, b, r = cross[inside[cross[:, 0]] & inside[cross[:, 1]]].T
    assert np.all((0 <= r) & (r < 65536))
    return V[:, 0::4][:, :3].astype('i8'), V[:, 12].astype('i8'), X, np.nonzero(inside & (state == 1))[0], a, b, r


def main():
    c = json.loads((here / 'degree_coefficients.json').read_text())
    L, z, q, p = c['angle'], c['z'], c['weak'], c['link']
    assert len(L) == 5 and all(type(j) == int and 0 <= j <= S for j in L + z + [q, p]) and 1 <= len(z) <= 18
    n, grid = NODES, intervals(NODES, 18)
    angle, loss, X, valid, ca, cb, r = face_tables(kernels / 'build/family')
    phi = np.array(radial(grid, z, P), dtype='i8')
    assert np.abs(phi).max() < 2 * P
    H = phi * S + np.array([t[2] for t in grid], dtype='i8') * p * P
    fixed = (H[:, None, None] + H[None, :, None] + H[None, None, :]).ravel() + 2 * q * X[:, :3].sum(1)  # units 1/(2 P S)
    weak = n // 3
    assert all(t[2] == (i < weak) for i, t in enumerate(grid))
    bins = []
    for first, last, count in [(0, weak - 1, 6), (weak, n - 1, 14)]:
        h = [first + (last - first) * i // count for i in range(count + 1)]
        bins += [slice(x, y + 1) for x, y in zip(h, h[1:])]

    def minima(degrees):
        """Minimum over the face, and on the products of the coarse intervals. A segment that ends at a node with
        negative shifted determinant counts at its lower end."""
        w = [L[d] for d in degrees]
        y = fixed.copy()
        for j in range(3):
            y += angle[:, j] * (2 * w[j])
        y -= 2 * (sum(w) - 3 * min(w)) * loss  # the common part of the angles is concave
        f = np.full(len(y), 2**61, dtype='i8')
        f[valid] = y[valid]
        x, diff = y[ca], y[cb] - y[ca]
        rising = diff > 0
        np.minimum.at(f, ca[rising], x[rising] + (diff[rising] >> 16) * r[rising])
        f = f.reshape(n, n, n)
        for _ in range(3):
            f = np.stack([f[s].min(0) for s in bins], axis=2)
        f = f // (2 * P)
        return int(f.min()), np.minimum(f, 900000000)

    face, shared = [], {}
    for degrees in TRIPLES:
        low, f = minima(degrees)
        face.append(low)
        for perm in itertools.permutations(range(3)):  # all orientations, without assumptions on the rounding
            key = tuple(degrees[j] for j in perm)
            g = f.transpose(perm)
            shared[key] = np.minimum(shared[key], g) if key in shared else g

    def outside(l, h, price):
        step = (h - l) / 4096
        return min(radial([(l + i * step, step, 0) for i in range(4097)], z, S)) + price

    pair = min(outside(Q(-1), Q(44, 100), 0), outside(Q(44, 100), Q(546, 1000), p))
    base = -U - 21 * sum(z) - 7 * p + 153 * pair
    vertex = [-up(A.pi() * 2 * k) for k in L]
    table = dict(base=base, vertex=vertex, face=face)
    path = here / 'degree_table.json'
    if '--write' in sys.argv:
        path.write_text(json.dumps(table) + '\n')
    assert json.loads(path.read_text()) == table
    build = here / 'build'
    build.mkdir(exist_ok=True)
    lookup = dict(zip(TRIPLES, face))

    def c_list(x):
        assert all(abs(v) <= 10**11 for v in x)
        return '{' + ','.join(f'{v}LL' for v in x) + '}'
    (build / 'degree_table.h').write_text(
        f'static const long long deg_base={base}LL;\nstatic const long long deg_vertex[5]={c_list(vertex)};\n'
        f'static const long long deg_face[125]={c_list([lookup[tuple(sorted(t))] for t in itertools.product(range(5), repeat=3)])};\n')
    cube = np.stack([shared[t] for t in itertools.product(range(5), repeat=3)])
    assert cube.shape == (125, 20, 20, 20) and cube.min() >= 0
    with open(build / 'shared_table.bin', 'wb') as f:
        np.array([len(bins), base, *vertex], 'i8').tofile(f)
        np.ascontiguousarray(cube, dtype='i4').tofile(f)
    print('PASS table of the degrees, base', base, 'faces', min(face), 'to', max(face))


if __name__ == '__main__':
    main()
