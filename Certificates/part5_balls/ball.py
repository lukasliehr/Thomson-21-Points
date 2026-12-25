"""Steps 5.3 and 5.4: a ball around one of nine tables C = Z, T, B1, ..., B7.

    python3 ball.py C             5 to 16 minutes, one thread
    python3 ball.py C --base      only the polynomial in the three soft directions, in integers
    python3 ball.py C --write     writes C_base.xz

Statement: let x be a configuration with aligned distance d(x, C) <= R - 1e-5, or with products within r of those
of C in the Euclidean norm of R^210 (R and r are listed in centers.json). Then E(x) > U = 167.6416224, or a
relabelling of x lies in a ball that is treated by another statement:
    C = Z              the ball d(x, P) <= .17399 of the local theorem
    C = T              the ball about Z
    all other tables   the balls about Z and T.
The proof is in AnalyticArguments/part5_balls.md, Sections 1, 2 and 4. All decisions use integers or balls. Double
precision only proposes norms and rotations, which are then verified."""
import json
import lzma
import sys
import time
from fractions import Fraction
from itertools import product
from math import comb

import numpy as np
from flint import fmpz_mat

from expansion import (TAU, A, Expansion, Mat, T, U0, act, add, asmat, cap, cols, ctx, eye, frommat, hcat, here, inds, linear, m, n,
                       normmat, p, pd, plus, polystack, rowblock, rowmax, s, sc, scale, small, sym, table, vcat)

ctx.prec = 120
CENTERS = json.loads((here / 'centers.json').read_text())
DEGREE, BITS = 32, 80           # of the soft polynomial, and of its integer coefficients
Q_SHARE, L_SHARE = A('.22'), A('.45')
begin = time.monotonic()


def note(*args):
    print(f'{time.monotonic() - begin:6.0f} s ', *args, flush=True)


def number(a):
    return np.array([[float(x.mid()) for x in r] for r in a.tolist()])


def above(x, factor=1.01):
    return A('%.6g' % (float(x) * factor + 1e-9))


def norm_bound(a):
    """A verified bound for the operator norm of a, slightly above its value."""
    t = above(np.linalg.norm(number(a), 2))
    cap(a, t)
    return t


def row_bound(a):
    t = above(np.sqrt((number(a)**2).sum(1)).max())
    rowmax(a, t)
    return t


def horner(x, coeff):
    v = A(0)
    for c in reversed(coeff):
        v = c + x * v
    return v


def rotated(X, Y):
    """The rows of Y, rotated to X, minus X, as a column. The rotation comes from double precision, one Newton step
    makes it orthogonal up to 1e-25."""
    u, _, v = np.linalg.svd(number(Y).T @ number(X))
    O = Mat([[A(float(x)) for x in r] for r in u @ v])
    O = (O * 3 - O * T(O) * O) / 2
    small(T(O) * O - eye(3), '1e-25')
    return Mat([[a] for r in (Y * O - X).tolist() for a in r])


class Ball:
    def __init__(self, name):
        self.name, self.data = name, CENTERS[name]
        c = {k: A(v) for k, v in self.data.items()}
        self.R, self.gamma, self.alpha, self.reserve, self.step = (c[k] for k in ('R', 'gamma', 'alpha', 'reserve', 'step'))
        assert all(v > 0 for v in c.values())
        X = table(name + '.txt')
        self.e = e = Expansion(X, '.5')
        # From the distance of the products to the aligned distance.
        rho = A('%.5f' % (np.linalg.eigvalsh(number(T(X) * X))[0] - .0001))
        pd(T(X) * X - eye(3) * rho)
        d, r = self.R - A('.00001'), c['products']
        assert 3 * r**2 < rho**2 and r**2 < d**2 * (rho - d**2 / 2) and d**2 < A('.9999999') * self.R**2
        with lzma.open(here / f'{name}_soft.xz', 'rt') as f:
            w = json.load(f)
        e.split(w['basis'], 13, '.3025' if name == 'Z' else '.2')
        # The soft surface: polynomials of degree at most four in y.
        higher = [g for k in (2, 3, 4) for g in inds(k)]

        def poly(key, size):
            out = {tuple(g): Mat(size, 1, v) / 10**13 for g, v in w[key]}
            assert list(out) == higher
            return out
        self.shift = act(T(e.M), poly('p', m))
        e.base(add(frommat(inds(1), e.Y), act(e.M, self.shift)), poly('rr', n), poly('alpha', p))
        assert max(map(sum, e.P0)) == 20 and max(map(sum, e.G)) == 16 and max(map(sum, e.t)) == 4
        self.known = self.neighbours(X)

    # ---- balls that are treated elsewhere -------------------------------------------------------
    def neighbours(self, X):
        """For the centers of the known balls near C: the products of the displacement w with Y, |w^t M|, |w|^2 and
        the radius."""
        known = {'Z': [], 'T': ['Z']}.get(self.name, ['Z', 'T'])
        out, relabel = [], json.loads((here / 'relabellings.json').read_text())
        for name in known:
            C = table(name + '.txt').tolist()
            radius, seen = A(CENTERS[name]['R']) - A('.00001'), []
            for q in relabel:
                assert sorted(q) == list(range(n))
                w = rotated(X, Mat([C[k] for k in q]))
                v = number(w)
                if np.linalg.norm(v) < .46 and not any(np.linalg.norm(v - z) < 1e-6 for z in seen):
                    seen.append(v)
                    out.append(((T(self.e.Y) * w).entries(), sum(x * x for x in (T(self.e.M) * w).entries()).sqrt(),
                                sum(x * x for x in w.entries()), radius))
        return out

    def covered(self, y):
        """The known balls that contain every configuration at distance <= R with soft coordinates in the box y."""
        y2 = sum(v * v for v in y)
        x2 = (self.R**2 - max(y2.lower(), A(0))).upper()
        x = A(x2).sqrt() if x2 > 0 else A(0)  # bound for the stiff coordinates
        return [i for i, (ys, stiff, w2, r) in enumerate(self.known)
                if self.R**2 * A('1.000001') - 2 * sum(a * b for a, b in zip(y, ys)) + 2 * x * stiff + w2 + A('1e-12') < r**2]

    # ---- the soft polynomial ----------------------------------------------------------------------
    def soft_polynomial(self):
        """E(C) - U + P0(y) + g.P(y) - |G(y) + Z^t g|^2/(4 alpha), where g is the gradient at C, in units of R."""
        e = self.e
        zero = (0, 0, 0)
        G = dict(e.G)
        first = T(e.Z) * e.force
        G[zero] = G[zero] + first if zero in G else first
        a = asmat(G)
        GG = (T(a) * a).tolist()
        J = {k: v[0, 0] for k, v in e.P0.items()}
        for k, v in e.P.items():
            J[k] = J.get(k, A(0)) + (T(e.force) * v)[0, 0]
        J[zero] = J.get(zero, A(0)) + e.energy - U0
        if self.name == 'Z':  # see near_z
            J[zero] += A('.000005')
            for g in ((2, 0, 0), (0, 2, 0), (0, 0, 2)):
                J[g] -= A('.0005')
        for i, x in enumerate(G):
            for j, y in enumerate(G):
                k = plus(x, y)
                J[k] = J.get(k, A(0)) - GG[i][j] / (4 * self.alpha)
        assert max(map(sum, J)) == DEGREE
        return {k: v * self.R**sum(k) for k, v in J.items()}

    def base(self, write=False):
        """The polynomial is positive on |y| <= R outside the known balls. In z = y/R its coefficients are rounded
        to integers in units of 2^-80. The cube |z_i| <= 1 is divided by a tree in depth-first order: 8 = divided into
        eight halves, o = outside |z| <= 1, p = positive, a, b, ... = in this known ball."""
        J, path = self.soft_polynomial(), here / f'{self.name}_base.xz'
        if write:
            data = dict(coefficients=[[*k, int((v.mid() * A(2)**BITS).floor().unique_fmpz())] for k, v in sorted(J.items())])
        else:
            data = json.loads(lzma.open(path).read())
        C = {tuple(r[:3]): r[3] for r in data['coefficients']}
        assert set(C) == set(J) and all(type(v) is int for v in C.values())
        error = int((sum(abs(J[k] - A(C[k]) / A(2)**BITS) for k in C) * A(2)**BITS).upper().ceil().unique_fmpz()) + 1
        d = DEGREE + 1

        def least(j, u):
            """The box has the center u/2^j and half-width 2^-j. With z = (u + v)/2^j the polynomial has integer
            coefficients in v, in units of 2^-(80 + 32 j). Its value is at least the constant one minus the sum of
            the absolute values of the others."""
            a = [0] * d**3
            for (i, k, l), v in C.items():
                a[(i * d + k) * d + l] = v << (j * (DEGREE - i - k - l))
            for x in u:
                power = [x**k for k in range(d)]
                S = fmpz_mat([[comb(k, i) * power[k - i] if k >= i else 0 for k in range(d)] for i in range(d)])
                E = (S * fmpz_mat(d, d * d, a)).entries()
                a = [E[(i * d + k) * d + l] for k in range(d) for l in range(d) for i in range(d)]  # rotate the axes
            return 2 * a[0] - sum(abs(v) for v in a) - (error << (j * DEGREE)) if a[0] > 0 else -1

        def outside(j, u):
            return sum(max(0, abs(x) - 1)**2 for x in u) > 1 << (2 * j)

        def inside(j, u):
            q = 1 << j
            return self.covered([(self.R * A(x - 1) / q).union(self.R * A(x + 1) / q) for x in u])

        count, out = dict(p=0, o=0, known=0), []
        tree = None if write else iter(data['tree'])

        def walk(j, u):
            if write:
                known = [] if outside(j, u) else inside(j, u)
                c = 'o' if outside(j, u) else chr(97 + known[0]) if known else 'p' if j >= 3 and least(j, u) > 0 else '8'
                assert j < 12
                out.append(c)
            else:
                c = next(tree)
            if c == '8':
                for v in product((-1, 1), repeat=3):
                    walk(j + 1, [2 * a + b for a, b in zip(u, v)])
                return
            if c == 'o':
                assert outside(j, u)
            elif c == 'p':
                assert write or least(j, u) > 0
            else:
                assert ord(c) - 97 in inside(j, u)
            count[c if c in 'po' else 'known'] += 1

        walk(0, [0, 0, 0])
        if write:
            data['tree'] = ''.join(out)
            path.write_bytes(lzma.compress(json.dumps(data, separators=(',', ':')).encode(), preset=9 | lzma.PRESET_EXTREME))
        else:
            assert next(tree, None) is None
        note('soft polynomial positive on', count['p'], 'boxes,', count['known'], 'boxes in known balls,', count['o'], 'outside')

    def near_z(self):
        """Only for Z. If d(x, Z) <= .162, then x or TAU x is within .17399 of P. Otherwise the stiff coordinates are
        large or |y| >= .1, and this gives the energy .000005 that is added to the soft polynomial."""
        X, P = self.e.X, table('../minimizer/reference.txt').tolist()
        w = [rotated(X, Mat(P)), rotated(X, Mat([P[i] for i in TAU]))]
        for v in w:
            small(v, '.05357')
        small((w[0] + w[1]) / 2, '.00251')
        r = A('.162')
        assert r**2 + A('.05357')**2 + 2 * r * A('.00251') < A('.17399')**2
        y = A('.1')
        assert Fraction('.0005') * Fraction('.1')**2 >= Fraction('.000005')  # equality, so not in ball arithmetic
        rest, delta = r**2 / A('1.000001') - y**2, y**2 * horner(y, self.shift_norm)
        assert rest > delta**2 and self.reserve * self.e.least * (rest.sqrt() - delta)**2 > A('.000005')

    # ---- the stiff directions -----------------------------------------------------------------------
    def stiff(self):
        e, R = self.e, self.R
        e.transverse()
        assert set(map(sum, e.A2)) == set(range(1, 13)) and set(map(sum, e.A3)) == set(range(1, 9))
        lift = e.lift()
        nv = 2 * p + n
        V0 = lift * T(lift)
        pd(V0)
        t_norm = [row_bound(normmat(e.t, d)) for d in range(1, 5)]
        g_norm = [norm_bound(polystack(linear({i: v for i, v in e.Gv.items() if sum(i) == d}, lambda v: scale(v, e.bb)), d)) for d in range(1, 5)]
        a2_norm = [norm_bound(polystack(e.A2, d)) for d in range(7, 13)]
        ev, vec = np.linalg.eigh(number(V0))
        root = (vec / np.sqrt(ev)) @ vec.T
        a3_norm = []
        for d in range(5, 9):  # singular values of u L are those of u V0^(1/2)
            z = polystack(e.A3, d) * V0
            t = above(np.linalg.norm(number(z) @ root, 2), 1.02)
            pd(V0 * t**2 - T(z) * z)
            a3_norm.append(t)
        note('norms of the higher terms')
        self.loss = self.scalar(t_norm, g_norm, a2_norm, a3_norm)
        Q = self.matrix(lift, V0, nv)
        self.grid(Q)

    def scalar(self, t_norm, g_norm, a2_norm, a3_norm):
        """Upper bound for the terms that are not kept in the matrix polynomial, over 500 shells of |y|."""
        e, R = self.e, self.R

        def rownorm(a):
            return [sum(x * x for x in row).sqrt() for row in a.tolist()]

        def norms(P, d):
            return list(zip(*(rownorm(normmat(P, k)) for k in range(d, 5))))
        moved = act(e.l * e.M, self.shift)
        axes = list(zip(rownorm(e.l * e.M), norms(moved, 2), norms(add(sc(3, e.t), sc(-1, moved)), 1), strict=True))
        worst = A(0)
        for i in range(500):
            lo, r = R * i / 500, R * (i + 1) / 500
            stiff = (R**2 - lo**2).sqrt()
            c = stiff + r**2 * horner(r, self.shift_norm)
            penalty = A(0)
            for w, xx, tt in axes:
                x, q = w * stiff + r**2 * horner(r, xx), w * stiff + r * horner(r, tt)
                assert r * horner(r, t_norm) + x < 1
                rest = 1 - L_SHARE - q**2 / (4 * Q_SHARE)
                assert rest > 0
                penalty = max(penalty, A((x * x / (4 * rest)).upper()))
            z = r * horner(r, g_norm)
            worst = max(worst, A((penalty * z * z + r**7 * horner(r, a2_norm) + c * r**5 * horner(r, a3_norm)).upper()))
        return worst

    def matrix(self, lift, V0, nv):
        """The Schur complement of all products of stiff coordinates: a 57 x 57 matrix polynomial in y."""
        e, gamma = self.e, self.gamma
        det = -Q_SHARE * L_SHARE - A('2.25')
        I = eye(p)
        H = V0 + vcat(hcat(I * (L_SHARE / det), I * (-A('1.5') / det), Mat(p, n)),
                      hcat(I * (-A('1.5') / det), I * (-Q_SHARE / det), Mat(p, n)), hcat(Mat(n, 2 * p), e.Kr.inv() * 4)) * gamma
        P, B, N = rowblock(cols(H, p, nv), p, nv), rowblock(cols(H, p, nv), 0, p), rowblock(cols(H, 0, p), 0, p)
        pd(P)
        pd(B * P.inv() * T(B) - N)  # exactly 210 negative eigenvalues
        with lzma.open(here / f'{self.name}_stiff.xz', 'rt') as f:
            D = Mat([[int(a) for a in line.split()] for line in f]) / 10**8
        assert D.nrows() == s * s and D.ncols() == s
        Cw = e.cubic(D.tolist())

        def cross(a):
            u = T(asmat(self.shift))
            return T(Mat([(u * Mat(s, s, row)).entries() for row in a.tolist()]))
        keys = [g for d in range(5) for g in inds(d)]
        assert list(self.shift) == keys[4:]
        F = vcat(Cw * T(lift), Mat(3 * s, nv), cross(lift) * gamma)
        D = vcat(Mat(s, nv), *[e.A3[g] / 2 for g in keys[1:]])
        T0 = F + D * V0
        J0 = ((T0 * H.inv()) * T(T0) - D * T(F) - T0 * T(D)) / gamma
        note('products of stiff coordinates eliminated')
        Q = {g: v for g, v in e.A2.items() if sum(g) <= 6}
        Q[0, 0, 0] = T(e.Z) * e.metric * e.Z - Cw * T(Cw) / gamma
        for g in inds(1):
            Q[plus(g, g)] += eye(s) * gamma
        C = cross(Cw).tolist()
        for i, g in enumerate(self.shift):
            Q[g] -= 2 * sym(Mat(C[i * s:(i + 1) * s]))
        for i, g in enumerate(keys):
            rows = [[J0[i * s + v, k] for k in range(len(keys) * s)] for v in range(s)]
            for j, h in enumerate(keys):
                a, block = plus(g, h), Mat([r[j * s:(j + 1) * s] for r in rows])
                Q[a] = Q[a] + block if a in Q else block
        assert len(Q) == 165
        return Q

    def grid(self, Q):
        """Q(y) is above gamma R^2 + alpha + reserve + loss for |y| <= R outside the known balls: positive definiteness at
        the nodes of a grid, and a bound for the second derivatives."""
        R, step = self.R, self.step
        bounds = [A(0)] * 7
        for ax in range(3):
            second = {}
            for g, v in Q.items():
                k = g[ax]
                if k >= 2:
                    e = list(g)
                    e[ax] -= 2
                    second[tuple(e)] = v * (k * (k - 1))
            assert set(map(sum, second)) == set(range(7))
            bounds = [max(a, norm_bound(polystack(second, d))) for d, a in enumerate(bounds)]
        size = R + A(3).sqrt() * step
        error = 3 * step**2 * sum(size**d * t for d, t in enumerate(bounds)) / 8
        need = self.gamma * R**2 + self.alpha + self.reserve + self.loss + error
        count = 1
        while not (count - 1) * step > R:
            count += 1
        N = range(-count, count + 1)
        nodes = [g for g in product(N, repeat=3) if not step**2 * sum(max(0, abs(j) - 1)**2 for j in g) > R**2
                 and not self.covered([(step * (k - 1)).union(step * (k + 1)) for k in g])]
        exponents = list(Q)
        coeff = Mat([[a for i, r in enumerate(Q[g].tolist()) for a in r[:i + 1]] for g in exponents])
        powers = {j: [(step * j)**d for d in range(9)] for j in N}
        note(len(nodes), 'nodes, needed eigenvalue', need.str(5, radius=False))
        for i in range(0, len(nodes), 128):
            values = Mat([[powers[a][u] * powers[b][v] * powers[c][w] for u, v, w in exponents] for a, b, c in nodes[i:i + 128]]) * coeff
            for row in values.tolist():
                B = Mat(s, s)
                for k in range(s):
                    for l in range(k + 1):
                        B[k, l] = row[k * (k + 1) // 2 + l]
                    B[k, k] -= need
                pd(B)

    def prove(self):
        self.shift_norm = [norm_bound(normmat({i: v for i, v in self.shift.items() if sum(i) == d}, d)) for d in range(2, 5)]
        if self.name == 'Z':
            self.near_z()
        self.base()
        self.stiff()
        print(f'PASS {self.name}: E > U or in a known ball for aligned distance {self.data["R"]} - .00001 '
              f'or product distance {self.data["products"]}', flush=True)


if __name__ == '__main__':
    name, option = sys.argv[1], sys.argv[2:]
    assert name in CENTERS and option in ([], ['--base'], ['--write'])
    ball = Ball(name)
    ball.prove() if not option else ball.base(write=option == ['--write'])
