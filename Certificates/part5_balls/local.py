"""Step 5.1, the local theorem. P is the table ../minimizer/reference.txt with normalized rows.

    python3 local.py        about one minute

1. The tangential gradient of the energy at P is below 1e-105.
2. Let x be any configuration with aligned distance at most .17399 from P, or with products within .4595 of those
   of P in the Euclidean norm of R^210. Then for every table X within 1e-43 of P with gradient zero
       E(x) - E(X) >= .0001 min(d(x, X)^2, d(TAU x, X)^2).
The proof is in AnalyticArguments/part5_balls.md, Sections 1 to 3. No optimizer and no eigenvalue program is used."""
import lzma
from math import comb

from expansion import (TAU, A, Expansion, Mat, T, add, cap, cols, ctx, diag, eye, frommat, hcat, here, inds, n,
                       normmat, p, pd, plus, polystack, prodpol, rowblock, rowmax, s, sc, scale, small, sym, table,
                       vcat)

R, DIST, GRAM = map(A, ('.174', '.17399', '.4595'))      # radius of the comparison, the two thresholds
GAMMA, COST, ALPHA = map(A, ('11', '.342', '.125'))      # shares of the stiff curvature
MU, BETA = map(A, ('.0001', '.0002'))                    # growth of the energy, and of the soft polynomial
SHIFT = A('1.38')                                        # norm of the quadratic correction
T1, T2, X1, Q1, X2, G1, G2 = map(A, ('.70', '.76', '1.74', '2.34', '1.75', '2.44', '3.85'))
A2_LIMITS = ['4', '6.3', '1', '1']                       # degrees 3 to 6
A3_LIMITS = ['13.6', '11', '10']                         # degrees 2 to 4


def soft_surface(e):
    """The quadratic correction in the stiff directions and the multipliers, such that the gradient vanishes to
    second order."""
    Y, Z, lam, b = e.Y, e.Z, e.lam, e.b
    dy, qy = e.products(Y, Y)
    dz, qz = e.products(Y, Z)
    du, qu = e.products(Y, T(e.U))
    x = e.l * Y
    xx = Mat([[u * v for u in row for v in row] for row in x.tolist()])
    ay = scale(qy, e.b2) + xx * A('1.5')

    def deriv(N, d1, q1):
        w = N.ncols()
        r = T(e.Bf * N) * dy + T(e.l * N) * scale(ay + xx, [3 * f for f in b])
        for H, C, k in ((e.Bf * Y, d1, 2), (x, scale(q1, [6 * f**3 for f in b]), 1)):
            rows = (T(H) * C).tolist()
            r += Mat([[row[a * w + j] for row in rows for a in range(3)] for j in range(w)]) * k
        return Mat([[(v[i * 3 + j] + v[j * 3 + i]) / 2 for i in range(3) for j in range(3)] for v in r.tolist()])

    radial = deriv(T(e.U), du, qu) - dy * e.k
    stiff = -(deriv(Z, dz, qz) - T(e.U * Z) * radial) / 2
    keys = [plus(a, c) for a in inds(1) for c in inds(1)]
    e.base(add(frommat(inds(1), Y), frommat(keys, Z * stiff)), frommat(keys, radial), frommat(keys, ay))
    # Norms of the correction, by monomials in y.
    v = frommat(keys, diag([1 / w.sqrt() for w in lam]) * stiff)
    limit = {(4, 0, 0): '.84', (2, 2, 0): '.31', (2, 0, 2): '.46', (0, 4, 0): '.80', (0, 0, 4): '.80', (0, 2, 2): '5.91'}
    for g, c in prodpol(v, v, lambda a, c: T(a) * c).items():
        assert abs(c[0, 0]) < A(limit.get(g, '1e-10'))
    assert A('.8') + (A('5.91') - A('1.6')) / 4 + A('1e-8') < SHIFT**2
    return qz, Z * stiff


def other_copy(e, X):
    """TAU X, rotated to X, lies on the side y_0 < 0. So with the closer labelling of x one has y_0 > START."""
    normal = Mat([[2382255], [7882202], [5674130]])
    O = eye(3) - normal * T(normal) * 2 / (T(normal) * normal)[0, 0]
    F = Mat([X.tolist()[i] for i in TAU]) * O
    delta = Mat([(F - X).entries()])
    assert A('.01144') < (delta * T(delta))[0, 0] and (delta * T(delta))[0, 0] < A('.01146')
    S = T(X) * F
    pd(sym(S))
    small((S - T(S)) / 2, '1e-5')
    assert A('.01144') - 4 * A('1e-5') > A('.106')**2  # so d(X, TAU X) > .106, also after an optimal rotation
    assert (delta * e.Y)[0, 0] < A('-.1065')
    small(delta * cols(e.E, 1, 60), '.0102')
    start = A('-.072')
    assert A('.1065') * (-start) > A('.01146') / 2 + A('.0102') * R
    return start


def soft_polynomial(e, start):
    """P0(y) - |G(y)|^2/(4 ALPHA) >= BETA |y|^2 for |y| <= R and y_0 >= start."""
    J = add(e.P0, sc(-1 / (4 * ALPHA), prodpol(e.G, e.G, lambda v, w: T(v) * w)))
    assert min(map(sum, J)) >= 2 and max(map(sum, J)) <= 16
    tiny = sum(abs(v[0, 0]) * R**(sum(g) - 2) for g, v in J.items() if g[1] % 2 or g[2] % 2)
    assert tiny < A('1e-9')
    for g in [(2, 0, 0), (0, 2, 0), (0, 0, 2)]:
        J[g][0, 0] -= BETA + A('1e-9')
    # Bernstein coefficients in (y_1^2, y_2^2) on the triangle of size R^2 - y_0^2, on 1024 intervals of y_0.
    degree = 8
    mons = [(i, j) for i in range(degree + 1) for j in range(degree - i + 1)]
    B = Mat([[A(0) if i > a or j > c else A(comb(a, i) * comb(c, j)) / (comb(degree, i + j) * comb(i + j, i)) for i, j in mons]
             for a, c in mons])
    arrays = {(j, k): [J[i, 2 * j, 2 * k][0, 0] for i in range(16 - 2 * (j + k), (1 if j + k == 0 else -1), -1)] for j, k in mons}

    def horner(t, co):
        y = A(0)
        for v in co:
            y = y * t + v
        return y

    parts = 1024
    dx = (R - start) / parts
    rows = []
    for idx in range(parts):
        x = start + (idx + A('.5')) * dx + A(0, dx / 2)
        q = R * R - x * x
        f = horner(x, arrays[0, 0])
        assert f > 0
        rows.append([f * x * x] + [horner(x, arrays[j, k]) * q**(j + k) for j, k in mons[1:]])
    assert all(v > 0 for row in (Mat(rows) * T(B)).tolist() for v in row[1:])


def stiff_part(e):
    """The joint matrix inequality for the quadratic, cubic and quartic terms in the stiff directions."""
    with lzma.open(here / 'local.xz', 'rt') as f:
        proposal = Mat([[int(a) for a in line.split()] for line in f]) / 10**7
    assert proposal.nrows() == 60 * s and proposal.ncols() == s
    rows = proposal.tolist()
    blocks = []
    for j, g in enumerate(inds(1)):
        P = Mat(rows[j * s:(j + 1) * s])
        blocks.append(P - sym(P) + e.A2[g] / 2)
    Cy, Cw = T(vcat(*blocks)), e.cubic(rows[3 * s:])
    lift = vcat(e.lift(), Cw)
    gram = lift * T(lift)
    nv = 2 * p + n
    V0 = rowblock(cols(gram, 0, nv), 0, nv)
    for d, lim in enumerate(A3_LIMITS, 2):
        u = polystack(e.A3, d)
        if d == 2:
            pd(eye(u.nrows()) * (A(lim)**2) - (u * V0) * T(u))
        else:
            assert sum(a * c for a, c in zip(u.entries(), (u * V0).entries())) < A(lim)**2
    # B = GAMMA I + L^t diag(I, -I) L is eliminated with a system of size 420.
    I = eye(p)
    F = vcat(hcat(I * A('1.5'), I, Mat(p, n + s)), hcat(I * A('1.5'), Mat(p, p + n + s)))
    N = vcat(hcat(Mat(s, nv), eye(s)), hcat(polystack(e.A3, 1) / 2, Mat(3 * s, s)))
    H = F * gram * T(F)
    P0 = rowblock(cols(H, 0, p), 0, p) + I * GAMMA
    Q0 = rowblock(cols(H, 0, p), p, 2 * p)
    R0 = rowblock(cols(H, p, 2 * p), p, 2 * p) - I * GAMMA
    inverse = P0.inv()
    schur = R0 - Q0 * inverse * T(Q0)
    pd(-schur)
    cross = N * gram * T(F)
    K1 = cols(cross, 0, p)
    K2 = cols(cross, p, 2 * p) - K1 * inverse * T(Q0)
    adjustment = (N * gram * T(N) - K1 * inverse * T(K1) - K2 * schur.inv() * T(K2)) / GAMMA
    yy = vcat(*[hcat(*[e.A2[plus(i, j)] / (1 if i == j else 2) for j in inds(1)]) for i in inds(1)])
    pd(vcat(hcat(eye(s) * COST, Cy), hcat(T(Cy), yy + eye(3 * s) * GAMMA)) - adjustment)


def main():
    ctx.prec = 420
    P = table('../minimizer/reference.txt')
    small(Expansion(P).force, '1e-105')
    ctx.prec = 180
    X = Mat(n, 3, [x + A(0, '1e-43') for x in P.entries()])
    e = Expansion(X)
    pd(T(X) * X - eye(3) * A('6.99'))
    pd(eye(3) * A('7.01') - T(X) * X)
    pd(eye(n) * A('5.501') - e.Kr)
    e.split([[int(w) for w in row.split()] for row in (here / 'local_basis.txt').read_text().splitlines()], 15, '.3025')
    qz, correction = soft_surface(e)
    assert max(map(sum, e.P0)) == 10 and set(map(sum, e.G)) == set(range(1, 9)) and max(map(sum, e.t)) == 2
    # Norms of the maps at the pairs.
    rowmax(normmat(e.t, 1), T1)
    rowmax(normmat(e.t, 2), T2)
    rowmax(e.l * e.M, X1)
    twice = [2 * w.sqrt() * w * w for w in e.b]
    for q, lim in ((qz, G1), (e.products(correction, e.Z)[1], G2)):
        a = scale(q, twice)
        cap(Mat(a.nrows() * a.ncols() // s, s, a.entries()), lim)
    e.transverse()
    lift = e.lift()
    cap(rowblock(lift, 0, p), Q1)
    cap(rowblock(lift, p, 2 * p), X2)
    assert T1 * R + T2 * R * R + X1 * (R + SHIFT * R * R) < 1
    soft_polynomial(e, other_copy(e, X))
    assert set(map(sum, e.A2)) == set(range(1, 7)) and set(map(sum, e.A3)) == set(range(1, 5))
    for d, lim in enumerate(A2_LIMITS, 3):
        cap(polystack(e.A2, d), lim)
    stiff_part(e)
    # What is left of the stiff curvature, for all |y| <= r and stiff coordinates of norm at most c.
    assert A('1.000001') * (1 + 2 * SHIFT**2 * R**2) < A('1.15') and A('1.000001') * 2 / A('.55')**2 < 7 and BETA > A('1.15') * MU
    for idx in range(5000):
        lo, r = idx * R / 5000, (idx + 1) * R / 5000
        c = (R**2 - lo**2).sqrt() + SHIFT * r * r
        mt, mx, g = T1 * r + T2 * r * r, X1 * c, G1 * r + G2 * r * r
        loss = (sum(A(v) * r**d for d, v in enumerate(A2_LIMITS, 3)) + sum(A(v) * r**d * c for d, v in enumerate(A3_LIMITS, 2))
                + (3 * mt + mx) * Q1 * X2 * c * c + g * mx * X2 * c)
        assert A('.9999999') - COST - GAMMA * (r * r + c * c) - loss > ALPHA + 7 * MU
    # From the distance of the products to the aligned distance, with room for a change of the center by 1e-40.
    square = A('.9999999') * R * R
    assert (DIST + A('1e-40'))**2 < square and 3 * (GRAM + A('1e-40'))**2 < A('6.99')**2
    assert (GRAM + A('1e-40'))**2 < square * (A('6.99') - square / 2)
    print('PASS local theorem: gradient at P below 1e-105, growth .0001 for aligned distance', DIST.str(5, radius=False),
          'or product distance', GRAM.str(5, radius=False))


if __name__ == '__main__':
    main()
