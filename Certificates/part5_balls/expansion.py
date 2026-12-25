"""The energy near a table X of 21 unit vectors, in ball arithmetic (python-flint).

Notation of AnalyticArguments/part5_balls.md. A configuration near X is X + d, with d in R^63 written as 21 rows.
For a pair p = ij let a = x_i.x_j, b = (2-2a)^(-1/2), and
    U d = (x_i.d_i)_i,   W d = sum x_i x d_i,   J = I - U^t U,   D(d) = (|d_i|^2)_i,
    l(d)_p = b^2 (L J d)_p,  L d = x_i.d_j + x_j.d_i,    q(d)_p = b^2 (d_i.d_j - a (D_i + D_j)/2),
    d^t S d = sum_p b^3 (d_i.d_j - a (D_i + D_j)/2),   k = 5.5,
    A_f = J S J + k U^t U,   B_f = k U - U S J,   K_r = U S U^t + k I.
A polynomial in y = (y_0, y_1, y_2) is a dictionary {exponents: column of coefficients}."""
from itertools import combinations
from math import factorial
from pathlib import Path

from flint import arb as A
from flint import arb_mat as Mat
from flint import ctx

if not __debug__:
    raise RuntimeError('Assertions required')
n, m, p, s = 21, 63, 210, 57          # points, coordinates, pairs, stiff directions
pairs = list(combinations(range(n), 2))
here = Path(__file__).resolve().parent
ctx.prec = 120
U0 = A('167.6416224')
# The labelling TAU of the minimizer lies near the table P and near the saddle point Z as well.
TAU = [1, 0, 5, 3, 9, 2, 20, 16, 8, 4, 19, 11, 13, 12, 15, 14, 7, 17, 18, 10, 6]
assert all(TAU[TAU[i]] == i for i in range(n))


# ---- matrices ----------------------------------------------------------------------------------
def T(a):
    return a.transpose()


def eye(k):
    z = Mat(k, k)
    for i in range(k):
        z[i, i] = 1
    return z


def diag(d):
    z = Mat(len(d), len(d))
    for i, x in enumerate(d):
        z[i, i] = x
    return z


def scale(a, v):
    """The rows of a, multiplied by the numbers v."""
    assert a.nrows() == len(v)
    return Mat([[w * x for x in row] for row, w in zip(a.tolist(), v)])


def hcat(*args):
    return Mat([sum(row, []) for row in zip(*(a.tolist() for a in args))])


def vcat(*args):
    return Mat([row for a in args for row in a.tolist()])


def cols(a, start, end):
    return Mat([row[start:end] for row in a.tolist()])


def rowblock(a, start, end):
    return Mat(a.tolist()[start:end])


def sym(a):
    return (a + T(a)) / 2


def repeated(v, w):
    """Row by row the products of an entry of v and an entry of w."""
    return Mat([[a * b for a in vr for b in wr] for vr, wr in zip(v.tolist(), w.tolist(), strict=True)])


def pd(B):
    """Asserts that the symmetric matrix in the enclosure B is positive definite. Uses the lower triangle."""
    k = B.nrows()
    assert k == B.ncols()
    if k > 64:
        h = k // 2
        a = B.tolist()
        P, V = Mat([r[:h] for r in a[:h]]), Mat([r[:h] for r in a[h:]])
        pd(P)
        pd(Mat([r[h:] for r in a[h:]]) - V * P.inv() * T(V))
        return
    v = B.tolist()
    for i in range(k):
        pivot = v[i][i]
        assert pivot > 0, ('not positive definite', k, i, pivot)
        for j in range(i + 1, k):
            c = v[j][i] / pivot
            for l in range(i + 1, j + 1):
                v[j][l] -= c * v[l][i]


def cap(a, t):
    """Asserts that the operator norm of a is below t."""
    if a.nrows() > a.ncols():
        a = T(a)
    pd(eye(a.nrows()) * (A(t)**2) - a * T(a))


def small(a, t):
    assert sum(x * x for x in a.entries()) < A(t)**2


def rowmax(a, t):
    """Asserts that all rows of a have norm below t."""
    assert all(sum(x * x for x in row) < A(t)**2 for row in a.tolist())


def table(name):
    """The rows of an integer table, normalized."""
    rows = [[A(int(w)) for w in row.split()] for row in (here / name).read_text().splitlines()]
    assert len(rows) == n and all(len(r) == 3 for r in rows)
    return Mat([[a / sum(b * b for b in r).sqrt() for a in r] for r in rows])


# ---- polynomials in three variables --------------------------------------------------------------
def inds(d):
    return [(a, b, d - a - b) for a in range(d, -1, -1) for b in range(d - a, -1, -1)]


def weight(g):
    """The multinomial coefficient. With the coefficients divided by its square root, |sum c_g y^g| <= |c| |y|^d."""
    return A(factorial(sum(g))) / (factorial(g[0]) * factorial(g[1]) * factorial(g[2]))


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def frommat(keys, mat):
    out = {}
    for key, col in zip(keys, T(mat).tolist(), strict=True):
        c = Mat(len(col), 1, col)
        out[key] = out[key] + c if key in out else c
    return out


def asmat(poly):
    return T(Mat([c.entries() for c in poly.values()]))


def normmat(poly, d):
    return T(Mat([(poly[g] / weight(g).sqrt()).entries() for g in inds(d)]))


def add(*args):
    out = {}
    for P in args:
        for key, c in P.items():
            out[key] = out[key] + c if key in out else c
    return out


def sc(x, P):
    """x times P, for a number or a list of factors for the rows."""
    return frommat(P, scale(asmat(P), x)) if isinstance(x, list) else {i: c * x for i, c in P.items()}


def act(a, P):
    return frommat(P, a * asmat(P))


def linear(P, f):
    return {i: f(x) for i, x in P.items()}


def prodpol(P, Q, f):
    """The product of two polynomials, f multiplies the coefficients."""
    out = {}
    for i, x in P.items():
        for j, y in Q.items():
            k, z = plus(i, j), f(x, y)
            out[k] = out[k] + z if k in out else z
    return out


def mul(P, Q):
    return prodpol(P, Q, lambda v, w: Mat(v.nrows(), 1, [x * y for x, y in zip(v.entries(), w.entries())]))


def diagprod(P, Q):
    return prodpol(P, Q, lambda v, w: scale(w, v.entries()))


def square(P, a):
    """The columns of a belong to the pairs of monomials of P."""
    return frommat([plus(i, j) for i in P for j in P], a)


def grad(P, a, Q):
    """The columns of a belong to the pairs (monomial of P, stiff direction)."""
    prod = T(asmat(Q)) * a
    return frommat([plus(i, j) for j in Q for i in P], T(Mat(len(P) * len(Q), s, prod.entries())))


def contract(P, a):
    """The rows of a, cut into pieces for the monomials of P."""
    return {g: Mat(a.nrows(), s, [x for r in a.tolist() for x in r[i * s:(i + 1) * s]]) for i, g in enumerate(P)}


def polystack(P, d):
    return vcat(*[P[i] / weight(i).sqrt() for i in inds(d)])


def slices(P, coeff):
    return linear(act(T(coeff), P), lambda v: Mat(s, s, v.entries()))


# ---- the expansion ---------------------------------------------------------------------------------
class Expansion:
    def __init__(self, X, distinct='.56'):
        self.X = X
        U, W = Mat(n, m), Mat(3, m)
        for i, row in enumerate(X.tolist()):
            for j, w in enumerate(row):
                U[i, 3 * i + j] = w
                W[(j + 1) % 3, 3 * i + j] = row[(j + 2) % 3]
                W[(j + 2) % 3, 3 * i + j] = -row[(j + 1) % 3]
        gram = X * T(X)
        b, dots = [], []
        g, L, S = Mat(m, 1), Mat(p, m), Mat(m, m)
        for index, (i, j) in enumerate(pairs):
            t = gram[i, j]
            assert 2 - 2 * t > A(distinct)
            z = 1 / (2 - 2 * t).sqrt()
            dots.append(t)
            b.append(z)
            for col in range(3):
                for r, l in ((i, j), (j, i)):
                    f = 3 * r + col
                    g[f, 0] += z**3 * (X[l, col] - t * X[r, col])
                    L[index, f] = X[l, col]
                    S[f, f] -= z**3 * t / 2
                    S[f, 3 * l + col] += z**3 / 2
        self.U, self.W, self.b, self.dots, self.force = U, W, b, dots, g  # force: the tangential gradient of E
        self.energy = sum(b)
        pd(W * T(W))
        self.J = J = eye(m) - T(U) * U
        self.k = k = A('5.5')
        self.Af = J * S * J + T(U) * U * k
        self.Bf = U * k - U * S * J
        self.Kr = U * S * T(U) + eye(n) * k
        pd(self.Kr)
        self.b2, self.bb = [w**2 for w in b], [w.sqrt() for w in b]
        self.l = scale(L * J, self.b2)
        self.metric = self.Af + T(self.l) * scale(self.l, b) * A('1.5')

    def split(self, basis, digits, least):
        """Three soft directions Y and 57 stiff directions M, together a basis of the kernel of W up to a factor
        close to 1. Z = M Lambda^(-1/2) with weights lam above least."""
        U, W, J = self.U, self.W, self.J
        assert len(basis) == 64 and all(len(row) == 39 for row in basis)
        lam = [A(v) / 10**digits for v in basis[0]][3:] + [self.k] * n
        assert all(x > A(least) for x in lam)
        V = (J - T(W) * (W * T(W)).inv() * W) * Mat([[A(v) for v in row] for row in basis[1:]]) / 10**digits
        self.Y, self.M, self.lam, self.least = cols(V, 0, 3), hcat(cols(V, 3, 39), T(U)), lam, A(least)
        self.Z = self.M * diag([1 / w.sqrt() for w in lam])
        self.E = hcat(self.Y, self.M)
        pd(T(self.E) * self.E - eye(60) * A('.9999999'))
        pd(eye(60) * A('1.000001') - T(self.E) * self.E)
        pd(T(self.Z) * self.metric * self.Z - eye(s) * A('.9999999'))

    def products(self, a, b):
        """For columns u of a and v of b: D(u,v) = (u_i.v_i)_i and (u_i.v_j + u_j.v_i - t_ij (D_i + D_j))/2."""
        ax, bx = a.tolist(), b.tolist()
        left = [T(Mat(ax[3 * i:3 * i + 3])) for i in range(n)]
        right = [Mat(bx[3 * i:3 * i + 3]) for i in range(n)]
        on = [x * y for x, y in zip(left, right)]
        cross = [((left[i] * right[j] + left[j] * right[i] - (on[i] + on[j]) * v) / 2).entries()
                 for (i, j), v in zip(pairs, self.dots)]
        return Mat([x.entries() for x in on]), Mat(cross)

    def base(self, P, rho, alpha):
        """The energy bound on the soft surface y -> P(y) and its gradient in the stiff directions, for the row
        multipliers rho(y) and the choice t = l(P) + alpha of the expansion point at every pair."""
        b, Z = self.b, self.Z
        self.P, self.rho = P, rho
        self.dp, self.qp = self.products(asmat(P), asmat(P))
        self.dh, self.qh = self.products(asmat(P), Z)
        x = act(self.l, P)
        u = add(x, sc(self.b2, square(P, self.qp)))
        t = add(x, alpha)
        D = square(P, self.dp)
        t2 = mul(t, t)
        t3 = mul(t2, t)
        pu = add(sc(3, t), sc(3, t2), t3)
        pt = add(sc(-3, t), sc(A('-1.5'), t2), sc(3, u), sc(6, mul(u, t)), sc(3, mul(u, t2)))
        pair = add(mul(u, pu), sc(A('-1.5'), t2), sc(A('-.5'), t3))
        ones = lambda k: Mat([[1] * k])
        self.P0 = add(act(ones(m), mul(P, act(self.Af, P))),
                      act(ones(n), mul(D, add(act(self.Bf, P), sc(A('.25'), act(self.Kr, D))))),
                      act(-ones(n), mul(rho, add(act(self.U, P), sc(A('.5'), D)))), act(Mat([b]), pair))
        self.G = add(sc(2, act(T(Z) * self.Af, P)), act(T(self.Bf * Z), D),
                     sc(2, grad(P, self.dh, add(act(self.Bf, P), sc(A('.5'), act(self.Kr, D)), sc(A('-.5'), rho)))),
                     act(-T(self.U * Z), rho), act(T(self.l * Z), sc(b, add(pu, pt))),
                     grad(P, self.qh, sc([2 * z**3 for z in b], pu)))
        self.t, self.u, self.D = t, u, D

    def transverse(self):
        """Quadratic part A2(y) of the bound in the stiff coordinates without its constant term, and the
        coefficients A3(y) of the part of degree three with a positive degree in y."""
        b, Z, t, u = self.b, self.Z, self.t, self.u
        self.lz = lz = self.l * Z
        self.dzz, self.qzz = dzz, qzz = self.products(Z, Z)
        lsq = repeated(lz, lz)
        self.core = T(self.Bf * Z) * dzz + T(lz) * (scale(qzz, [3 * w**3 for w in b]) + scale(lsq, [A('2.5') * w for w in b]))
        t2 = mul(t, t)
        pu = add(sc(3, t), sc(3, t2), mul(t2, t))
        Jp = contract(self.P, self.dh)
        self.Gv = Gv = linear(contract(self.P, self.qh), lambda D: scale(D, [2 * e for e in self.b2]))
        first = add(act(self.Bf, self.P), sc(A('.5'), act(self.Kr, self.D)), sc(A('-.5'), self.rho))
        second = add(sc(A('4.5'), t), sc(3, t2), sc(3, u), sc(3, mul(t, u)))
        mixed = add(sc(3, Gv), diagprod(add(sc(6, t), sc(3, t2)), Gv))
        self.A2 = add(linear(Jp, lambda J: sym(T(J) * self.Bf * Z) * 2), slices(first, dzz),
                      prodpol(Jp, Jp, lambda v, w: T(v) * self.Kr * w), slices(sc([x**3 for x in b], pu), qzz),
                      linear(mixed, lambda G: sym(T(G) * scale(lz, b))), slices(sc(b, second), lsq))
        one = {(0, 0, 0): lz}
        qc = diagprod(add(sc(6, t), sc(3, t2)), one)
        lc = add(diagprod(add(sc(3, t), u), one), sc(3, Gv), sc(3, diagprod(t, Gv)))
        parts = [linear(E, lambda X: T(scale(X, self.bb))) for E in (qc, lc)] + [linear(Jp, lambda J: T(J) * self.Kr)]
        zero = [Mat(s, p), Mat(s, p), Mat(s, n)]
        self.A3 = {g: hcat(*[part.get(g, z) for part, z in zip(parts, zero)]) for g in set().union(*parts)}

    def lift(self):
        """The maps v (x) w -> (sqrt(b) q, sqrt(b) l^2, D) for h = Z w = M v, stacked."""
        dM, qM = self.products(self.M, self.Z)
        return vcat(scale(qM, [w**2 * w.sqrt() for w in self.b]), scale(repeated(self.l * self.M, self.lz), self.bb), dM)

    def cubic(self, rows):
        """The pure cubic part as 2 w^t C (v (x) w), for proposed coefficients. The proposal is repaired: the
        symmetrized difference to the exact cubic form is added."""
        L = [v.sqrt() for v in self.lam]
        raw = self.core.tolist()
        res = [[[raw[i][j * s + k] - 2 * rows[i * s + j][k] / L[i] for k in range(s)] for j in range(s)] for i in range(s)]
        return T(Mat([[rows[i * s + j][k] + L[i] * (res[i][j][k] + res[j][k][i] + res[k][i][j] + res[i][k][j] + res[k][j][i] + res[j][i][k]) / 12
                       for k in range(s)] for i in range(s) for j in range(s)]))
