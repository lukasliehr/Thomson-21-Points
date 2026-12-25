"""Step 6.1. The number B of a certificate, with rational numbers.

Statement (AnalyticArguments/part6_cells.md, Section 1): for all unit vectors y_0, ..., y_20 whose products t_ij lie in the
intervals [lo, hi] of the certificate
    sum over i < j of (f(t_ij) + e_ij(t_ij)) >= B,        f(t) = (2 - 2t)^(-1/2).
This is true for any numbers in the files. The program computes B and checks only what the proof of the statement needs.

certificates/NAME.xz contains one representative for each orbit of pairs, points and triples under the relabellings perms.
expand writes out all of them, and no symmetry is used after this step.
    pairs     a, b, lo, hi    the pair a < b and its interval, x = 2 (t - lo)/(hi - lo) - 1 is the box coordinate
              extra           coefficients of e_ab in powers of t
              s0, s1          bounds for sqrt(2 - 2t) on the interval
              shares[h]       Chebyshev coefficients of the polynomial p_ab^h in x, for a third label h
              minor           the matrices V_+ (lo) and V_- (hi), rows by Chebyshev degree
    roots     a, k            point and order
              feats           [j, d] is the function T_d(x_aj) of the label j, ["g"] the constant 1 for all labels
              Y               F_ak = Y Y^T
    zonal     n, V            degree and matrix with 21 rows, C^(n) = V V^T
    triples   t, blocks       weighted squares {w, deg, U}: |U^T b|^2 for the basis b of basis(3, deg). The weights are
                              one = 1, bpk = 1 - x_k^2, det = Gram determinant, with x = (x_ab, x_ac, x_bc)
certificates/NAME.clusters.xz contains relabellings that preserve all intervals, and clusters of four points v:
    blocks    {w, deg, F}     |F b|^2 for the basis b of basis(6, deg), with the weights one, [box, k] = 1 - x_k^2, and
                              [minor, points] = Gram determinant of three of the four points
    q         {deg, e, m}     a polynomial multiplier of the 4 x 4 Gram determinant, which is 0
A matrix {"e": E, "m": rows} stands for rows / 2^E."""
import json
import lzma
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from operator import add, mul
from pathlib import Path

try:
    from gmpy2 import mpq as Q  # the same numbers as Fraction, but faster
except ImportError:
    Q = Fraction

if not __debug__:
    raise RuntimeError('Assertions required')
here = Path(__file__).resolve().parent
N = 21
pairs, triples = list(combinations(range(N), 2)), list(combinations(range(N), 3))
SIDES, FACES = list(combinations(range(4), 2)), list(combinations(range(4), 3))


# ---- polynomials: dictionaries {exponents: coefficient}, in powers or in products of Chebyshev polynomials ----------
def plus(p, q, s=1):
    """p + s q. Changes p."""
    for e, c in q.items():
        p[e] = p.get(e, 0) + s * c
    return p


def times(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            e = tuple(map(add, a, b))
            out[e] = out.get(e, 0) + x * y
    return out


def number(c, v):
    return {(0,) * v: Q(c)}


def variable(k, v):
    return {tuple(int(i == k) for i in range(v)): Q(1)}


@lru_cache(None)
def T(n):
    """The coefficients of the Chebyshev polynomial T_n."""
    if n < 2:
        return [1] if n == 0 else [0, 1]
    return [x - y for x, y in zip([0] + [2 * c for c in T(n - 1)], T(n - 2) + [0, 0])]


@lru_cache(None)
def power(n):
    """x^n as a sum of c T_m: the pairs (m, c). Uses x T_m = (T_{m+1} + T_{|m-1|})/2."""
    if n == 0:
        return [(0, Q(1))]
    out = {}
    for m, c in power(n - 1):
        for k in (m + 1, abs(m - 1)):
            out[k] = out.get(k, 0) + c / 2
    return list(out.items())


def chebyshev(p):
    """From powers to products of Chebyshev polynomials."""
    for axis in range(len(next(iter(p)))):
        out = {}
        for e, c in p.items():
            for m, w in power(e[axis]):
                k = e[:axis] + (m,) + e[axis + 1:]
                out[k] = out.get(k, 0) + c * w
        p = out
    return p


def least(p):
    """A lower bound on [-1, 1]^v for p in products of Chebyshev polynomials: |T_n| <= 1."""
    zero = (0,) * len(next(iter(p)))
    return p.get(zero, 0) - sum(abs(c) for e, c in p.items() if e != zero)


@lru_cache(None)
def basis(v, degree):
    """The products of v Chebyshev polynomials of total degree <= degree, ordered by degree and then lexicographically:
    their exponents, and their coefficients in powers as pairs (position in the same list, integer)."""
    E = sorted((e for e in product(range(degree + 1), repeat=v) if sum(e) <= degree), key=lambda e: (sum(e), e))
    position, rows = {e: i for i, e in enumerate(E)}, []
    for e in E:
        terms = {(): 1}
        for n in e:
            terms = {t + (j,): c * w for t, c in terms.items() for j, w in enumerate(T(n)) if w}
        rows.append([(position[t], c) for t, c in terms.items()])
    return E, rows


def matrix(a):
    """The integer rows and the exponent."""
    assert set(a) == {'e', 'm'} and type(a['e']) is int and a['e'] >= 0
    assert all(type(x) is int for r in a['m'] for x in r) and len({len(r) for r in a['m']}) == 1
    return a['m'], a['e']


def squares(v, degree, rows, e):
    """The sum of (r . b)^2 / 4^e over the rows r, in powers, for the basis b of basis(v, degree)."""
    E, change = basis(v, degree)
    assert all(len(r) == len(E) for r in rows)
    column = [[0] * len(rows) for _ in E]  # the coefficients of a power in all r . b
    for i, terms in enumerate(change):
        for j, c in terms:
            column[j] = [x + c * r[i] for x, r in zip(column[j], rows)]
    out = {}
    for i, x in enumerate(column):
        for j in range(i + 1):
            s = sum(map(mul, x, column[j]))
            if s:
                k = tuple(map(add, E[i], E[j]))
                out[k] = out.get(k, 0) + (s if i == j else 2 * s)
    return {k: Q(c, 4**e) for k, c in out.items()}


def transposed(rows):
    return [list(c) for c in zip(*rows)]


def determinant(M):
    if len(M) == 1:
        return M[0][0]
    out = {}
    for c, x in enumerate(M[0]):
        plus(out, times(x, determinant([r[:c] + r[c + 1:] for r in M[1:]])), (-1)**c)
    return out


# ---- the files --------------------------------------------------------------------------------------------------------
def load(path):
    with lzma.open(here / 'certificates' / path) as f:
        return json.load(f)


def expand(data):
    """All pairs, points and triples of a certificate."""
    def image(labels, p):
        return tuple(sorted(p[i] for i in labels))
    pair, root, triple = {}, {}, {}
    for p in data['perms']:
        for x in data['pairs']:
            i, j = image((x['a'], x['b']), p)
            pair.setdefault((i, j), dict(x, a=i, b=j, shares={str(p[int(h)]): s for h, s in x['shares'].items()}))
        for x in data['roots']:
            feats = [f if f == ['g'] else [p[f[0]], f[1]] for f in x['feats']]
            root.setdefault((p[x['a']], x['k']), dict(x, a=p[x['a']], feats=feats))
        for x in data['triples']:
            t = image(x['t'], p)
            if t not in triple:
                # The old coordinate k becomes the coordinate r[k].
                r = [list(combinations(t, 2)).index(image(e, p)) for e in combinations(x['t'], 2)]
                blocks = []
                for b in x['blocks']:
                    E = basis(3, b['deg'])[0]
                    rows = [b['U']['m'][E.index(tuple(e[k] for k in r))] for e in E]
                    blocks.append(dict(b, w=f'bp{r[int(b["w"][2])]}' if b['w'][:2] == 'bp' else b['w'], U=dict(b['U'], m=rows)))
                triple[t] = dict(t=list(t), blocks=blocks)
    return {k: v for k, v in data.items() if k != 'perms'} | dict(pairs=list(pair.values()), roots=list(root.values()), triples=list(triple.values()))


class Certificate:
    def __init__(self, data):
        def key(records, name, all_keys):
            out = {name(r): r for r in records}
            assert len(out) == len(records) and set(out) == set(all_keys)
            return out
        assert data['class_sizes'] == [1] * N
        self.pair = {}
        for e, r in key(data['pairs'], lambda r: (r['a'], r['b']), pairs).items():
            lo, hi, s0, s1 = (Q(r[k]) for k in ('lo', 'hi', 's0', 's1'))
            assert lo < hi < 1 and 0 < s0 < s1 and s0**2 <= 2 - 2 * hi and s1**2 >= 2 - 2 * lo
            shares = {int(h): [Q(c, 2**s['e']) for c in s['c']] for h, s in r['shares'].items()}
            assert set(shares) <= set(range(N)) - set(e)
            self.pair[e] = dict(lo=lo, hi=hi, mid=(lo + hi) / 2, rad=(hi - lo) / 2, s0=s0, s1=s1, shares=shares,
                                extra=[Q(c) for c in r['extra']], minor=[matrix(r['minor'][k]) for k in ('lo', 'hi')])
        # For every point and order: F, its denominator, the constant features, and the features of every label.
        self.orders, self.root = 1 + max(r['k'] for r in data['roots']), {}
        for (a, k), r in key(data['roots'], lambda r: (r['a'], r['k']), product(range(N), range(self.orders))).items():
            Y, e = matrix(r['Y'])
            assert len(Y) == len(r['feats'])
            constant = [i for i, f in enumerate(r['feats']) if f == ['g']]
            assert k == 0 or not constant
            at = {j: [(i, 0) for i in constant] for j in range(N) if j != a}
            for i, f in enumerate(r['feats']):
                if i not in constant:
                    at[f[0]].append((i, f[1]))
            self.root[a, k] = [[sum(map(mul, x, y)) for y in Y] for x in Y], 4**e, constant, at
        self.zonal = {}
        for n, r in key(data['zonal'], lambda r: r['n'], range(1, 1 + len(data['zonal']))).items():
            V, e = matrix(r['V'])
            assert len(V) == N
            self.zonal[n] = [[Q(sum(map(mul, x, y)), 4**e) for y in V] for x in V]
        self.triple = {t: r['blocks'] for t, r in key(data['triples'], lambda r: tuple(r['t']), triples).items()}

    def product(self, e, k, v):
        """The product t_e in terms of its box coordinate, the variable k of v."""
        r = self.pair[e]
        return plus(number(r['mid'], v), variable(k, v), r['rad'])

    def rooted(self, a, k, j, h):
        """phi_ak(j)^T F_ak phi_ak(h) in powers of x_aj and x_ah."""
        F, den, _, at = self.root[a, k]
        out = {}
        for i, d in at[j]:
            for l, m in at[h]:
                for p, c in enumerate(T(d)):
                    for q, w in enumerate(T(m)):
                        out[p, q] = out.get((p, q), 0) + F[i][l] * c * w
        return {e: Q(c, den) for e, c in out.items() if c}


# ---- the four parts of the proof -------------------------------------------------------------------------------------
def triple_polynomial(ct, t):
    """The shares of the three pairs, minus twice the three rooted forms, minus the weighted squares, in powers."""
    a, b, c = t
    x = [ct.product(e, k, 3) for k, e in enumerate(combinations(t, 2))]
    one, out = number(1, 3), {}
    for k, (e, h) in enumerate(zip(combinations(t, 2), (c, b, a))):
        for d, s in enumerate(ct.pair[e]['shares'].get(h, [])):
            for p, w in enumerate(T(d)):
                plus(out, {tuple(p if i == k else 0 for i in range(3)): s * w})
    for r, j, h, u, v, w in ((a, b, c, 0, 1, 2), (b, a, c, 0, 2, 1), (c, a, b, 1, 2, 0)):
        # Q_0 = 1, Q_1 = w - uv, Q_{k+1} = 2 (w - uv) Q_k - (1 - u^2)(1 - v^2) Q_{k-1}
        first = plus(dict(x[w]), times(x[u], x[v]), -1)
        rho = times(plus(dict(one), times(x[u], x[u]), -1), plus(dict(one), times(x[v], x[v]), -1))
        q, last = one, {}
        for k in range(ct.orders):
            form = {tuple(p if i == u else m if i == v else 0 for i in range(3)): c for (p, m), c in ct.rooted(r, k, j, h).items()}
            plus(out, times(q, form), -2)
            q, last = plus(times(q, first if k == 0 else plus({}, first, 2)), times(rho, last), -1), q
    for block in ct.triple[t]:
        rows, e = matrix(block['U'])
        S, w = squares(3, block['deg'], transposed(rows), e), block['w']
        if w in ('bp0', 'bp1', 'bp2'):
            y = variable(int(w[2]), 3)
            S = times(S, plus(dict(one), times(y, y), -1))
        elif w == 'det':
            S = times(S, determinant([[one, x[0], x[1]], [x[0], one, x[2]], [x[1], x[2], one]]))
        else:
            assert w == 'one'
        plus(out, S, -1)
    return out


def pair_polynomial(ct, e):
    """K_ij in powers of the box coordinate: shares, rooted forms, minus e_ij, plus 2 sum C^(n)_ij P_n."""
    r, one, t = ct.pair[e], number(1, 1), ct.product(e, 0, 1)
    out = {}
    for s in r['shares'].values():
        for d, c in enumerate(s):
            plus(out, {(p,): c * w for p, w in enumerate(T(d))})
    rho = plus(dict(one), times(t, t), -1)
    for a, j in (e, e[::-1]):
        factor = one
        for k in range(ct.orders):
            for (p, q), c in ct.rooted(a, k, j, j).items():
                plus(out, times(factor, {(p + q,): c}))
            factor = times(factor, rho)
        F, den, constant, at = ct.root[a, 0]
        for i, d in at[j]:
            plus(out, {(p,): Q(2 * sum(F[g][i] for g in constant) * w, den) for p, w in enumerate(T(d))})
    factor = one
    for c in r['extra']:
        plus(out, factor, -c)
        factor = times(factor, t)
    P, last = one, {}
    for n in range(1, 1 + len(ct.zonal)):  # n P_n = (2n-1) t P_{n-1} - (n-1) P_{n-2}
        P, last = {k: c / n for k, c in plus(times({k: c * (2 * n - 1) for k, c in t.items()}, P), last, 1 - n).items()}, P
        plus(out, P, 2 * ct.zonal[n][e[0]][e[1]])
    return out


def pair_loss(ct, e):
    """A number l >= 0 with f(t) >= K(t) - l on the interval of the pair. With s = sqrt(2 - 2t) as an affine function of
    xi in [-1, 1] the program bounds 1 - s K - (1 + xi) |V_+^T T(xi)|^2 - (1 - xi) |V_-^T T(xi)|^2 from below."""
    r, one = ct.pair[e], number(1, 1)
    s = plus(number((r['s0'] + r['s1']) / 2, 1), variable(0, 1), (r['s1'] - r['s0']) / 2)
    x = plus(number((1 - r['mid']) / r['rad'], 1), times(s, s), -1 / (2 * r['rad']))  # t = 1 - s^2/2
    K, composed = pair_polynomial(ct, e), {}
    for k in range(max(K)[0], -1, -1):
        composed = plus(times(composed, x), number(K.get((k,), 0), 1))
    out = plus(dict(one), times(s, composed), -1)
    for (V, scale), sign in zip(r['minor'], (1, -1)):
        S = squares(1, len(V) - 1, transposed(V), scale)
        plus(out, times(S, plus(dict(one), variable(0, 1), sign)), -1)
    d = least(chebyshev(out))
    return -d / r['s0'] if d < 0 else Q(0)


def cluster_parts(ct, c):
    """The polynomial of a cluster, which is >= 0, is a sum of polynomials for the four triples and a rest. Returns the
    four polynomials in Chebyshev products and the sum of the absolute values of the coefficients of the rest."""
    v = c['v']
    assert v == sorted(set(v)) and len(v) == 4 and set(v) <= set(range(N))
    one, out = number(1, 6), {}
    t = {side: ct.product((v[side[0]], v[side[1]]), k, 6) for k, side in enumerate(SIDES)}

    def gram(points):
        return determinant([[one if i == j else t[min(i, j), max(i, j)] for j in points] for i in points])
    for block in c['blocks']:
        S, w = squares(6, block['deg'], *matrix(block['F'])), block['w']
        if w != 'one':
            kind, value = w
            if kind == 'box':
                x = variable(value, 6)
                S = times(S, plus(dict(one), times(x, x), -1))
            else:
                assert kind == 'minor' and tuple(value) in FACES
                S = times(S, gram(value))
        plus(out, S)
    q, terms = c['q'], {}
    E, change = basis(6, q['deg'])
    for x, row in zip(q['m'], change, strict=True):
        plus(terms, {E[j]: Q(x * w, 2**q['e']) for j, w in row})
    plus(out, times(terms, gram(range(4))))
    parts, rest = {f: {} for f in FACES}, Q(0)
    for e, x in chebyshev(out).items():
        for f in FACES:
            if all(set(side) <= set(f) for side, n in zip(SIDES, e) if n):
                parts[f][tuple(n for side, n in zip(SIDES, e) if set(side) <= set(f))] = x
                break
        else:
            rest += abs(x)
    return {tuple(v[i] for i in f): h for f, h in parts.items()}, rest


def cluster_sums(ct, clusters):
    """The means over all relabellings of the images of the cluster polynomials, for every triple in Chebyshev products, and
    the sum of all rests."""
    G = clusters['permutations']
    assert all(sorted(p) == list(range(N)) for p in G) and not clusters.get('hypotheses')
    for p in G:
        for i, j in pairs:
            r, s = ct.pair[i, j], ct.pair[min(p[i], p[j]), max(p[i], p[j])]
            assert r['lo'] == s['lo'] and r['hi'] == s['hi']
    moved, rest = {t: {} for t in triples}, Q(0)
    for c in clusters['clusters']:
        parts, loss = cluster_parts(ct, c)
        rest += loss
        for t, h in parts.items():
            for p in G:
                new = tuple(sorted(p[i] for i in t))
                r = [list(combinations(new, 2)).index(tuple(sorted((p[i], p[j])))) for i, j in combinations(t, 2)]
                back = [r.index(k) for k in range(3)]
                plus(moved[new], {tuple(e[k] for k in back): x for e, x in h.items()}, Q(1, len(G)))
    return moved, rest


def bound(ct, clusters):
    """B and its parts."""
    moved, rest = cluster_sums(ct, clusters)
    triple = sum(least(plus(chebyshev(triple_polynomial(ct, t)), moved[t], -1)) for t in triples)
    root = sum(Q(sum(F[i][j] for i in constant for j in constant), den) for F, den, constant, _ in ct.root.values())
    zonal = sum(C[i][i] for C in ct.zonal.values() for i in range(N))
    pair = sum(pair_loss(ct, e) for e in pairs)
    return dict(bound=triple - root - zonal - pair - rest, triples=triple, roots=root, zonal=zonal, pairs=pair, clusters=rest)
