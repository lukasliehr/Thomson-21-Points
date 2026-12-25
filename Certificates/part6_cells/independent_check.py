"""A second program for the number B of step 6.1. It was written independently of certificate.py and shares only the
functions load and expand with it.

    python3 independent_check.py [NAME ...]

It uses the polynomials of python-flint, expands every rooted form as a sum of squares over the columns of Y, and computes the
pair polynomials directly in the variable xi. B and its five parts are rational numbers. The program requires that they are
identical to those of certificate.py."""
import json
import sys
import time
from fractions import Fraction
from functools import lru_cache
from itertools import chain, combinations

from flint import Ordering, fmpq, fmpq_mpoly_ctx, fmpq_poly, fmpz, fmpz_mat

import certificate
from certificate import expand, here, load

N = 21
C3, C6 = fmpq_mpoly_ctx.get(('x', 3), Ordering.lex), fmpq_mpoly_ctx.get(('y', 6), Ordering.lex)
SIDES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
XI = fmpq_poly([0, 1])


def rational(s):
    p, _, q = str(s).partition('/')
    return fmpq(int(p), int(q or 1))


def key(i, j):
    return (i, j) if i < j else (j, i)


@lru_cache(None)
def T(n):
    """The coefficients of the Chebyshev polynomial T_n."""
    return [1] if n == 0 else [0, 1] if n == 1 else [
        a - b for a, b in zip([0] + [2 * c for c in T(n - 1)], T(n - 2) + [0, 0])]


@lru_cache(None)
def power(p):
    """x^p = sum of c T_m, from x T_m = (T_{m+1} + T_{|m-1|})/2."""
    if p == 0:
        return {0: fmpq(1)}
    out = {}
    for m, c in power(p - 1).items():
        for k in (m + 1, abs(m - 1)):
            out[k] = out.get(k, fmpq(0)) + c / 2
    return out


def chebyshev(poly, v):
    d = {tuple(map(int, e)): c for e, c in poly.to_dict().items()}
    for axis in range(v):
        out = {}
        for e, c in d.items():
            for m, w in power(e[axis]).items():
                k = e[:axis] + (m,) + e[axis + 1:]
                out[k] = out.get(k, fmpq(0)) + c * w
        d = out
    return d


@lru_cache(None)
def products(v, degree):
    """The exponents of total degree <= degree, and the matrix from Chebyshev products to powers."""
    E = [()]
    for _ in range(v):
        E = [e + (k,) for e in E for k in range(degree - sum(e) + 1)]
    E.sort(key=lambda e: (sum(e), e))
    position, M = {e: i for i, e in enumerate(E)}, [[0] * len(E) for _ in E]
    for row, e in zip(M, E):
        terms = {(): 1}
        for k in e:
            terms = {t + (j,): c * w for t, c in terms.items() for j, w in enumerate(T(k)) if w}
        for t, c in terms.items():
            row[position[t]] += c
    return E, fmpz_mat(M)


def sum_of_squares(ctx, v, degree, rows, e):
    E, M = products(v, degree)
    A = fmpz_mat(rows) * M
    G, out = A.transpose() * A, {}
    for i, a in enumerate(E):
        for j in range(i, len(E)):
            g = int(G[i, j])
            if g:
                k = tuple(x + y for x, y in zip(a, E[j]))
                out[k] = out.get(k, 0) + (g if i == j else 2 * g)
    return ctx.from_dict({k: fmpq(c, 4**e) for k, c in out.items() if c})


def constant(ctx, v, c):
    return ctx.from_dict({(0,) * v: fmpq(c)}) if c else ctx.from_dict({})


def in_variable(coefficients, k):
    """The polynomial in the variable k of three with these Chebyshev coefficients."""
    out = {}
    for n, c in enumerate(coefficients):
        for i, w in enumerate(T(n)):
            if c and w:
                e = tuple(i if j == k else 0 for j in range(3))
                out[e] = out.get(e, fmpq(0)) + fmpq(c) * w
    return C3.from_dict({e: c for e, c in out.items() if c})


def read_pairs(cert):
    out = {}
    for r in cert['pairs']:
        lo, hi, s0, s1 = map(rational, (r['lo'], r['hi'], r['s0'], r['s1']))
        assert lo < hi and hi < 1 and 0 < s0 and s0 < s1 and s0 * s0 <= 2 - 2 * hi and s1 * s1 >= 2 - 2 * lo
        assert 0 <= r['a'] < r['b'] < N and (r['a'], r['b']) not in out and {str(r['a']), str(r['b'])}.isdisjoint(r['shares'])
        shares = {int(h): [fmpq(int(c), 2**s['e']) for c in s['c']] for h, s in r['shares'].items()}
        out[r['a'], r['b']] = dict(lo=lo, hi=hi, mid=(lo + hi) / 2, rad=(hi - lo) / 2, s0=s0, s1=s1, shares=shares,
                                   extra=[rational(c) for c in r['extra']], minor=r['minor'])
    assert len(out) == 210
    return out


def clusters_part(P, clusters):
    """The means of the images of all cluster polynomials on the triples, and the rest."""
    G, H, rest = clusters['permutations'], {}, fmpq(0)
    assert G and all(sorted(p) == list(range(N)) for p in G)
    for p in G:
        for (a, b), r in P.items():
            s = P[key(p[a], p[b])]
            assert s['lo'] == r['lo'] and s['hi'] == r['hi']
    one, y = constant(C6, 6, 1), C6.gens()
    for c in clusters['clusters']:
        v = c['v']
        assert len(v) == 4 and sorted(set(v)) == v
        t = [y[k] * P[v[a], v[b]]['rad'] + constant(C6, 6, P[v[a], v[b]]['mid']) for k, (a, b) in enumerate(SIDES)]
        a, b, c1, d, e, f = t
        gram = (one - sum(z**2 for z in t) + 2 * (a * b * d + a * c1 * e + b * c1 * f + d * e * f) + a**2 * f**2 + b**2 * e**2
                + c1**2 * d**2 - 2 * (a * c1 * d * f + a * b * e * f + b * c1 * d * e))
        poly = C6.from_dict({})
        for block in c['blocks']:
            w, S = block['w'], sum_of_squares(C6, 6, block['deg'], block['F']['m'], block['F']['e'])
            if w[0] == 'box':
                S *= one - y[w[1]]**2
            elif w[0] == 'minor':
                i, j, k = w[1]
                p, q, r = (t[SIDES.index(s)] for s in ((i, j), (i, k), (j, k)))
                S *= one + 2 * p * q * r - p**2 - q**2 - r**2
            else:
                assert w == 'one'
            poly += S
        E, M = products(6, c['q']['deg'])
        row = fmpz_mat([c['q']['m']]) * M
        poly += gram * C6.from_dict({e: fmpq(int(row[0, i]), 2**c['q']['e']) for i, e in enumerate(E) if int(row[0, i])})
        for e, x in chebyshev(poly, 6).items():
            points = set(chain(*(SIDES[k] for k in range(6) if e[k])))
            if len(points) > 3:
                rest += abs(x)
                continue
            face = next(f for f in combinations(range(4), 3) if points <= set(f))
            for p in G:
                new = tuple(sorted(p[v[i]] for i in face))
                position = {(new[0], new[1]): 0, (new[0], new[2]): 1, (new[1], new[2]): 2}
                k = [0, 0, 0]
                for n, (i, j) in zip(e, SIDES):
                    if n:
                        k[position[key(p[v[i]], p[v[j]])]] = n
                D = H.setdefault(new, {})
                D[tuple(k)] = D.get(tuple(k), fmpq(0)) + x / len(G)
    return H, rest


def triples_part(cert, P, R, orders, H):
    one, x, total = constant(C3, 3, 1), C3.gens(), fmpq(0)
    blocks = {tuple(r['t']): r['blocks'] for r in cert['triples']}
    assert len(blocks) == len(cert['triples'])
    for a, b, c in combinations(range(N), 3):
        sides = P[a, b], P[a, c], P[b, c]
        t = [x[k] * r['rad'] + constant(C3, 3, r['mid']) for k, r in enumerate(sides)]
        poly = C3.from_dict({})
        for k, h in enumerate((c, b, a)):
            poly += in_variable(sides[k]['shares'].get(h, []), k)
        for root, i, ki, j, kj, kij in ((a, b, 0, c, 1, 2), (b, a, 0, c, 2, 1), (c, a, 1, b, 2, 0)):
            u, v, w = t[ki], t[kj], t[kij]
            last, Q = C3.from_dict({}), one
            for k in range(orders):
                if k:
                    last, Q = Q, (w - u * v if k == 1 else 2 * (w - u * v) * Q - (one - u**2) * (one - v**2) * last)
                feats, Y, e = R[root, k]
                form = C3.from_dict({})
                at = [[(0 if f == ['g'] else f[1], y) for y, f in zip(Y, feats) if f == ['g'] or f[0] == h] for h in (i, j)]
                for column in range(len(Y[0])):  # one square for each column of Y
                    factors = [[sum(y[column] for d, y in part if d == n) for n in range(1 + max(d for d, _ in part))] for part in at]
                    form += in_variable(factors[0], ki) * in_variable(factors[1], kj)
                poly -= 2 * Q * form * fmpq(1, 4**e)
        for block in blocks.get((a, b, c), []):
            w, U = block['w'], block['U']
            S = sum_of_squares(C3, 3, block['deg'], [list(r) for r in zip(*U['m'])], U['e'])
            assert w in ('one', 'det', 'bp0', 'bp1', 'bp2')
            if w == 'det':
                S *= one + 2 * t[0] * t[1] * t[2] - t[0]**2 - t[1]**2 - t[2]**2
            elif w != 'one':
                S *= one - x[int(w[2])]**2
            poly -= S
        d = chebyshev(poly, 3)
        for e, z in H.get((a, b, c), {}).items():
            d[e] = d.get(e, fmpq(0)) - z
        total += d.pop((0, 0, 0), fmpq(0)) - sum((abs(z) for z in d.values()), fmpq(0))
    return total


def pairs_part(P, R, orders, Z):
    total, size = fmpq(0), 1 + max(f[1] for feats, _, _ in R.values() for f in feats if f != ['g'])
    size = max([size] + [len(p) for r in P.values() for p in r['shares'].values()])
    for (a, b), r in P.items():
        s = fmpq_poly([(r['s0'] + r['s1']) / 2, (r['s1'] - r['s0']) / 2])
        t = 1 - s * s / 2
        Tx = [fmpq_poly([1]), (t - r['mid']) / r['rad']]
        while len(Tx) < size:
            Tx.append(2 * Tx[1] * Tx[-1] - Tx[-2])
        K = sum((c * Tx[n] for p in r['shares'].values() for n, c in enumerate(p)), fmpq_poly([0]))
        for root, other in ((a, b), (b, a)):
            for k in range(orders):
                feats, Y, e = R[root, k]
                form = fmpq_poly([0])
                for column in range(len(Y[0])):
                    value, rho = fmpq_poly([0]), 0
                    for y, f in zip(Y, feats):
                        if f == ['g']:
                            value += y[column]
                            rho += y[column]
                        elif f[0] == other:
                            value += y[column] * Tx[f[1]]
                    form += value * value + 2 * rho * value
                K += (1 - t * t)**k * form / fmpz(4**e)
        for n, c in enumerate(r['extra']):
            K -= c * t**n
        last, L = fmpq_poly([0]), fmpq_poly([1])
        for n in range(1, 1 + len(Z)):
            last, L = L, ((2 * n - 1) * t * L - (n - 1) * last) / n
            V, e = Z[n]
            K += fmpq(2 * sum(p * q for p, q in zip(V[a], V[b])), 4**e) * L
        rest = 1 - s * K
        for name, sign in (('lo', 1), ('hi', -1)):
            V, e = r['minor'][name]['m'], r['minor'][name]['e']
            TX = [fmpq_poly(T(n)) for n in range(len(V))]
            for column in range(len(V[0])):
                value = sum((v[column] * q for v, q in zip(V, TX)), fmpq_poly([0]))
                rest -= (1 + sign * XI) * value * value / fmpz(4**e)
        d = {}
        for n, c in enumerate(rest.coeffs()):
            for m, w in power(n).items():
                d[m] = d.get(m, fmpq(0)) + c * w
        low = d.pop(0, fmpq(0)) - sum((abs(c) for c in d.values()), fmpq(0))
        total += -low / r['s0'] if low < 0 else fmpq(0)
    return total


def bound(cert, clusters):
    assert cert['class_sizes'] == [1] * N
    P, R = read_pairs(cert), {}
    for r in cert['roots']:
        a, k, feats = r['a'], r['k'], r['feats']
        assert (a, k) not in R and len(feats) == len(r['Y']['m'])
        assert all(f == ['g'] and k == 0 or len(f) == 2 and f[0] != a and 0 <= f[0] < N and f[1] >= 0 for f in feats)
        R[a, k] = feats, r['Y']['m'], r['Y']['e']
    orders = len(R) // N
    Z = {z['n']: (z['V']['m'], z['V']['e']) for z in cert['zonal']}
    assert set(R) == {(a, k) for a in range(N) for k in range(orders)} and sorted(Z) == list(range(1, 1 + len(Z)))
    H, rest = clusters_part(P, clusters)
    roots = sum((fmpq(sum(y[k] for y, f in zip(Y, feats) if f == ['g'])**2, 4**e) for feats, Y, e in R.values() for k in range(len(Y[0]))), fmpq(0))
    zonal = sum((fmpq(sum(x * x for row in V for x in row), 4**e) for V, e in Z.values()), fmpq(0))
    out = dict(triples=triples_part(cert, P, R, orders, H), roots=roots, zonal=zonal, pairs=pairs_part(P, R, orders, Z), clusters=rest)
    out['bound'] = 2 * out['triples'] - sum(out.values(), fmpq(0))
    return {k: Fraction(int(x.p), int(x.q)) for k, x in out.items()}


if __name__ == '__main__':
    files = sorted({c['certificate'][:-3] for c in json.loads((here / 'cells.json').read_text())})
    names = sys.argv[1:] or files
    assert set(names) <= set(files)
    for name in names:
        begin = time.time()
        data, clusters = expand(load(name + '.xz')), load(name + '.clusters.xz')
        mine, middle = bound(data, clusters), time.time()
        other = certificate.bound(certificate.Certificate(data), clusters)
        assert set(mine) == set(other) and all(mine[k] == other[k] for k in mine), name
        print(f'PASS {name}: both programs return the same six rational numbers, B = {float(mine["bound"]):.12f}, '
              f'{middle - begin:.0f} s and {time.time() - middle:.0f} s', flush=True)
