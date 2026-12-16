"""K5 and crossing completion by small exact matrix inequalities."""
from itertools import combinations, product
from fractions import Fraction as F
import sys

def positive(matrix):
    # Bareiss elimination, with Sylvester's criterion.
    d = 1
    while matrix:
        pivot = matrix[0][0]
        if pivot <= 0:
            return False
        matrix = [[(pivot * a - row[0]*b)//d for a,b in zip(row[1:], matrix[0][1:])] for row in matrix[1:]]
        d = pivot
    return True

def check(a, b, q=1000, t=None, s=None):
    assert 0 < a < b < q
    assert (q + 2*a)*q > 3*b*b
    for u,v in product((a,b), repeat=2):
        assert (b*q-u*v)**2*(2*q+2*a) < (q*q-u*u)*(q*q-v*v)*(q+2*a)
    def crossing(u,v,w):
        assert positive([[q,-a,a,-u],[-a,q,-v,a],[a,-v,q,-w],[-u,a,-w,q]]), 'incomplete crossing'
    if t is None:
        crossing(b,b,b)
        t=b
        sizes=[0]
    else:
        assert a<s<t<=b
        crossing(t,t,t)
        crossing(b,b,s)
        crossing(s,s,b)
        sizes=[0,1,2]
    print('Empty arcs and triangles. Every crossing completes a 4-clique.')
    rows = list(combinations(range(5), 2))
    for k in sizes:
        matching = [(2*i,2*i+1) for i in range(k)]
        ranges = [(t,b) if (i,j) in matching else (a,s if i<2*k else t) for i,j in rows]
        for corner in product(*ranges):
            g = [[q*(i==j) for j in range(5)] for i in range(5)]
            for (i,j), x in zip(rows, corner):
                g[i][j] = g[j][i] = x
            M = [[g[i][u]*(j==v) - g[i][v]*(j==u) + g[j][v]*(i==u) - g[j][u]*(i==v) for (u,v) in rows] for (i,j) in rows]
            assert positive(M), ('K5 corner failed', corner)
    print('K5 excluded by',1024*len(sizes),'additive-compound tests, a =', F(a,q), 'b =', F(b,q))

if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    check(*map(int, sys.argv[1:]))
