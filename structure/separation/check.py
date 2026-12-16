"""Exact replay. No numerical packages required. Run in this folder."""
from fractions import Fraction as F
import json
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import sys
import univariate as un
from kernel import P, check, polynomial, layers, verify_box

def load(path):
    return json.loads(Path(path).read_text(), parse_float=F)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def candidate(n):
    data=load(f'p{n}.json')
    rows=data['rows']
    check(n==data['N']==len(rows) and n>2,'point count')
    check(all(len(x)==3 and all(type(a)==int for a in x) and dot(x,x)>0 for x in rows),'nonzero 3-vectors')
    # Exact upper bounds on the dot and chord reciprocal after normalizing.
    scale=10**16
    ub=0
    for x,y in combinations(rows,2):
        s=dot(x,y)
        d=isqrt(dot(x,x)*dot(y,y))
        t=F(s, d if s>=0 else d+1)
        check(t<1,'distinct points')
        ub+=isqrt(int(scale**2/(2-2*t)))+1
    U=F(data['U'])
    check(F(ub, scale)<U, 'candidate bound')
    print(f'N={n}: explicit normalized competitor E < {ub}/{scale} < {U}.')
    return U

def chord(t):
    scale=10**10
    return F(isqrt(int((2-2*t)*scale**2)),scale)

def initial(n,u,cert):
    h=cert['h']
    gain=F(cert['gain'])
    top=F(cert['top'])
    check(-1<top<1 and gain>=0 and all(q>=0 for q in h[1:]),'initial signs')
    LB=comb(n,2)*h[0]-F(n,2)*sum(h[1:])+gain
    check(LB>u,'initial bound')
    f=[F(0)]
    for coeff,p in zip(h,un.legendre(len(h)-1)):
        f=un.padd(f,[coeff*v for v in p])
    for c,end in [(0,F(2)),(gain,chord(top)+F(1,10**10))]:
        shifted=un.padd(f,[c])
        q=[F(1)]+[-v for v in un.compose(shifted,[1,0,F(-1,2)])]
        check(un.prove_nonneg(q,F(0),end,False)[0],'minorant')
    print(f'  With one pair >= {top}, the energy exceeds U by at least {LB-u}.')
    return top

def interval(n,u,lo,hi,theta,b,cert):
    check(-1<lo<hi<1 and -1<theta<=b<1, 'interval')
    if isinstance(cert,list):
        t=P({(0,0,1):F(1)})
        check(len(cert)==2,"interpolation")
        p=(hi-t)*polynomial(cert[0],lo,n,u)+(t-lo)*polynomial(cert[1],lo,n,u)
    else:
        p=polynomial(cert,lo,n,u)
    leaves=sum(verify_box(layer,lo,hi,chord(theta),F(2),chord(b),F(2)) for layer in layers(p,lo,hi,chord(theta),chord(b)))
    print(f'  Excluded [{lo}, {hi}] with third point limits {theta}, {b} using {leaves} rectangles.')
    return leaves

def replay(n,filename,only=None):
    u=candidate(n)
    data=load(filename)
    check(data['N']==n,'N')
    b=initial(n,u,data['initial'])
    leaves=0
    for lo,cert in data['upper']:
        leaves+=interval(n,u,F(lo),b,b,b,cert)
        b=F(lo)
    print(f'PASS N={n}: stationary E <= {u} forces all pair products below {b}. {leaves} rectangles.')
    paths=sorted(Path(".").glob(f"gap{n}_*.json")) if only is None else [Path(only)]
    for gap in map(load,paths):
        theta=F(gap['theta'])
        start=F(gap['start'])
        lo=start
        leaves=0
        for hi,cert in gap['rows']:
            leaves+=interval(n,u,lo,F(hi),theta,b,cert)
            lo=F(hi)
        check(lo==F(gap['end']) and start<lo,'gap coverage')
        print(f'PASS N={n}: at threshold {theta}, pair products in [{start}, {lo}] require a common contact. {leaves} rectangles.')

if __name__=='__main__':
    for s in sys.argv[1:] or ['21']:
        replay(int(s), f'cert{s}.json')
