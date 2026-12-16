"""Directed piecewise-linear and trilinear support tables for the family screen."""
from fractions import Fraction as Q
import math,sys,itertools
from flint import arb,ctx
import numpy as np
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
ctx.prec=96
P=1<<28
LO=Q(299,1000);CUT=Q(44,100);HI=Q(792,1000);HH=Q(806,1000)**2
def a(x):return arb(x.numerator)/x.denominator
def floor(x):
    y=x*P;k=int(y.lower().floor().unique_fmpz())
    assert k<=y and y<=k+2 and abs(k)<=4*P
    return k
def upper(x):
    y=x*P;k=int(y.upper().ceil().unique_fmpz())
    assert k>=y and abs(k)<=4*P
    return k

def intervals(m,c):
    if c==18:lo,hi=LO,HI
    else:
        k=c%9
        lo=2*k*LO*LO/(1+(k-1)*HI)-1
        hi=Q(2,100) if not c else (Q(40,100) if c==1 else CUT if c<9 else Q(5458,10000))
    if lo<CUT<hi:
        # Keep distinct copies of both sides of the discontinuous cost.
        if c==18:left=m//3-1
        else:left=3*m//4-1
        right=m-left-2
        return [(lo+(CUT-lo)*i/left,(CUT-lo)/left,1 if c==18 else 0) for i in range(left+1)]+[(CUT+(hi-CUT)*i/right,(hi-CUT)/right,0 if c==18 else 1) for i in range(right+1)]
    return [(lo+(hi-lo)*i/(m-1),(hi-lo)/(m-1),0) for i in range(m)]
def radials(c,m):
    points=intervals(m,c);rows=[]
    for i,(u,step,tag) in enumerate(points):
        t=a(u);f=1/(2-2*t).sqrt()
        polys=[arb(1),t];pr=[arb(0),arb(1)];sec=[arb(0),arb(0)]
        for j in range(1,10):
            sec.append(((2*j+1)*(2*pr[-1]+t*sec[-1])-j*sec[-2])/(j+1))
            pr.append(((2*j+1)*(polys[-1]+t*pr[-1])-j*pr[-2])/(j+1))
            polys.append(((2*j+1)*t*polys[-1]-j*polys[-2])/(j+1))
        v=[floor(x) for x in [f]+polys[1:]+[-((2-2*t).sqrt()),-((2+2*t).sqrt())]]
        lo=points[max(0,i-1)][0];hi=points[min(i+1,m-1)][0]
        assert hi-u<=step and u-lo<=step
        x=a(lo);z=a(hi);h=a(step)
        norm=[1/(2-2*z)/(2-2*z).sqrt(),1/(2+2*x)/(2+2*x).sqrt()] if c>=11 and c<18 else [arb(0),arb(0)]
        # Upper bound on the scalar interpolation loss for each sign of each coefficient.
        f2=3/(2-2*z)**2/(2-2*z).sqrt()
        w=h*h/8
        delta=[0,0,15,105,420,1260,3150,6930,13860,25740]
        pos=[upper(w*f2)]+[upper(w*(y+h*d)) for y,d in zip(sec[1:],delta)]+[upper(w*n) for n in norm]
        neg=[0]+[upper(w*(-y+h*d)) for y,d in zip(sec[1:],delta)]+[0,0]
        u0=t-a(Q('.65'))
        v+=[floor(u0*u0) if c==18 else 0,floor(u0**3) if c==18 else 0]
        pos+=[upper(2*w),upper(6*(z-a(Q('.65')))*w)]
        neg+=[upper(-2*w),upper(6*(a(Q('.65'))-x)*w)]
        rows.append(v+pos+neg+[floor(t-a(Q(65,100))),tag])
    return np.array(rows,dtype='i4')
def root_floor(x):
    return Q(math.isqrt(x*10**12//1),10**6)
def slab_bounds(box):
    lo,hi=zip(*box)
    step=max(y-x for x,y in box)
    # A weak face belongs to a hole and has Gram matrix >= .806² times the all-ones matrix.
    # An upper bound for its shifted determinant below zero excludes the entire box.
    weak=sum(y<=CUT for y in hi)
    if weak==3:return None
    if weak:
        V=[(x-HH,y-HH) for x,y in box]
        h=1-HH
        dmax=h**3+2*max(w*p*q for w,p,q in itertools.product(*V))-h*sum(max(0,x,-y)**2 for x,y in V)
        if dmax<0:return None
    d=min(1+2*x*y*z-x*x-y*y-z*z for x,y,z in itertools.product(*box))
    assert d>0
    l=min(lo);b=max(hi);r=max(b-l*l,b*b-l);f=1-b*b
    t=root_floor(d);g=root_floor(f)
    assert t>0 and g>0
    angle=r/(d*t)+2*((b/f+2*b*r/f**2)/t+r*r/(f*d*t))
    axial=3*(2*b)/(2+2*l)**2/root_floor(2+2*l)
    trans=3*(b-l)/(2-2*b)**2/root_floor(2-2*b)
    height=2*(1-l*l)/(d*t)+(1-l*l)**2/(d*t*g)+2*b*r/(t*f*g)+(1+2*b*b)/(f**2*g)
    return [math.ceil(P*step**2*k/8) for k in [angle,axial,trans,height]]
def faces(n):
    v=[x[0] for x in intervals(n,18)]
    slab=[i for i in range(n-1) if v[i]<v[i+1]]
    err=np.full((n,n,n,4),-1,dtype=np.int32)
    for inds in itertools.combinations_with_replacement(slab,3):
        q=slab_bounds([(v[i],v[i+1]) for i in inds])
        if q is None:continue
        assert min(q)>=0 and max(q)<4*P
        for sl in set(itertools.permutations(inds)):
            ids=tuple(slice(k,k+2) for k in sl)
            err[ids]=np.maximum(err[ids],q)
    h=[a(x) for x in v]
    t=np.zeros((n,n,n,4),dtype='i4')
    for i,w in enumerate(h):
        r=1/(2+2*w).sqrt();s=1/(2-2*w).sqrt()
        for j,p in enumerate(h):
            for k,q in enumerate(h[:j+1]):
                A=(p+q)*r; B=(q-p)*s
                C=(1-A*A-B*B).sqrt()
                angle=((w-p*q)/((1-p*p)*(1-q*q)).sqrt()).acos()
                u=list(map(floor,[angle,A,B,C]))
                t[i,j,k]=u
                if k!=j:u[2]=-u[2]-2;t[i,k,j]=u
    out=np.concatenate([t,t.transpose(2,0,1,3),t.transpose(1,2,0,3),err],axis=3)
    assert abs(out.astype(np.int64)).max()<=4*P
    return np.ascontiguousarray(out,dtype=np.int32)
def write(n,m):
    assert 8<=n<=128 and 32<=m<=1024 and n%2==0 and m%2==0 and sys.byteorder=='little'
    with open(f'tab{n}-{m}.bin','wb') as f:
        np.array([n,m,floor(arb.pi())],dtype='i4').tofile(f)
        for c in range(19):radials(c,n if c==18 else m).tofile(f)
        faces(n).tofile(f)
    print('PASS geometry',n,m,flush=True)
if __name__=='__main__':write(*map(int,sys.argv[1:]))
