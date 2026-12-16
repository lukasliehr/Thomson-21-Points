"""Rigorous directed one-dimensional supports. Use 192 edge cells and 2048 nonedge cells."""
from fractions import Fraction as Q
import math,sys,os
from pathlib import Path
import numpy as np
from flint import arb,ctx
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'hinges'))
from table3 import P,floor,make
if not __debug__:raise SystemExit('enable assertions')
def ar(t):return arb(t.numerator)/t.denominator
def up(t):
    x=t*P
    y=int(x.upper().ceil().unique_fmpz())+1
    assert y>=x and abs(y)<=4*P
    return y
def radial(lo,hi,n,diag):
    step=(hi-lo)/n
    table=[]
    for i in range(n+1):
        t=ar(lo+step*i);f=1/(2-2*t).sqrt()
        polys=[arb(1),t];pr=[arb(0),arb(1)];sec=[arb(0),arb(0)]
        for j in range(1,10):
            sec.append(((2*j+1)*(2*pr[-1]+t*sec[-1])-j*sec[-2])/(j+1))
            pr.append(((2*j+1)*(polys[-1]+t*pr[-1])-j*pr[-2])/(j+1))
            polys.append(((2*j+1)*t*polys[-1]-j*polys[-2])/(j+1))
        ds=[-((2-2*t).sqrt()),-((2+2*t).sqrt())]
        vals=[f]+polys[1:]+ds+[(t-ar(Q(13,20)))**i if lo>0 else arb(0) for i in (1,2,3)]
        a=ar(lo+step*max(i-1,0)); z=ar(lo+step*min(n,i+1))
        f2=3/(2-2*z)**2/(2-2*z).sqrt()
        second=[1/(2-2*z)/(2-2*z).sqrt(),1/(2+2*a)/(2+2*a).sqrt()] if diag else [arb(0),arb(0)]
        err=[0,0,15,105,420,1260,3150,6930,13860,25740]
        h=ar(step);L=h*h/8
        pos=[f2]+[v+h*q for v,q in zip(sec[1:],err)]+second+[0,2,6*(z-ar(Q(13,20)))]
        neg=[0]+[-v+h*q for v,q in zip(sec[1:],err)]+[0,0,0,-2,-6*(a-ar(Q(13,20)))]
        table.append(list(map(floor,vals))+[up(L*v)for v in pos+neg])
    return np.array(table,dtype='i4')
def prepare(n=192,m=2048):
    assert not n%8 and m==2048
    a,b=Q(44,100),Q(792,1000)
    with open(f'rad{n}.bin','wb') as f:
        np.array([n,m,floor(arb.pi())],dtype='i4').tofile(f)
        for c in range(9):
            lo,hi,g=(a,b,n) if c==8 else (2*c*a*a/(1+(c-1)*b)-1,Q(2,100) if not c else Q(39,100) if c==1 else a,m)
            radial(lo,hi,g,2<=c<=7).tofile(f)
    if len(sys.argv)>2 and sys.argv[2]=="rad":return
    make(n)
    v=np.load(f'tab{n}.npy',allow_pickle=False)
    assert abs(v.astype('i8')).max()<=4*P
    v.tofile(f'phi{n}.bin')
    print('PASS n =',n,'m =',m)
if __name__=='__main__':prepare(int(sys.argv[1]) if len(sys.argv)>1 else 192)
