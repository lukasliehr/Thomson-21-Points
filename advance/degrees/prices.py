"""Directed score table for entire classes of triangulations."""
from fractions import Fraction as Q
import sys,json,time,itertools,math
from pathlib import Path
import numpy as np
from flint import arb as A,ctx
if not __debug__ or sys.byteorder!='little':raise RuntimeError('enable assertions, little endian')
ctx.prec=128
S=10**8
U=16764162240
P=1<<28
def a(x):return A(x.numerator)/int(x.denominator)
def down(x):return int(x.lower().floor().unique_fmpz())
def up(x):return int(x.upper().ceil().unique_fmpz())
def radial(grid,z,den):
    # For -2 z_l P_l, an upper bound on the second derivative suffices.
    weight=[2*A(k)/S for k in z]
    res=[]
    for i,(u,h,tag) in enumerate(grid):
        x=a(u); step=a(h)
        b=a(grid[min(i+1,len(grid)-1)][0])
        assert u-grid[max(0,i-1)][0]<=h and grid[min(i+1,len(grid)-1)][0]-u<=h
        f=1/(2-2*x).sqrt()
        y=[A(1),x];p=[A(0),A(1)];d=[A(0),A(0)]
        for k in range(1,len(z)):
            y.append(((2*k+1)*x*y[-1]-k*y[-2])/(k+1))
            p.append(((2*k+1)*(y[-2]+x*p[-1])-k*p[-2])/(k+1))
            d.append(((2*k+1)*(2*p[-2]+x*d[-1])-k*d[-2])/(k+1))
        m3=[0 if k<3 else math.factorial(k+3)//(48*math.factorial(k-3))for k in range(1,len(z)+1)]
        der=3/(2-2*b)**2/(2-2*b).sqrt()+sum(w*(step*v-u2)for w,v,u2 in zip(weight,m3,d[1:]))
        m=f-sum(w*s for w,s in zip(weight,y[1:]))
        res.append(down(m*den)-max(0,up(der*step**2*den/8)))
    return res
def geom(n):
    from tables import intervals
    grid=intervals(n,18)
    with open(f'tab{n}-640.bin','rb') as f:
        assert np.fromfile(f,'i4',count=3)[:2].tolist()==[n,640]
        f.seek(12+(640*18+n)*29*4)
        V=np.fromfile(f,'i4').reshape(n**3,16)
    X=np.fromfile(f'extra{n}.bin','i4').reshape(n**3,6)
    with open(f'bd{n}.bin','rb')as f:
        a0,m=np.fromfile(f,'i4',count=2)
        assert a0==n
        state=np.fromfile(f,'i4',count=n**3)
        cross=np.fromfile(f,'i4').reshape(m,3)
    assert np.abs(X.astype('i8')).max()<=4*P and np.abs(V.astype('i8')).max()<=4*P
    ids=V[:,12]>=0
    valid=np.nonzero(ids&(state==1))[0]
    ca,cb,r=cross[ids[cross[:,0]]&ids[cross[:,1]]].T
    assert np.all((0<=r)&(r<65536))
    return grid,V,X,valid,ca,cb,r
def make(geo,coeff):
    grid,V,X,valid,ca,cb,r=geo
    n=len(grid)
    L=coeff['angle'];z=coeff['z'];q=coeff['weak'];p=coeff['link']
    assert len(L)==5 and all(0<=j<=S for j in L+z+[q,p]) and 1<=len(z)<=18
    phi=np.array(radial(grid,z,P),dtype='i8')
    assert abs(phi).max()<2*P
    H=phi*S+np.array([t[2] for t in grid],dtype='i8')*p*P
    # Node units 1/(2*P*S).
    base=(H[:,None,None]+H[None,:,None]+H[None,None,:]).ravel()
    base+=2*q*X[:,:3].sum(1)
    angle=V[:,0::4][:,:3].astype('i8')
    err=V[:,12].astype('i8')
    def limit(ds):
        weights=[L[d]for d in ds]
        y=base.copy()
        for j in range(3):y+=angle[:,j]*(2*weights[j])
        y-=2*(sum(weights)-3*min(weights))*err
        m=int(y[valid].min())
        x=y[ca];diff=y[cb]-x
        # lower fraction, rounded difference, positive slopes;
        # nonpositive slopes covered by endpoint cb.
        cut=(x<m)&(diff>0)
        if cut.any():m=min(m,int((x[cut]+(diff[cut]>>16)*r[cut]).min()))
        return m//(2*P)
    fs=[limit(ds)for ds in itertools.combinations_with_replacement(range(5),3)]
    def total(l,h,extra):
        m=4096
        step=(h-l)/m
        return min(radial([(l+i*step,step,0)for i in range(m+1)],z,S))+extra
    low=total(Q(-1),Q('.44'),0)
    high=total(Q('.44'),Q('.546'),p)
    cn=min(low,high)
    base=-U-21*sum(z)-7*p+153*cn
    v=[-up(A.pi()*2*k)for k in L]
    print('Nonedge',low,high,'base',base,'vertex',v,flush=True)
    return dict(base=base,v=v,fs=fs)
def score(pr,name):
    from fit import load
    D,F,N=load(name)
    return (pr['base']+D@pr['v']+F@pr['fs'])/S
if __name__=='__main__':
    n=int(sys.argv[1])
    g=geom(n)
    out=[]
    for f in sys.argv[2:]:
        data=json.loads(Path(f).read_text())
        pr=make(g,data);out.append(pr)
        if Path('ten8.npz').exists():
            for name in ['ten8','ten7']:
                s=score(pr,name)
                print(name,len(s),(s>0).sum(),np.percentile(s,[0,1,5,50,95,100]))
    Path('price.json').write_text(json.dumps(out)+'\n')
