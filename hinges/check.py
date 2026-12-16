"""Rigorous spherical face and opposite-vertex comparison on exact contacts.
Run table3.py first in a clean scratch directory, see replay.sh.
"""
from pathlib import Path
import math,sys,ctypes as ct,json,multiprocessing,itertools
from fractions import Fraction as Q
import numpy as np
from flint import arb,ctx
from table3 import P,floor
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'spectral'))
from replay import ii,jj,decode
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=96
F=1<<24
S=P*F
D=1<<12
WIDE=False
DEG=6
RANKS=[9,3,4,3,2,4]
LO=Q(44,100); HI=Q(792,1000); U=Q(1676416224,10**7)
def ar(x):return arb(x.numerator)/x.denominator
def upper(x):
    y=int((x*D).upper().ceil().unique_fmpz())+1
    assert x*D<y
    return y
def radial(lo,hi,n,diag):
    step=(hi-lo)/n
    table=[];b=[];e=[]
    for i in range(n+1):
        t=ar(lo+step*i);f=1/(2-2*t).sqrt()
        polys=[arb(1),t];pr=[arb(0),arb(1)];sec=[arb(0),arb(0)]
        for j in range(1,DEG):
            sec.append(((2*j+1)*(2*pr[-1]+t*sec[-1])-j*sec[-2])/(j+1))
            pr.append(((2*j+1)*(polys[-1]+t*pr[-1])-j*pr[-2])/(j+1))
            polys.append(((2*j+1)*t*polys[-1]-j*polys[-2])/(j+1))
        ds=[-((2-2*t).sqrt()),-((2+2*t).sqrt())]
        table.append(list(map(floor,[f]+polys[1:]+ds)))
        a=ar(lo+step*max(i-1,0)); z=ar(lo+step*min(n,i+1))
        f2=3/(2-2*z)**2/(2-2*z).sqrt()
        if diag:
            assert lo>Q(-9,10)
        second=[1/(2-2*z)/(2-2*z).sqrt(),1/(2+2*a)/(2+2*a).sqrt()] if diag else [arb(0),arb(0)]
        b.append(list(map(upper,[f2]+sec[1:]+second)))
        e.append([0]+[upper(ar(step)*m)+2 for m in [0,0,15,105,420,1260,3150,6930,13860,25740][:DEG]]+[0,0])
        assert all(sec[j]*D>b[-1][j]-3 for j in range(1,DEG+1))
    A,B,E=[np.ascontiguousarray(u,dtype='i8') for u in (table,b,e)]
    assert np.abs(A).max()<=3*P and np.abs(B).max()<1600*D and np.abs(E).max()<1600*D
    # ceil of width^2 * 2^28/(8*2^12) in units 1/2^16
    mult=math.ceil(step**2*P*65536/(8*D))
    assert 0<mult<20000
    return A,B,E,mult
def verify_bounds():
    # Crude global bounds for alpha, a, b and c on the entire contact cube.
    d=min(1+2*x*y*z-x*x-y*y-z*z for x,y,z in itertools.product([LO,HI],repeat=3))
    r=max(HI-LO**2,HI**2-LO)
    f=1-HI**2
    t=Q(17 if WIDE else 31,100);g=Q(60,100)
    bound=360 if WIDE else 80
    assert d>=t*t and f>=g*g
    assert max(r/(d*t),(HI/f+2*HI*r/f**2)/t+r*r/(f*d*t))<=bound
    assert 3*2*HI/(2+2*LO)**2<=1 and 3*(HI-LO)/(2-2*HI)**2/Q(64,100)<=(14 if WIDE else 10)
    assert 2-2*HI>Q(64,100)**2
    assert (1-LO**2)/d/t<=bound
    assert (1-LO**2)**2/(d*t*g)+2*HI*r/(t*f*g)+(1+2*HI**2)/(f**2*g)<=bound
def init(n):
    global tab,func,argc,R
    verify_bounds()
    A=np.load(f'tab{n}.npy',allow_pickle=False)
    assert A.shape==(n+1,n+1,n+1,4) and A.dtype==np.int32 and np.abs(A.astype('i8')).max()<=4*P
    tab=np.ascontiguousarray(np.concatenate([A,A.transpose(2,0,1,3),A.transpose(1,2,0,3)],axis=3))
    lib=ct.CDLL('./grid.so')
    func=lib.grid;func.restype=ct.c_int64;func.argtypes=[ct.c_int]+[ct.c_void_p]*3
    argc=(HI-LO)**2/(8*n*n)
    R=[]
    for c in range(9):
        lo,hi,g=(LO,HI,n) if c==8 else (2*c*LO**2/(1+(c-1)*HI)-1,Q(11,100) if not c else LO,1792)
        if WIDE and c!=8:hi=Q(583,1000)
        R.append(radial(lo,hi,g,c in range(2,8)))
def certificate(j):
    file=Path(f'gap44-{j}.json' if DEG==6 else f'd10-{j}.json')
    if not file.is_file():return False
    item=json.loads(file.read_text())
    raw=item['g6'].encode('ascii')+b'\n'
    assert data[j].tobytes()==raw
    A,D0=decode(data[j:j+1]);A=A[0]
    faces=np.array([(i,j,k) for i,j,k in itertools.combinations(range(21),3) if A[i,j] and A[j,k] and A[k,i]])
    assert A.sum()==114 and len(faces)==38 and np.all((A@A)[A==1]==2)
    k0=sum(RANKS)*21
    assert len(item['x'])==k0+420 and all(type(x)==int and abs(x)<=F for x in item['x'])
    x=np.array(item['x'],dtype='i8')
    fac=x[:k0].reshape(-1,21); L=x[k0:k0+21]; V=x[k0+21:k0+78];M=x[k0+78:].reshape(57,2,3)
    z=np.add.reduceat(fac[:,ii]*fac[:,jj],np.cumsum([0]+RANKS)[:-1],axis=0).T
    co=(-2*z)//F
    assert np.abs(co).max()<=2*F
    score=-U-Q(sum(int(v)**2 for v in x[:k0]),F**2)
    pi=floor(arb.pi())
    score-=Q(2*int(L.sum())*(pi+2*(int(L.sum())>0)),S)
    typ=np.where(A[ii,jj],8,(A@A)[ii,jj])
    edges=np.where(typ==8)[0]
    lut=np.zeros((21,21),dtype=int);lut[ii,jj]=np.arange(210);lut+=lut.T
    i0,j0,k0=faces.T
    idx=np.c_[lut[j0,k0],lut[k0,i0],lut[i0,j0]]
    loc=np.searchsorted(edges,idx)
    assert np.array_equal(edges[loc],idx)
    extra=np.zeros((210,2),dtype='i8')
    for t in range(57):
        a,b=faces[loc==t]
        pair=lut[a,b]
        assert a!=b and 2<=typ[pair]<=7
        for k in range(2):
            h=sum(int(v)**2 for v in M[t,k])
            extra[pair,k]+=math.isqrt(h)+1
    assert extra.max()<=8*F
    weights=np.column_stack((np.full(210,F,'i8'),co,extra))
    n=len(tab)
    for c,(v,b,e,mult) in enumerate(R):
        sel=np.where(typ==c)[0]
        if not len(sel):continue
        w=weights[sel]; assert np.abs(w).sum(1).max()<=32*F
        # The second derivative upper bound is taken on BOTH adjacent cells.
        top=np.maximum(0,w@b.T+np.abs(w)@e.T)
        assert np.max(top)<(1<<48)
        assert int(top.max())*mult<2**62
        bound=w@v.T-(top*mult+65535)//65536
        bound-=(DEG*P+2*np.abs(w).sum(1))[:,None]
        assert np.abs(bound).max()<=15*S
        if c<8:score+=Q(sum(map(int,bound.min(1))),S)
        else:h=bound
    occ=np.zeros(57,dtype=int)
    shift=np.array([math.floor(P*(LO+(HI-LO)*k/(n-1)-Q(65,100))) for k in range(n)],dtype='i8')
    err=[1080,1,14,1080] if WIDE else [240,1,10,240]
    for face,es in zip(faces,loc):
        s=1-2*occ[es]
        assert (abs(s)==1).all()
        occ[es]+=1
        H=h[es]//2+(s*V[es])[:,None]*shift-np.abs(V[es])[:,None]
        assert H.flags.c_contiguous and np.abs(H).max()<=16*S
        orient=np.array([1,-1,1])
        a=M[es,0];b=M[es,1]
        q=np.column_stack([L[face],s*a[:,0]+b[:,0],orient*(s*a[:,1]+b[:,1]),a[:,2]+s*b[:,2]])
        assert np.abs(q).max()<=2*F
        m=np.ascontiguousarray(q,dtype='i4')
        val=func(n,tab.ctypes.data,H.ctypes.data,m.ctypes.data)
        score+=Q(val-2*int(np.abs(q).sum()),S)
        score-=argc*Q(int((np.abs(q)*err).sum()),F)
    assert np.all(occ==2)
    print(j,'PASS' if score>0 else 'open',math.floor(score*10**9)/10**9,flush=True)
    return score>0
if __name__=='__main__':
    if sys.argv[-1]=='higher':
        DEG=10
        RANKS=[9,6,6,5,4,4,3,3,2,2]
        sys.argv.pop()
    data=np.fromfile(sys.argv[3] if len(sys.argv)>3 else '../spectral/recorded-refined-left.g6','u1').reshape(-1,37)
    if len(sys.argv)==3:assert len(data)==97
    init(int(sys.argv[1]))
    with multiprocessing.get_context('fork').Pool(int(sys.argv[2])) as pool:
        ok=pool.map(certificate,range(len(data)))
    left=data[~np.array(ok)]
    if DEG==6:left.tofile('left.g6')
    else:
        entries=Path('left.g6').read_bytes().splitlines(keepends=True)
        for rec in data[np.array(ok)]:entries.remove(rec.tobytes())
        Path('after.g6').write_bytes(b''.join(entries))
        print('After refinement',len(entries))
    if DEG==6:print('Proved',sum(ok),'of',len(ok),'remaining',len(left),flush=True)
