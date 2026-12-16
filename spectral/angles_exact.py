"""Rigorous overlap or contact bound from facial angles in a geodesic triangulation."""
import itertools,ctypes,math,sys,json,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from flint import arb,ctx
from replay import decode,ii,jj
assert __debug__
if not __debug__: raise RuntimeError("Run with assertions enabled")
ctx.prec=86
N=21
F=1<<24
P=1<<30
S=F*P
U=Q(1676416224,10**7)
RANKS=[9,3,4,3,2,4]
ASSUME_GAP=False
LO=Q(35,100)
HI=Q(792,1000)
NON=Q(46,100)
def ar(t):
    return arb(t.numerator)/t.denominator
def floor30(v):
    q=v*P
    b=int(q.lower().floor().unique_fmpz())
    assert q<b+2
    return b
def angles(n):
    w=[ar(LO+(HI-LO)*k/n) for k in range(n+1)]
    a=np.empty((n+1,n+1,n+1),dtype=np.int64)
    for i,x in enumerate(w):
        for j,y in enumerate(w[:i+1]):
            xy=x*y
            r=1/((1-x*x)*(1-y*y)).sqrt()
            a[:,i,j]=a[:,j,i]=[floor30(((z-xy)*r).acos()) for z in w]
    assert np.abs(a).max()<4*P
    return a
def radial(lo,hi,n):
    t=[ar(lo+(hi-lo)*k/n) for k in range(n+1)]
    def row(x):
        pp=[arb(1),x]
        for j in range(1,6):pp.append(((2*j+1)*x*pp[-1]-j*pp[-2])/(j+1))
        return list(map(floor30,[1/(2-2*x).sqrt()]+pp[1:]))
    v=np.asarray([row(z) for z in t],dtype=np.int64)
    assert np.abs(v[:,1:]).max()<=P+1 and np.abs(v[:,0]).max()<2*P
    return v
def derivative_bounds():
    # The determinant is concave in each argument, hence its minimum is at a corner.
    d=min(1+2*x*y*z-x*x-y*y-z*z for x,y,z in itertools.product([LO,HI],repeat=3))
    assert d>=Q(6,100) and d>=Q(24,100)**2
    den=Q(37,100); r=Q(67,100); root=Q(24,100)
    assert 1-HI**2>=den and max(HI-LO**2,HI**2-LO)<=r
    assert r/(d*root)<=128
    assert (HI/den+2*HI*r/den**2)/root+r*r/(den*d*root)<=128
    # f'' <= 27 on [-1, HI].
    assert 9<27**2*(2-2*HI)**5
def tables(n,steps):
    assert 1 <= n <= 512 and steps>0
    derivative_bounds()
    angle=angles(n)
    data=[]
    for c in range(9):
        lo,hi,g=(LO,HI,n) if c==8 else (2*c*LO**2/(1+(c-1)*HI)-1,(Q(11,100) if ASSUME_GAP and c==0 else NON),steps)
        data.append((radial(lo,hi,g),(hi-lo)**2/(8*g*g)))
    lib=ctypes.CDLL('./face.so')
    fn=lib.face_min
    fn.restype=ctypes.c_int64
    fn.argtypes=[ctypes.c_int]+[ctypes.c_void_p]*3
    return angle,data,fn
def check(certificate,table):
    angle,data,fn=table
    n=len(angle)-1
    item=json.loads(Path(certificate).read_text())
    raw=item['g6'].encode('ascii')+b'\n'
    A,D=decode(np.frombuffer(raw,'u1').reshape(1,-1)); A=A[0]
    faces=np.array([(i,j,k) for i,j,k in itertools.combinations(range(21),3) if A[i,j] and A[j,k] and A[k,i]])
    assert A.sum()==114 and len(faces)==38 and np.all((A@A)[A==1]==2)
    assert len(item['x'])==603 and all(type(x)==int and abs(x)<=F for x in item['x'])
    x=np.array(item['x'],dtype=np.int64)
    fac=x[:525].reshape(-1,21); L=x[525:546]; V=x[546:]
    starts=np.cumsum([0]+RANKS)[:-1]
    z=np.add.reduceat(fac[:,ii]*fac[:,jj],starts,axis=0).T
    # Each coefficient floor misses the true value by less than 2^-24.
    co=(-2*z)//F
    assert np.abs(co).max()<=2*F
    score=-U-Q(sum(int(v)**2 for v in x[:525]),F**2)
    pi=floor30(arb.pi())
    score-=Q(2*int(L.sum())*(pi+2*(int(L.sum())>0)),S)
    typ=np.where(A[ii,jj],8,(A@A)[ii,jj])
    h=np.empty((57,n+1),dtype=np.int64)
    for c,(v,err) in enumerate(data):
        sel=np.where(typ==c)[0]
        if not len(sel):continue
        # All dot products have magnitude at most 6*2F*(P+1).
        w=co[sel]@v[:,1:].T+F*v[:,0]
        w-=6*P+2*np.abs(co[sel]).sum(1)[:,None]
        assert np.abs(w).max()<=15*S
        # Interpolation loss of radial functions, each edge charged once in total.
        bound=27*len(sel)+Q(sum(map(int,np.abs(2*z[sel])@np.array([0,3,15,45,105,210]))),F*F)
        score-=err*bound
        if c<8:score+=Q(sum(map(int,w.min(1))),S)
        else:h[:]=w
    edges=np.where(typ==8)[0]
    lut=np.zeros((21,21),dtype=int);lut[ii[edges],jj[edges]]=np.arange(57);lut+=lut.T
    sign=np.ones(57,dtype=np.int64)
    shift=np.array([math.floor(P*(LO+(HI-LO)*k/n-Q(65,100))) for k in range(n+1)],dtype=np.int64)
    assert np.abs(shift).max()<P
    occ=np.zeros(57,dtype=int)
    for f in faces:
        i,j,k=f
        e=lut[[j,k,i],[k,i,j]]
        v=V[e]*sign[e]
        sign[e]*=-1;occ[e]+=1
        H=h[e]//2+v[:,None]*shift-np.abs(v)[:,None]
        assert H.flags.c_contiguous and np.abs(H).max()<=16*S
        q=L[f]
        assert q.flags.c_contiguous
        val=fn(n+1,angle.ctypes.data,H.ctypes.data,q.ctypes.data)
        score+=Q(val-2*int(np.abs(q).sum()),S)
        score-=data[8][1]*128*3*Q(int(np.abs(q).sum()),F)
    assert np.all(occ==2)
    print(certificate,'PASS' if score>0 else 'open','margin >',math.floor(score*10**9)/10**9,flush=True)
    return score>0
if __name__=='__main__':
    if sys.argv[1]=='export':
        for name in sys.argv[2:]:
            w=np.load(name)
            item=dict(g6=w['r'].tobytes().decode('ascii').strip(),x=np.rint(w['x']*F).astype(int).tolist())
            Path(name).with_suffix('.json').write_text(json.dumps(item,separators=(',',':'))+'\n')
    else:
        if sys.argv[1]=='gap44':
            ASSUME_GAP=True
            LO=NON=Q(44,100)
            del sys.argv[1]
        elif sys.argv[1]=='narrow':
            del sys.argv[1]
        else: raise ValueError('Specify gap44 or narrow')
        print('domains',LO,HI,NON,'c0 gap',ASSUME_GAP,flush=True)
        t0=time.process_time()
        tab=tables(int(sys.argv[1]),1024)
        print('tables cpu',time.process_time()-t0,flush=True)
        got=sum(check(path,tab) for path in sys.argv[2:])
        print('passed',got,'of',len(sys.argv)-2,'cpu',time.process_time()-t0)
