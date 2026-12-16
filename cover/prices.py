"""Family comparison. Reuses verification tables and derivative bounds from the paired-face checker."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'hinges'))
import check as verifier
from check import *
from decode8 import decode8
def init_prices(n):
    global tab,func,argc,R,LO
    LO=verifier.LO=Q(299,1000)
    verifier.WIDE=True
    verifier.init(n)
    tab,argc,R=verifier.tab,verifier.argc,verifier.R
    lib=ct.CDLL('./regions.so')
    func=lib.grid_regions
    func.argtypes=[ct.c_int,ct.c_int]+[ct.c_void_p]*4
    func.restype=None
def certificate(j):
    file=Path(f'{prefix}-{j}.json')
    assert file.is_file()
    item=json.loads(file.read_text())
    raw=item['g6'].encode('ascii')+b'\n'
    assert data[j].tobytes()==raw
    A,D0=decode8(data[j:j+1]);A=A[0]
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
    typ=np.where(A[ii,jj],8,np.minimum(7,(A@A)[ii,jj]))
    edges=np.where(typ==8)[0]
    lut=np.zeros((21,21),dtype=int);lut[ii,jj]=np.arange(210);lut+=lut.T
    i0,j0,k0=faces.T
    idx=np.c_[lut[j0,k0],lut[k0,i0],lut[i0,j0]]
    loc=np.searchsorted(edges,idx)
    assert np.array_equal(edges[loc],idx)
    opposite=[]
    extra=np.zeros((210,2),dtype='i8')
    for t in range(57):
        a,b=faces[loc==t]
        pair=lut[a,b]
        opposite.append(pair)
        assert a!=b and 2<=typ[pair]<=7
        for k in range(2):
            h=sum(int(v)**2 for v in M[t,k])
            extra[pair,k]+=math.isqrt(h)+1
    assert extra.max()<=8*F
    weights=np.column_stack((np.full(210,F,'i8'),co,extra))
    n=len(tab)
    promotion=[0]*210;gap={}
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
        if c<8:
            count=bound.shape[1]-1
            lo=2*c*verifier.LO**2/(1+(c-1)*HI)-1
            cut=math.floor(count*(Q(44,100)-lo)/(Q(583,1000)-lo))
            base=bound[:,:cut+2].min(1)
            price=bound[:,cut:].min(1)-base
            if c==0:
                kcut=math.floor(count*(Q(11,100)-lo)/(Q(583,1000)-lo))
                tight=bound[:,:kcut+2].min(1)
                for pair,amount in zip(sel,tight-base):
                    if amount>0:gap[int(pair)]=int(amount)
            score+=Q(sum(map(int,base)),S)
            for pair,amount in zip(sel,price):promotion[pair]=int(amount)
        else:h=bound
    occ=np.zeros(57,dtype=int)
    shift=np.array([math.floor(P*(LO+(HI-LO)*k/(n-1)-Q(65,100))) for k in range(n)],dtype='i8')
    err=[1080,1,14,1080]
    prices=[]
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
        out=np.zeros(8,dtype='i8')
        j0=math.floor((n-1)*(Q(44,100)-verifier.LO)/(HI-verifier.LO))
        func(n,j0,tab.ctypes.data,H.ctypes.data,m.ctypes.data,out.ctypes.data)
        assert np.abs(out).max()<=144*S
        val=int(out[0])
        prices.append([int(z)-val for z in out])
        score+=Q(val-2*int(np.abs(q).sum()),S)
        score-=argc*Q(int((np.abs(q)*err).sum()),F)
    assert np.all(occ==2)
    # Cost units are 2^-52. Disregard conflicts except for the two weak
    # diagonals in the same face when a pentagon is involved.
    w=[0]*57; correction=0
    for es,p in zip(loc,prices):
        for i,e in enumerate(es):
            w[e]+=p[1<<i]
        for i,k in itertools.combinations(range(3),2):
            correction=min(correction,p[(1<<i)+(1<<k)]-p[1<<i]-p[1<<k])
    W=sorted(w)
    M=sorted(promotion[t] for t in opposite)
    allbounds=[]
    for H in range(2):
        for d in range(2*H,8):
            for q in range(min(5-H,d-2*H,10-d)+1):
                allbounds.append(score+Q(sum(W[:d-q])+sum(M[:q])+H*correction,S))
    broad=score+Q(sum(min(p) for p in prices)+sum(min(k,0) for k in promotion),S)
    result=max(broad,min(allbounds))
    import matching
    lp=matching.bound(edges,loc,faces,prices,promotion,opposite,ii,jj,score,S)
    gapbound=matching.bound(edges,loc,faces,prices,promotion,opposite,ii,jj,score,S,gap)
    lp=max(lp,gapbound)
    print(j,'base',math.floor(score*10**8)/10**8,'broad',math.floor(broad*10**8)/10**8,'budget',math.floor(result*10**8)/10**8,'LP',math.floor(lp*10**8)/10**8,'PASS' if max(lp,result)>0 else 'open',flush=True)
    return max(lp,result)>0
if __name__=='__main__':
    filename,prefix=sys.argv[1:3] if len(sys.argv)>1 else ('trial.g6','gap44')
    data=np.fromfile(filename,'u1').reshape(-1,37)
    if len(sys.argv)==1: assert len(data)==10
    init_prices(184)
    with multiprocessing.get_context('fork').Pool(2) as pool:
        ok=pool.map(certificate,range(len(data)))
    print('Accepted families',sum(ok),'of',len(ok))
    if len(sys.argv)==1:assert sum(ok)>=5
