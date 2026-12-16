"""Refine one-pole witnesses by adding negative local minima in angular coordinates.
This floating-point search is independent of any exact verification.
"""
from search import Strong,np,sys,time,os
import ctypes as C
mod=C.CDLL('./min.so')
arr=np.ctypeslib.ndpointer(np.float64,flags='C_CONTIGUOUS')
mod.minimize_mark.argtypes=[arr,C.c_int,arr,arr,C.c_int]; mod.minimize_mark.restype=None

class Eval:
    def __init__(self,m,P,x):
        self.m=m; self.P=P
        i,j=m.pair[P]; h=22
        data=[np.array([m.F,h])]
        ints=np.asarray([m.int[i],m.int[j],m.int[2]])
        B=[1/(m.N-3)]*3 if P==3 else [1/(m.N-2)]*2+[0.]
        center=ints.mean(axis=1)
        nodes=np.cos(np.pi*(np.arange(h)+.5)/h)
        T=np.polynomial.chebyshev.chebvander(nodes,h-1)
        Q=np.tile(center,(1+h*3,1))
        for l,(lo,hi) in enumerate(ints):
            Q[1+h*l:1+h*(l+1),l]+=nodes*(hi-lo)/2
        y=x.copy()
        for name in 'rswo': y[m.lin[name]]=0.
        for bank in m.psd:
            for loc,*_ in bank:y[loc]=0.
        m.coordinates=lambda p,a:a.T
        A,_=m.data(P,Q)
        del m.coordinates
        A=-A@y
        for l,(lo,hi) in enumerate(ints):
            coeff=np.linalg.solve(T,A[1+h*l:1+h*(l+1)]-(0 if not l else A[0]))
            data.extend([np.array([lo,hi,B[l]]),coeff])
        for pole,a,b in [(P!=3,0,1),(False,0,2),(False,1,2)]:
            bank=m.psd[int(not pole)]
            data.append(np.array([a,b,len(bank)]))
            for k in [a,b]:
                name=('r' if (i,j)[k]==0 else 'o') if pole else 's' if P==3 or k==2 else 'w'
                data.append(x[m.lin[name]])
            for k,(sl,n,p,q,f) in enumerate(bank):
                V=np.zeros((n,n)); V[p,q]=V[q,p]=x[sl]/f
                base=len(bank)-k
                def lift(h):
                    test=(i,j)[h]==0 if pole else (P!=3 and h!=2)
                    return np.vstack([np.eye(base),np.eye(base)[:n-base]*test])
                U,W=lift(a),lift(b)
                data.append((U.T@V@W).ravel())
                if B[a]: data.append((U.T@V@U).ravel())
                if B[b]: data.append((W.T@V@W).ravel())
        self.par=np.ascontiguousarray(np.concatenate(data),dtype=float)
        self.lo=ints[:,0]; self.hi=ints[:,1]
    def run(self,Y,rounds):
        Y=np.ascontiguousarray(np.arccos(np.clip(Y,-1,1)))
        val=np.empty(len(Y)); mod.minimize_mark(self.par,len(Y),Y,val,rounds)
        return val,np.cos(Y)
    def packed(self,Y):
        u,v,t=Y.T
        R=(Y-self.lo)/(self.hi-self.lo)
        r=np.sqrt(np.maximum(0,(1-u*u)*(1-v*v)))
        R[:,2]=np.divide(t-u*v+r,np.maximum(1e-14,np.minimum(2*r,self.m.b-u*v+r)))
        return R.clip(0,1)
    def triple(self,s):
        return np.array(self.m.coordinates(self.P,s)).T

def screen(m,p,x,a,rng,it=1,final=False):
    ev=Eval(m,p,x)
    size=60000 if final else 6000
    q=rng.uniform(size=(size,3)); edge=rng.uniform(size=q.shape)<.26
    q[edge]=rng.integers(0,2,size=edge.sum())
    Y=ev.triple(q)
    Y=Y[Y[:,2]<=m.b+1e-12]
    V,U=ev.run(Y,0)
    J=V.argsort()[:(2500 if final else 450)]
    Z=np.vstack([Y[J],ev.triple(a),Y[:(1000 if final else 100)]])
    V,U=ev.run(Z,45 if final else 25)
    if p==3: U.sort(axis=1)
    if p in (0,2): U[:,:2].sort(axis=1)
    J=V.argsort()
    _,ii=np.unique(np.round(U[J],5),axis=0,return_index=True)
    J=J[np.sort(ii)[:350]]
    Y,U=V[J],U[J]
    q=ev.packed(U)
    A,b=m.data(p,q); act=b-A@x
    if np.max(abs(act-Y))>1e-6: print('eval difference',p,np.max(abs(act-Y)),flush=True)
    bad=np.flatnonzero(act< -1e-9)
    return min(act.min(),0),q[bad[:160]]
def iterate(path,steps=12,reg=1e-4):
    z=np.load(path)
    N,d,t,b,D,G,F,H,Z,eq,ex,ep=z['args'][:12]
    m=Strong(int(N),int(d),t,b,*map(int,[D,G,F,H,Z,eq,ex,ep]))
    S=[z[f's{p}'] for p in range(4)]
    x=z['x']
    rng=np.random.default_rng(42)
    best=0
    dual=None
    for i in range(steps+1):
        st=time.time()
        ret=[screen(m,p,x,a,rng,i,final=(i==steps)) for p,a in enumerate(S)]
        loss=np.array([v[0] for v in ret])*m.w
        bound=m.coeffs@x+sum(loss)
        print('check',i,'support',[len(a) for a in S], 'loss',np.round(loss,7),'estimate',round(bound,9),'screen',round(time.time()-st,3),flush=True)
        if bound>best or i==steps:
            if bound>best:
                best=bound; name='best-'
            else: name='last-'
            np.savez(name+path,x=x,args=z['args'],loss=loss,**{'s%d'%p:a for p,a in enumerate(S)})
        if i==steps:break
        T=[]
        for p,a in enumerate(S):
            keep=np.ones(len(a),bool)
            if dual is not None and (i%5==0 or len(a)>3500):
                keep=dual[p]>.00002
                keep[:230]=True
                keep[np.argsort(-dual[p])[:[400,650,550,750][p]]]=True
            T.append(np.vstack([a[keep],ret[p][1]]))
        S=T
        x,dual=m.solve(S,reg=reg)
if __name__=='__main__': iterate(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]) if len(sys.argv)>3 else 1e-4)
