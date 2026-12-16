"""Numerical, collocation-only factor and angular proposal; no certificate."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'spectral'))
from improve import *
from scipy.optimize import minimize
from itertools import combinations
def setup(A,B):
    edges=np.where(A[ii,jj])[0]; far=np.where(1-A[ii,jj])[0]
    faces=np.array([(i,j,k) for i,j,k in combinations(range(21),3) if A[i,j] and A[j,k] and A[k,i]])
    assert len(edges)==57 and len(faces)==38
    lut=np.zeros((21,21),dtype=int); lut[ii,jj]=np.arange(210); lut+=lut.T
    i,j,k=faces.T
    idx=np.c_[lut[j,k],lut[k,i],lut[i,j]]
    loc=np.searchsorted(edges,idx)
    sign=np.where(np.arange(38)[:,None]==np.min(np.where(idx[:,:,None]==edges,np.arange(38)[:,None,None],99),axis=(0,1))[loc],1.,-1.)
    orient=np.where(np.roll(faces,-1,axis=1)<np.roll(faces,1,axis=1),1.,-1.)
    h_sign=np.stack((sign,sign*orient,np.ones_like(sign),np.ones_like(sign),orient,sign),axis=-1)
    pairs=np.array([faces[loc==e]for e in range(57)])
    diag=np.searchsorted(far,lut[pairs[:,0],pairs[:,1]])
    assert np.array_equal(far[diag],lut[pairs[:,0],pairs[:,1]])
    lo,hi=B[edges[0]]
    offs=np.cumsum([0]+list(RANKS))[:-1]
    rep=np.repeat(np.arange(6),list(RANKS))
    def calc(y,g=12,m=48,mu=.0001):
        t=np.linspace(lo,hi,g)
        nodes=np.indices((g,g,g)).reshape(3,-1).T
        w,p,q=t[nodes].T
        angular_values=[];values=[]
        for _ in range(3):
            angular_values.append(np.arccos((w-p*q)/np.sqrt((1-p*p)*(1-q*q))))
            a=(q+p)/np.sqrt(2+2*w)
            b=(q-p)/np.sqrt(2-2*w)
            c=np.sqrt(1-a*a-b*b)
            values.extend([a,b,c,a,b,c])
            w,p,q=p,q,w
        phi=np.array(angular_values).T.copy()
        vectors=np.array(values)
        inc=(t[nodes]-.65).copy()
        far_t=np.linspace(*B[far].T,m).T
        far_ch=np.stack([np.sqrt(2-2*far_t),np.sqrt(2+2*far_t)],axis=2)
        far_f=(2-2*far_t)**(-.5)
        far_P=-2*legvander(far_t,6)[...,1:]
        f=(2-2*t)**(-.5);P=-2*legvander(t,6)[:,1:]
        def fun(x,assess=False):
            F=x[:525].reshape(-1,21); L=x[525:546]; U=x[546:603]
            M=x[603:].reshape(57,6)
            norm=np.sqrt((M.reshape(57,2,3)**2).sum(2)+(0 if assess else mu*.03)**2)
            z=np.add.reduceat(F[:,ii]*F[:,jj],offs,axis=0).T
            far_y=far_f+np.einsum('ijk,ik->ij',far_P,z[far])
            np.add.at(far_y,diag,-np.einsum('ijk,ik->ij',far_ch[diag],norm))
            costs=f[None,:]+z[edges]@P.T
            h=.5*sum(costs[loc[:,j,None],nodes[:,j][None,:]] for j in range(3))
            h+=L[faces]@phi.T+(sign*U[loc])@inc.T
            h+=(h_sign*M[loc]).reshape(38,18)@vectors
            base=-167.6416224-(F*F).sum()-2*np.pi*L.sum()
            if assess:return base+far_y.min(1).sum()+h.min(1).sum()
            def soft(y):
                mins=y.min(1)
                z=np.exp(np.maximum((mins[:,None]-y)/mu,-30.))
                nz=z.sum(1)
                return (mins-mu*np.log(nz)).sum(),z/nz[:,None]
            f1,s=soft(far_y)
            f2,w=soft(h)
            dz=np.zeros_like(z)
            dz[far]=np.einsum('ij,ijk->ik',s,far_P)
            for k in range(3):
                wk=w.reshape((-1,g,g,g)).sum(tuple(j for j in (1,2,3) if j!=k+1))
                np.add.at(dz,idx[:,k],.5*(wk@P))
            dL=np.bincount(faces.ravel(),weights=(w@phi).ravel(),minlength=21)-2*np.pi
            dU=np.bincount(loc.ravel(),weights=(sign*(w@inc)).ravel(),minlength=57)
            dM=-M*np.repeat(np.einsum('ij,ijk->ik',s,far_ch)[diag]/norm,3,axis=1)
            np.add.at(dM,loc,h_sign*(w@vectors.T).reshape(38,3,6))
            H=np.zeros((6,21,21)); H[:,ii,jj]=dz.T;H+=H.transpose(0,2,1);H-=2*np.eye(21)
            dF=np.einsum('kij,kj->ki',H[rep],F)
            return -(base+f1+f2),-np.r_[dF.ravel(),dL,dU,dM.ravel()]
        return fun
    return calc
def optimize(A,B,F,it=150):
    calc=setup(A,B)
    x=np.r_[F.ravel(),np.zeros(78+342)]
    scale=np.ones_like(x)
    offs=np.cumsum([0]+list(RANKS))[:-1]
    scale[:525].reshape(-1,21)[offs]=(.025/np.array([.55,.44,.329,.207,.098,.049]))[:,None]
    scale[525:546]=.15; scale[546:603]=.48;scale[603:]=.085
    report=[]
    for g,m,mu,c in [(9,45,.00017,it),(12,60,.000035,it),(16,93,.000012,it),(22,157,.000002,it)]:
        fun=calc(x,g,m,mu)
        def obj(y):
            v,h=fun(y*scale); return v,h*scale
        res=minimize(obj,x/scale,jac=True,method='L-BFGS-B',options=dict(maxiter=c,ftol=1.e-12,maxcor=20))
        x=res.x*scale
        report.append(fun(x,True))
    final=calc(x,49,550)(x,True)
    return x,report,final
def test(row):
    j,r,name,it=row
    A,D=decode(r[None]);G=A[0]
    types=np.where(G[ii,jj],8,(G@G)[ii,jj]).astype('u1')
    B=np.array(lookup(name) if name!='hull' else [(-1.,.583)]*8+[(.299,.792)],float)[types]
    lib=ct.CDLL('./lib21_6_stable.so')
    fast=lib.minimize; fast.restype=ct.c_double;fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    F=np.empty((25,21))
    val=fast(B.ctypes.data,F.ctypes.data,190,260,330,.025,3)
    x,rep,final=optimize(G,B,F,it)
    print('id',j,'before',round(val,5),'trial',np.round(rep,5),'after',round(final,6),flush=True)
    item=dict(g6=r.tobytes().decode('ascii').strip(),x=np.rint(x*(1<<24)).astype(int).tolist())
    Path(f'{name}-{j}.json').write_text(json.dumps(item,separators=(',',':'))+'\n')
if __name__=='__main__':
    import multiprocessing as mp
    name=sys.argv[1]
    r=np.fromfile(sys.argv[2],'u1').reshape(-1,37)
    ids=np.random.default_rng(42).choice(len(r),int(sys.argv[3]),replace=False)
    with mp.Pool(int(sys.argv[4])) as pool:
        pool.map(test,[(j,r[j],name,int(sys.argv[5]))for j in ids])
