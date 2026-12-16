"""Numerical, collocation-only factor and angular proposal; no certificate."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'spectral'))
from improve import *
from scipy.optimize import minimize
from itertools import combinations
RANKS=[9,6,6,5,4,4,3,3,2,2]
k=10;fend=sum(RANKS)*21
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
    rep=np.repeat(np.arange(10),list(RANKS))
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
        far_P=-2*legvander(far_t,10)[...,1:]
        f=(2-2*t)**(-.5);P=-2*legvander(t,10)[:,1:]
        def fun(x,assess=False):
            F=x[:fend].reshape(-1,21); L=x[fend:fend+21]; U=x[fend+21:fend+78]
            M=x[fend+78:].reshape(57,6)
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
            H=np.zeros((10,21,21)); H[:,ii,jj]=dz.T;H+=H.transpose(0,2,1);H-=2*np.eye(21)
            dF=np.einsum('kij,kj->ki',H[rep],F)
            return -(base+f1+f2),-np.r_[dF.ravel(),dL,dU,dM.ravel()]
        return fun
    return calc
def optimize(A,B,F,it=150):
    calc=setup(A,B)
    x=F.copy()
    scale=np.ones_like(x)
    offs=np.cumsum([0]+list(RANKS))[:-1]
    scale[:fend].reshape(-1,21)[offs]=(.025/np.array([.55,.44,.329,.207,.098,.049,.045,.045,.045,.045]))[:,None]
    scale[fend:fend+21]=.15; scale[fend+21:fend+78]=.48;scale[fend+78:]=.19
    report=[]
    for g,m,mu,c in [(11,66,.000075,it),(16,120,.000019,it),(22,165,.000003,it)]:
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
    y=json.loads(Path(f'gap44-{j}.json').read_text())
    assert y['g6'].encode('ascii')+b'\n'==r.tobytes()
    old=np.array(y['x'])/(1<<24)
    F=np.random.default_rng(j).normal(size=(sum(RANKS),21))*.001
    k=h=0
    for a,b in zip([9,3,4,3,2,4],RANKS):
        F[k:k+a]=old[:525].reshape(-1,21)[h:h+a]
        h+=a;k+=b
    x,rep,final=optimize(G,B,np.r_[F.ravel(),old[525:]],it)
    print('id',j,'trial',np.round(rep,5),'after',round(final,6),flush=True)
    item=dict(g6=y['g6'],x=np.rint(x*(1<<24)).astype(int).tolist())
    Path(f'd10-{j}.json').write_text(json.dumps(item,separators=(',',':'))+'\n')
if __name__=='__main__':
    import multiprocessing as mp
    r=np.fromfile('../spectral/recorded-refined-left.g6','u1').reshape(-1,37)
    left=Path('left.g6').read_bytes().splitlines(keepends=True)
    ids=[j for j in range(len(r)) if r[j].tobytes() in left]
    with mp.Pool(6) as pool:
        pool.map(test,[(j,r[j],'gap44',440)for j in reversed(ids)])
