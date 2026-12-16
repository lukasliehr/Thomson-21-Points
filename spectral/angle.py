"""Exploratory collocation of triangle angle identities, numerical only."""
from improve import *
from scipy.optimize import linprog
from itertools import combinations
def angular(A,Z,intervals,g=26,it=35,split=False):
    edges=np.where(A[ii,jj])[0]
    faces=np.array([(i,j,k) for i,j,k in combinations(range(21),3) if A[i,j] and A[j,k] and A[k,i]])
    assert len(edges)==57 and len(faces)==38
    lut=np.zeros((21,21),dtype=int); lut[ii,jj]=np.arange(210); lut+=lut.T
    i,j,k=faces.T
    idx=np.c_[lut[j,k],lut[k,i],lut[i,j]]
    signs=np.where(np.arange(38)[:,None]==np.min(np.where(idx[:,:,None]==edges,np.arange(38)[:,None,None],99),axis=(0,1))[np.searchsorted(edges,idx)],1.,-1.)
    lo,hi=intervals[edges[0]]
    t=np.linspace(lo,hi,g)
    nodes=np.indices((g,g,g)).reshape(3,-1).T
    w,p,q=t[nodes].T
    angular_values=[]
    for _ in range(3):
        angular_values.append(np.arccos((w-p*q)/np.sqrt((1-p*p)*(1-q*q))))
        w,p,q=p,q,w
    phi=np.array(angular_values).T.copy()
    f=(2-2*t)**(-.5)
    z=Z[:,ii,jj].T
    cost=f[None,:]-2*z@legvander(t,len(Z))[:,1:].T
    base=.5*sum(cost[idx[:,j,None],nodes[:,j][None,:]] for j in range(3))
    mins=base.min(1)
    base-=mins[:,None]
    nvar=38+21+57*split
    x=np.zeros(nvar); obj=np.r_[-np.ones(38),np.full(21,2*np.pi),np.zeros(57*split)]
    D=np.arange(38); E=np.searchsorted(edges,idx)
    cuts=set(); rows=[]; rhs=[]
    best=0
    for it0 in range(it):
        val=base+x[38+faces]@phi.T
        if split:val+=(signs*x[59+E])@(t[nodes].T-.65)
        opt=val.argmin(1)
        vals=val[D,opt]
        score=vals.sum()-2*np.pi*x[38:59].sum()
        best=max(best,score)
        if it0>0 and -res.fun-score<1e-5:break
        for d in D:
            u=opt[d]
            if (d,u) in cuts:continue
            cuts.add((d,u))
            row=np.zeros(nvar)
            row[d]=1; row[38+faces[d]]=-phi[u]
            if split:row[59+E[d]]=-signs[d]*(t[nodes[u]]-.65)
            rows.append(row); rhs.append(base[d,u])
        res=linprog(obj,A_ub=np.asarray(rows),b_ub=np.asarray(rhs),bounds=[(None,None)]*38+[(-.08,.08)]*(nvar-38),method='highs',options={'threads':1})
        assert res.success
        x=res.x
    return best,-res.fun
if __name__=='__main__':
    r=np.fromfile(sys.argv[1],'u1').reshape(-1,37)
    name=sys.argv[2]; num=int(sys.argv[3])
    r=r[np.random.default_rng(42).choice(len(r),num,replace=False)]
    AA,D,vals,ZZ,grids=trial_data(name,r)
    for A,Z,margin,B in zip(AA,ZZ.transpose(1,0,2,3),vals,grids):
        if margin>0:continue
        sigma=[]
        for split in [False,True]:
            gain,ub=angular(A,Z,B,g=20,it=25,split=split)
            sigma.extend([gain,ub])
        print('margin',round(margin,5),'gains',np.round(sigma,5),flush=True)
