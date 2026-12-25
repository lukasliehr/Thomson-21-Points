"""Bordered root blocks: stationarity in the labelled three-point SDP with rigorous-type error terms (numerical proposals only).

At a critical configuration F_i = sum_j f'(t_ij) y_j = 0, y_j = x_j - t_ij x_i.  With p_e ~ f' on the box of the pair e put
P_i = sum_j p_ij(t_ij) y_j = -sum_j (f'-p)(t_ij) y_j,   |P_i|^2 <= sum_j psi_ij(t_ij),  psi_ij = (f'-p)^2 (1-t^2)/a_ij, sum_j a_ij = 1.
The block (y_k T_h(s_ik), h<=H ; P_i) is PSD; its last diagonal entry is replaced by the one-variable polynomials psibar >= psi.
"""
import numpy as np, scipy.sparse as sp
from collections import defaultdict
from scipy.optimize import linprog
CH=np.polynomial.chebyshev
fp=lambda t:(2-2*t)**-1.5
pr=lambda a,b:(min(a,b),max(a,b))
def fitpair(lo,hi,c,sd,d,dpsi,floor=.02):
    """polynomial p of degree d for f', polynomial psibar of degree dpsi with psibar >= (f'-p)^2(1-t^2) on [lo,hi]; both in T_n(s)"""
    mid,rad=(lo+hi)/2,(hi-lo)/2; s=np.cos(np.linspace(0,np.pi,241)); t=mid+rad*s
    w=np.exp(-(t-c)**2/(2*sd*sd)); w=w/w.sum()+floor/len(s); w/=w.sum()
    V=CH.chebvander(s,d); y=fp(t); sw=np.sqrt(w*(1-t*t))
    p=np.linalg.lstsq(V*sw[:,None],y*sw,rcond=1e-13)[0]
    e2=(y-V@p)**2*(1-t*t); sc=max(e2.max(),1e-30); W=CH.chebvander(s,dpsi)
    r=linprog(w@W,A_ub=-W,b_ub=-(e2/sc)*1.002-1e-7,bounds=[(None,None)]*(dpsi+1),method='highs')
    assert r.status==0,r.message
    q=r.x*sc
    return p,q,float(w@W@q),float(np.sqrt(e2.max()))
def fits(m,c,sd,d,dpsi):
    from config import pairs
    return {e:fitpair(*m.bounds[e],c[k],max(sd[k],.004),d,dpsi) for k,e in enumerate(pairs)}
def border(f,m,G,opt,c,sd):
    """append one bordered block per root orbit; returns information for the export"""
    from config import pairs
    D=m.D; H=opt.get('H',1); d=opt.get('d') or D-2-H; dpsi=opt.get('dpsi') or D
    F=fits(m,c,sd,d,dpsi); idx={t:ids for kind,t,ids in f.full.local if kind=='gram'}
    mixed=[e for e in m.exps if sum(v>0 for v in e)>1]; pos={e:i for i,e in enumerate(mixed)}
    n=f.n; info=[]; base=len(f.b); newA=[f.A]; newb=[f.b]; need=set(); start=base
    for b,ix in [x for x in f.blocks if x[0]['kind']=='root' and x[0]['k']==1]:
        i=b['root']; feats=b['feats']; S=[q for q,(j,h) in enumerate(feats) if h<=H]; nS=len(S)
        others=[j for j in range(21) if j!=i]
        rm=np.array([np.sqrt(max(F[pr(i,j)][2],1e-16)) for j in others]); a=(rm+.02*rm.mean()); a/=a.sum(); a=dict(zip(others,a))
        eps2=sum(F[pr(i,j)][2]/a[j] for j in others); scP=.3/np.sqrt(eps2)
        # copy of the old rows
        off=ix.start; q,p=np.tril_indices(nS); S_=np.array(S); old=off+S_[q]*(S_[q]+1)//2+S_[p]
        A1=f.A[old]; b1=f.b[old]
        ri=[];ci=[];da=[];rhs=np.zeros(nS+1)
        def put(r,v,w): ri.append(r);ci.append(v);da.append(w);need.add(v)
        for r,qf in enumerate(S):
            k,h=feats[qf]; eik=pr(i,k); lk,hk=m.bounds[eik]; mk,rk=(lk+hk)/2,(hk-lk)/2; sc=np.sqrt(2)*scP/m.fscale(i,k,1)
            # j=k: p(s)(1-t^2)T_h(s)
            pp=CH.chebmul(CH.chebmul(F[eik][0],CH.chebsub([1.],CH.chebmul([mk,rk],[mk,rk]))),np.eye(h+1)[h])
            assert len(pp)-1<=2*m.Dm+1
            rhs[r]+=sc*pp[0]
            for z in range(1,len(pp)):
                if pp[z]: put(r,f.rev[f.full.eid[eik]+z-1],sc*pp[z])
            for j in others:
                if j==k: continue
                eij,ejk=pr(i,j),pr(j,k); pj=F[eij][0]; lo,hi=m.bounds[ejk]; mj,rj=(lo+hi)/2,(hi-lo)/2; l,hh=m.bounds[eij]; mi,rr=(l+hh)/2,(hh-l)/2
                t=tuple(sorted((i,j,k))); prs=[(t[0],t[1]),(t[0],t[2]),(t[1],t[2])]; P=[prs.index(eij),prs.index(eik),prs.index(ejk)]
                pt=CH.chebmul(pj,[mi,rr]); gt=CH.chebmul(np.eye(h+1)[h],[mk,rk]); T=defaultdict(float)
                for z in range(len(pj)): T[z,h,0]+=pj[z]*mj; T[z,h,1]+=pj[z]*rj
                for z in range(len(pt)):
                    for y in range(len(gt)):
                        if gt[y]: T[z,y,0]-=pt[z]*gt[y]
                for (x0,x1,x2),v in T.items():
                    if v==0: continue
                    ex=[0,0,0]; ex[P[0]]=x0; ex[P[1]]=x1; ex[P[2]]=x2; ex=tuple(ex); nz=[u for u in range(3) if ex[u]]
                    if not nz: rhs[r]+=sc*v
                    elif len(nz)==1: put(r,f.rev[f.full.eid[prs[nz[0]]]+ex[nz[0]]-1],sc*v)
                    else: put(r,f.rev[idx[t][pos[ex]]],sc*v)
        for j in others:
            qj=F[pr(i,j)][1]*(scP**2/a[j]); rhs[nS]+=qj[0]
            for z in range(1,len(qj)): put(nS,f.rev[f.full.eid[pr(i,j)]+z-1],qj[z])
        A2=sp.csr_matrix((da,(ri,ci)),shape=(nS+1,n)); newA+=[A1,A2]; newb+=[b1,rhs]
        u=nS+1; ln=u*(u+1)//2; info.append(dict(root=i,S=S,a=a,scP=scP,start=start,n=u,eps=np.sqrt(eps2),sup=sum(F[pr(i,j)][3] for j in others)))
        f.ps.append((u,slice(start,start+ln))); f.nu+=u
        ids=(start+np.arange(ln))[None,:]; f.groups[u]=np.vstack([f.groups[u],ids]) if u in f.groups else ids
        start+=ln
    f.core=np.unique(np.r_[f.core,np.array(sorted(need))]); f.coreid=np.full(n,-1,dtype=int); f.coreid[f.core]=np.arange(len(f.core))
    f.A=sp.vstack(newA,format='csr'); f.A.sum_duplicates(); f.A.eliminate_zeros(); f.A.sort_indices(); f.b=np.concatenate(newb); assert start==len(f.b)
    f.border=(info,F)
    return info,F
