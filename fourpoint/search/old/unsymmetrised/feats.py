"""feature spaces from the symmetric solver's certificates (needs the old model code)"""
import sys,os
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent.parent/'sdp/entry/search'))
from cell import *
import lean as L
def symfeat(name,ranks,capsv=None,power=.5,tail=True):
    """top eigenvectors of the dual rooted matrices of a saved symmetric run, transported to all roots"""
    import cell as _c
    cfg=json.loads(Path(name+'.json').read_text()); compact_classes(); _c.CEN=g(Z)
    if capsv: caps(*capsv)
    _,m=make('case',cfg['D'],cfg); f=Reduced(m,perm8); zz=np.load(name+'.npy'); D=cfg['D']; d=D//2
    lo=np.array([m.bounds[e][0] for e in pairs]); hi=np.array([m.bounds[e][1] for e in pairs]); V=[[None]*(d+1) for _ in range(21)]; Vg=[None]*21; W=[[None]*(d+1) for _ in range(21)]; Wg=[None]*21
    for b,ix in f.blocks:
        if b['kind']!='root': continue
        r,k=b['root'],b['k']; w,Q=np.linalg.eigh(mat(zz[ix],b['n'])); w=np.maximum(w[::-1],0); Q=Q[:,::-1]; q=min(ranks[k],int((w>1e-7*w[0]).sum())); A=Q[:,:q]*w[:q]**power
        nn=L.nk_(D,k); q2=len(w)-q; A2=Q[:,q:]*w[q:]**.5
        def fill(A,q):
            arr=np.zeros((21,nn,q)); gg=np.zeros(q)
            for a,(j,h) in enumerate(b['feats']):
                if j=='g': gg=A[a].copy(); continue
                arr[j,h-(1 if k==0 else 0)]=A[a]/m.fscale(r,j,k)
            return arr,gg
        arr,gg=fill(A,q); arr2,gg2=fill(A2,q2)
        seen=set()
        for p in perm8:
            i=p[r]
            if i in seen: continue
            seen.add(i); B=np.zeros_like(arr)
            for j in range(21): B[p[j]]=arr[j]
            B2=np.zeros_like(arr2)
            for j in range(21): B2[p[j]]=arr2[j]
            V[i][k]=B; W[i][k]=B2
            if k==0: Vg[i]=gg.copy(); Wg[i]=gg2.copy()
    return L.Feat(D,lo,hi,V,Vg,[L.Feat(D,lo,hi,W,Wg)] if tail else [])
if __name__=='__main__':
    name,out,rk=sys.argv[1],sys.argv[2],[int(v) for v in sys.argv[3].split(',')]; cp_=[int(v) for v in sys.argv[4].split(',')] if len(sys.argv)>4 else None
    F=symfeat(name,rk,cp_); pickle.dump(F,open(out,'wb')); print('ranks',[[F.V[r][k].shape[2] for k in range(F.D//2+1)] for r in (0,3,6,8,12,17)])
