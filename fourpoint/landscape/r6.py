# tuned weights: soft form >= diag(a1,a2,a2), transverse >= theta, soft <= 1 ; then Q_w along the valley floor, and extents of {Q_w<=q0} (exploration)
from v2 import *
from scipy.optimize import linprog
import json
L=np.zeros((210,63))
for k,(i,j) in enumerate(zip(I,J)): L[k,3*i:3*i+3]=Z[j]; L[k,3*j:3*j+3]=Z[i]
A=L@B; orbs=[]; seen=set()
for k in range(210):
    o=sorted({slot[tuple(sorted((int(p[I[k]]),int(p[J[k]]))))] for p in perms})
    if o[0] not in seen: seen.add(o[0]); orbs.append(o)
M=np.array([A[o].T@A[o] for o in orbs]); n_=len(orbs)
def tune(a1,a2,cap=80.):
    Atr=[np.eye(39)[k] for k in range(3,39)]
    for it in range(300):
        # soft block is diagonal by symmetry; require soft(e1)=a1.. exact values, and F - diag(soft*(1-eps)) - theta on the transverse part through cutting planes on the transverse block
        rows=[np.r_[[-(v@m@v) for m in M],1.] for v in Atr]; b=[0.]*len(Atr); Ae=[np.r_[[m[0,0] for m in M],0.],np.r_[[m[1,1] for m in M],0.]]; be=[a1,a2]
        r=linprog(np.r_[np.zeros(n_),-1.],A_ub=np.array(rows),b_ub=b,A_eq=np.array(Ae),b_eq=be,bounds=[(0,cap)]*n_+[(None,None)],method='highs')
        if r.status: return None
        w=r.x[:n_]; F=np.einsum('o,oij->ij',w,M); eb,Vb=np.linalg.eigh(F[3:,3:])
        if eb[0]>r.x[-1]-1e-6: break
        Atr+=[np.r_[np.zeros(3),Vb[:,k]] for k in range(3)]
    return w,eb[0],F
if __name__=='__main__':
    K=np.load('floor.npz')['K']; out={}
    for a1,a2 in ((1,.4),(1,.6),(1,.8),(1,1),(.8,1)):
        r=tune(a1,a2)
        if r is None: print(a1,a2,'infeasible'); continue
        w,th,F=r; W=np.zeros(210)
        for o,v in zip(orbs,w): W[o]=v
        Qw=lambda X:(W*((X@X.T)[I,J]-gZ)**2).sum(); s=[]
        for nm,dr in (('e1',(1,0,0)),('e2',(0,1,0)),('e23',(0,.7071,.7071)),('e12',(.7071,.7071,0)),('T',(-.59,.807,-.08))):
            q=[]
            for rad in (.2,.26,.3,.35): y=np.array(dr)*rad; e,v=floor(y,(mono(y)@K)[0]); q.append('%.2f:Q%.3f/E%.4f'%(rad,Qw(chart(np.r_[y,v])[0]),e))
            s.append(nm+' '+' '.join(q))
        out['%g,%g'%(a1,a2)]=[float(v) for v in W]; print('soft',a1,a2,'theta %.3f'%th,'max weight %.1f'%w.max(),'| '.join(s),flush=True)
    json.dump(out,open('weights.json','w'))
