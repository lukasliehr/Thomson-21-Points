# weights on pair orbits that separate transverse displacements from the three soft modes at Z (exploration): max theta with
#   L'WL >= theta on the transverse modes and <= 1 on the soft modes
from v2 import *
from scipy.optimize import linprog
L=np.zeros((210,63))
for k,(i,j) in enumerate(zip(I,J)): L[k,3*i:3*i+3]=Z[j]; L[k,3*j:3*j+3]=Z[i]
print('B',B.shape); A=L@B      # 39 modes of the Hessian at Z, orthonormal
orbs=[]; seen=set()
for k in range(210):
    o=sorted({im(k,p) if False else slot[tuple(sorted((int(p[I[k]]),int(p[J[k]]))))] for p in perms})
    if o[0] not in seen: seen.add(o[0]); orbs.append(o)
M=np.array([A[o].T@A[o] for o in orbs]); n_=len(orbs); print('orbits',n_,'eigenvalues of unweighted form on soft/transverse',np.linalg.eigvalsh(M.sum(0)[:3,:3]).round(2),np.linalg.eigvalsh(M.sum(0)[3:,3:]).round(2)[[0,-1]])
# cutting planes
Asoft=[np.eye(3)[k] for k in range(3)]; Atr=[np.eye(36)[k] for k in range(36)]
for it in range(200):
    c=np.r_[np.zeros(n_),-1.]; rows=[np.r_[[-(np.r_[np.zeros(3),v]@m@np.r_[np.zeros(3),v]) for m in M],1.] for v in Atr]+[np.r_[[np.r_[v,np.zeros(36)]@m@np.r_[v,np.zeros(36)] for m in M],0.] for v in Asoft]; b=[0.]*len(Atr)+[1.]*len(Asoft)
    r=linprog(c,A_ub=np.array(rows),b_ub=b,bounds=[(0,None)]*n_+[(None,None)],method='highs'); w=r.x[:n_]; F=np.einsum('o,oij->ij',w,M); ea,Va=np.linalg.eigh(F[:3,:3]); eb,Vb=np.linalg.eigh(F[3:,3:])
    if ea[-1]<1+1e-6 and eb[0]>r.x[-1]-1e-6: break
    Asoft.append(Va[:,-1]); Atr+= [Vb[:,k] for k in range(3)]
print('theta',r.x[-1],'after',it,'true soft max %.4f transverse min %.4f'%(ea[-1],eb[0])); print('weights',[(('%d-%d'%(I[o[0]],J[o[0]])),round(float(gZ[o[0]]),2),round(float(v),3)) for o,v in zip(orbs,w) if v>1e-6])
print('full form eigenvalues',np.linalg.eigvalsh(F).round(2)[:6],'ratio for unweighted %.2f'%(np.linalg.eigvalsh(M.sum(0)[3:,3:])[0]/np.linalg.eigvalsh(M.sum(0)[:3,:3])[-1]))
