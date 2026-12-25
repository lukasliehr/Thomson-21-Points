"""pseudo.py RUN : what the pseudo-solution of a run looks like: pairs with the largest spread, their atoms (Gauss nodes of the moment sequence), distances to the balls"""
from fam import *
name=sys.argv[1]; s=json.loads(Path(name+'.spec').read_text()); m=make(s); x=np.load(name+'x.npy'); val=lambda r:sum(c*(1. if v is None else x[v]) for v,c in r.items()); out=[]
for k in sorted(set(m.orb.tolist())):
    l,u=m.st[k][0]; mu=np.array([val(m.M[k,0,0,a]) for a in range(13)]); H=lambda q:np.array([[ (mu[abs(i-j)]+mu[i+j])/2 for j in range(q)] for i in range(q)])
    t=lambda z:(l+u)/2+(u-l)/2*z
    mean=t(mu[1]); var=((mu[2]+1)/2-mu[1]**2)*((u-l)/2)**2
    # 3-point Gauss rule: nodes are the eigenvalues of the multiplication operator in the orthonormal polynomials of degree < q
    q=4; G=H(q); w,V=np.linalg.eigh(G)
    X=np.array([[ (mu[abs(abs(i-1)-j)]+mu[abs(i-1)+j]+mu[abs(i+1-j)]+mu[i+1+j])/4 for j in range(q)] for i in range(q)])
    try:
        L=np.linalg.cholesky(G+1e-13*np.eye(q)); Li=np.linalg.inv(L); e,U_=np.linalg.eigh(Li@((X+X.T)/2)@Li.T); wt=(L[0,0]*U_[0])**2; atoms=[(round(float(t(a)),3),round(float(b),2)) for a,b in zip(e,wt) if b>.01]
    except np.linalg.LinAlgError: atoms=[]
    out.append((float(np.sqrt(max(var,0))),k,mean,atoms,l,u))
out.sort(reverse=True); print('sum of variances over all pairs %.4f'%sum(o[0]**2*(m.orb==o[1]).sum() for o in out))
for sd,k,mean,atoms,l,u in out[:26]: print('pair %d-%d (orbit %d) spread %.3f mean %.3f box [%.3f, %.3f] atoms %s'%(I[k],J[k],(m.orb==k).sum(),sd,mean,l,u,atoms))
z=np.load(name+'.npy'); print('balls',[(c['name'],'multiplier %.4f'%z[c['off']]) for c in m.cons if z[c['off']]>1e-5])
for e in ('1,5','0,2','6,7','6,20','7,16','16,20','8,17','10,17','11,17','17,19','1,14','5,12','0,15','2,13'):
    k=int(m.orb[key(e)]); o=[q for q in out if q[1]==k][0]; print(e,'mean %.3f spread %.3f'%(o[2],o[0]),o[3])
