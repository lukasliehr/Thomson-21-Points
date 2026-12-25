# landscape under the three-point normalisation t(0,15)>=t(0,2) and its images (exploration)
from v2 import *
import pickle
cp=pickle.load(open('copies.pkl','rb')); g=lambda X:(X@X.T)[I,J]
sig=[0,4,15,8,1,18,13,19,3,10,9,20,14,6,12,2,17,16,5,7,11]
print('sigma involution',all(sig[sig[i]]==i for i in range(21)))
C_=[k for k in range(210) if gZ[k]>.55]; im2=lambda k:slot[tuple(sorted((sig[I[k]],sig[J[k]])))]
print('leaving',[(int(I[k]),int(J[k])) for k in C_ if im2(k) not in C_],'entering',[(int(I[im2(k)]),int(J[im2(k)])) for k in C_ if im2(k) not in C_])
norm=sorted({(im((0,15),p),im((0,2),p)) for p in perms}); print('normalisation pairs',[((int(I[a]),int(J[a])),(int(I[b]),int(J[b]))) for a,b in norm])
for nm,X in [('Z',Z),('P',P),('T0',cp['T'][0])]+[("Z'",[X for X in cp['Z'] if dist(X,Z)>.1][0])]: t=g(X); print(nm,'t(0,15) %.3f t(0,2) %.3f t(6,7) %.3f t(6,20) %.3f t(11,13) %.3f t(13,19) %.3f'%tuple(t[slot[e]] for e in ((0,15),(0,2),(6,7),(6,20),(11,13),(13,19))),'E-E0 %.5f'%(E(X)-E0))
def mini(cons_fun,bud,starts,seed=0,box=(lo,hi)):
    rng=np.random.default_rng(seed); l,h=box; act=np.where((l>-.99)|(h<.7))[0]; res=[]; t0=time.time()
    cons=[dict(type='ineq',fun=lambda c:(tj(c)[0]-l)[act],jac=lambda c:tj(c)[1][act]),dict(type='ineq',fun=lambda c:(h-tj(c)[0])[act],jac=lambda c:-tj(c)[1][act])]
    if cons_fun is not None: cons.append(dict(type='ineq',fun=lambda c:cons_fun@tj(c)[0],jac=lambda c:cons_fun@tj(c)[1]))
    while time.time()-t0<bud:
        c0=starts[rng.integers(len(starts))]+rng.normal(size=39)*rng.uniform(0,.06)
        try: r=minimize(lambda c:tuple(100*x for x in EG(c)),c0,jac=True,constraints=cons,method='SLSQP',options=dict(maxiter=150,ftol=1e-9))
        except Exception: continue
        t=tj(r.x)[0]
        if (t>l-1e-5).all() and (t<h+1e-5).all() and (cons_fun is None or (cons_fun@t>-1e-5).all()): res.append((EG(r.x)[0],r.x))
    res.sort(key=lambda a:a[0]); return res
if __name__=='__main__':
    Zp=[coords(X) for X in cp['Z'] if dist(X,Z)>.1]; Ts=[coords(X) for X in cp['T'][:4]]; which=sys.argv[1]
    N=np.zeros((len(norm),210))
    for r,(a,b) in enumerate(norm): N[r,a]=1; N[r,b]=-1
    if which=='nowall': r=mini(None,40,Zp); print('box D without relabelling reduction near Z\': min E-E* %.6f'%r[0][0],'|y| %.3f'%np.linalg.norm(r[0][1][:3]))
    if which=='L1':   # t(0,2)>=t(0,15), t(6,7)<=.44
        l,h=lo.copy(),hi.copy(); h[slot[6,7]]=.44; A=np.zeros((1,210)); A[0,slot[0,2]]=1; A[0,slot[0,15]]=-1; r=mini(A,40,Zp+Ts,box=(l,h)); t=tj(r[0][1])[0]; print('leftover cell t02>=t0,15, t67<=.44: min E-E* %.6f'%r[0][0],'runs',len(r),'t(0,15) %.3f t(6,20) %.3f'%(t[slot[0,15]],t[slot[6,20]]),'levels',sorted({round(a[0],4) for a in r})[:5])
    if which=='M':   # normalised box: minimum with broken spokes
        for e,th in (((8,14),.52),((3,12),.56),((0,15),.46),((6,15),.52)):
            l,h=lo.copy(),hi.copy(); h[slot[e]]=th; r=mini(N,12,[np.zeros(39)]+Ts,box=(l,h)); print('normalised box,',e,'<=',th,'min E-E* %.5f'%r[0][0] if r else 'none',flush=True)
