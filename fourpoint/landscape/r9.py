# which points limit the margin in a family when the balls about Z and T have radius .6462 (exploration)
import sys; fam=sys.argv[1]; sys.argv=['x',fam,'1','.6462','.6462']
exec(open('r8.py').read().split("GC=np.array")[0])
T_all=[(q,g(T0[list(q)])) for q in T_.values()]; Zall=[(w,g(Z[list(w)])) for w in W]
def runc(cs,bud,seed=1):
    rng=np.random.default_rng(seed); res=[]; t0=time.time(); C2=cons+[dict(type='ineq',fun=lambda c:np.array([((tj(c)[0]-a)**2).sum()-r*r for a,r in cs]),jac=lambda c:np.array([2*(tj(c)[0]-a)@tj(c)[1] for a,r in cs]))]
    while time.time()-t0<bud:
        c0=st[rng.integers(len(st))]+rng.normal(size=39)*rng.uniform(0,.14)*(1/np.sqrt(np.maximum(wh,.06))/2)
        try: r=minimize(lambda c:tuple(100*x for x in EG(c)),c0,jac=True,constraints=C2,method='SLSQP',options=dict(maxiter=200,ftol=1e-9))
        except Exception: continue
        if all(k['fun'](r.x).min()>-1e-5 for k in C2): res.append((EG(r.x)[0],r.x))
    res.sort(key=lambda a:a[0]); return res
cs=[(gZ,.6462)]+[(c[2],.6462) for c in cent if c[0]=='T']; r=runc(cs,40); seen=[]
for e,c in r:
    if any(abs(e-a)<2e-5 for a in seen): continue
    seen.append(e); X=chart(c)[0]; t=g(X); d1=sorted((np.linalg.norm(t-b),'T') for a,b in T_all)[:2]; d2=sorted((np.linalg.norm(t-b),'Z') for a,b in Zall)[:3]; act_=[(int(I[k]),int(J[k])) for k in range(210) if (t[k]<l[k]+1e-4 and l[k]>-.99) or t[k]>h[k]-1e-4]
    print(fam,'E %.5f'%e,'y',np.round(c[:3],3),'stiff %.3f'%np.linalg.norm(c[3:]),'T',[round(float(v),2) for v,_ in d1],'Z',[round(float(v),2) for v,_ in d2],'bounds',act_[:6],flush=True)
    if len(seen)>=4: break
