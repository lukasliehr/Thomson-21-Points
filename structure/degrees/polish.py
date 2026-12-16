"""Numerical proposal only. Keep the positive kernels fixed while refitting shares."""
from search import Strong,np,time,sys
from refine import screen
from scipy.optimize import linprog

def polish(path,name,steps):
    data=np.load(path)
    cfg=data['args'][:12].tolist()
    cfg=[v if i in (2,3) else int(v) for i,v in enumerate(cfg)]
    m=Strong(*cfg)
    x=data['x'].copy()
    S=[m.initial(p,700 if p==3 else 400) for p in range(4)]
    rng=np.random.default_rng(746)
    best=0
    start=time.time()
    for it in range(steps+1):
        ret=[screen(m,p,x,a,rng,it,final=(it==steps or it%4==3)) for p,a in enumerate(S)]
        loss=np.array([v[0] for v in ret])*m.w
        bound=m.w@x[:4]+sum(loss)
        print(it,len(np.vstack(S)),round(time.time()-start,2),'raw',round(m.w@x[:4],8),'corrected',round(bound,8),loss,flush=True)
        if bound>best:
            best=bound; np.savez(name+'.npz',x=x,args=np.array(cfg),loss=loss)
        if bound>167.645 and max(-loss)<.00001:break
        S=[np.vstack([a,v[1]]) for a,v in zip(S,ret)]
        mats=[m.data(p,a) for p,a in enumerate(S)]
        A=np.vstack([v[0] for v in mats]); b=np.hstack([v[1] for v in mats])
        rhs=b-A@x
        sol=linprog(-m.coeffs[:m.L],A[:,:m.L],rhs,method='highs-ds',bounds=(-.0001,.0001),options={'threads':1,'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
        if not sol.success:raise RuntimeError(sol.message)
        x[:m.L]+=sol.x
if __name__=='__main__': polish(sys.argv[1],sys.argv[2],int(sys.argv[3]))
