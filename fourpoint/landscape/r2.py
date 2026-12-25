# per row: minimum of E-E* outside the certified ball about Z (delta>=.6462), and outside balls about Z and all T copies (exploration)
from w5 import *
import json
B0='/home/lukas/thomson21-bend-check.VVGg6nCz/Thomson21-bend'
c=json.load(open(B0+'/joint/chart.json')); live=json.load(open(B0+'/bend/live.json'))['surviving_indices']; seen={}
for d in c['domains']:
    if d['index'] in live[str(d['case'])]:
        v=np.array(d['intervals'],float)/1e6; seen.setdefault(d['contacts'],[]).append((d['case'],d['index'],v))
part,parts=map(int,sys.argv[1].split('/')); keys=sorted(seen); gT=[ (X@X.T)[I,J] for X in cp['T'][:4]]
def run2(l,h,rz,rt,bud,seed=0):
    rng=np.random.default_rng(seed); act=np.where((l>-.99)|(h<.7))[0]; res=[]; t0=time.time(); st=[np.zeros(39)]+Ts+[z*.6 for z in Zs]
    cons=[dict(type='ineq',fun=lambda c:(tj(c)[0]-l)[act],jac=lambda c:tj(c)[1][act]),dict(type='ineq',fun=lambda c:(h-tj(c)[0])[act],jac=lambda c:-tj(c)[1][act]),dict(type='ineq',fun=lambda c:np.array([((tj(c)[0]-gZ)**2).sum()-rz**2]),jac=lambda c:(2*(tj(c)[0]-gZ)@tj(c)[1])[None])]
    if rt: cons.append(dict(type='ineq',fun=lambda c:np.array([((tj(c)[0]-g)**2).sum()-rt**2 for g in gT]),jac=lambda c:np.array([2*(tj(c)[0]-g)@tj(c)[1] for g in gT])))
    while time.time()-t0<bud:
        c0=st[rng.integers(len(st))]+rng.normal(size=39)*rng.uniform(0,.14)*(1/np.sqrt(np.maximum(wh,.06))/2)
        try: r=minimize(lambda c:tuple(100*x for x in EG(c)),c0,jac=True,constraints=cons,method='SLSQP',options=dict(maxiter=200,ftol=1e-9))
        except Exception: continue
        t=tj(r.x)[0]
        if (t>l-1e-5).all() and (t<h+1e-5).all() and all(k['fun'](r.x).min()>-1e-5 for k in cons): res.append((EG(r.x)[0],r.x))
    res.sort(key=lambda a:a[0]); return res
if __name__=='__main__':
    mine=keys[part::parts]
    for k in mine:
        l=np.maximum(np.min([v[:,0] for _,_,v in seen[k]],0),lo); h=np.minimum(np.max([v[:,1] for _,_,v in seen[k]],0),hi); out=[]
        for rz,rt in ((.6462,0),(.6462,.3962),(.92,.6462)):
            r=run2(l,h,rz,rt,52/len(mine)/3); out.append('Z>=%.2f T>=%.2f: %s'%(rz,rt,'%.5f (|y| %.2f)'%(r[0][0],np.linalg.norm(r[0][1][:3])) if r else 'none'))
        print(k,[(a,b) for a,b,_ in seen[k]][:2],' | '.join(out),flush=True)
