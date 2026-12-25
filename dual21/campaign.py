"""Numerical search for binary subdivisions. Verification always requires replay."""
from tree import *
sys.path.insert(0,str(common/'search'))
import testfit as fit
from grow import template
import multiprocessing as mp,os,time
def from_steps(j):
    return load_box(j)
def propose(t):
    j,s=t
    d,b=from_steps(j)
    z=start_box(d,b,s)
    out=base/'campaign'/str(j)
    out.mkdir(parents=True,exist_ok=True)
    tag=token(s)
    fn=out/f'{tag}.json'
    if fn.exists():return
    inp=common/f'build/top{j}.npy'
    if not inp.exists():inp=common/f'build/seed{j}.npy'
    y=np.load(inp)
    if z is not None and j in (20,21):y,_=fit.optimize(j,y,z,(0,420,460,0,0))
    start=time.process_time()
    count=0;ctr=0;left=0
    cen=template(j)
    def walk(b,y,path=''):
        nonlocal count,ctr,left
        if b is None:return []
        low=None;best=-1.e8
        level=len(path)
        # Refit on this child, then if helpful improve the radial prices.
        for r,sch in enumerate([(0,260,350,120,0),(0,0,800,540,160)]):
            u,v=fit.optimize(j,y,b,sch)
            if v[0]<(-.00175 if r==0 else -.0015):
                if v[0]>best:low=u;best=v[0]
                break
            cap=140 if v[0]<.006 else 0
            x=fit.vector(u)
            val=d.score(b,x,cap)
            if val>0:
                count+=1
                print(j,tag,path or '.',round(val/2**52,6),'done',count,round(time.process_time()-start,1),flush=True)
                return [cap,x.tolist()]
            if val/2**52>best:low=u;best=val/2**52
            y=u
            if val/2**52<-.0035:break
        y=low
        ctr+=1
        trial=[]
        if j==20:
            # Select an adjacent diagonal in the next orbit for the low-edge alternative.
            priorities=[81,96,162,204,193,198,64,111,203,179,180,207]
            for t in priorities:
                if b[t][0]<500000<b[t][1]:
                    adj=set(kernel.pairs[t]);dist=0
                    for p in s:
                        a=set(kernel.pairs[p])
                        if adj&a:dist+=.12
                        dist+=.04*sum(v in d.a[u]for v in adj for u in a)
                    trial.append((-.01*dist-(.002 if t in d.orbits[81] else .001 if t in d.orbits[64] else 0),t,500000))
        else:
            for t in d.edges:
                v=500000 if j==4 and t==79 or j==12 and t==39 else 530000
                if b[t][0]<v<b[t][1]and t not in first[j]:
                    trial.append((cen[t],t,v))
            for t in sorted(first[j],key=lambda t:cen[t]):
                if b[t][0]<440000<b[t][1]:trial.append((.7+cen[t],t,440000))
                if b[t][0]<560000<b[t][1]:trial.append((.7+cen[t],t,560000))
        if not trial or level>=int(os.getenv('MAXDEPTH',12)) or count>=int(os.getenv('MAXLEAVES',64)):
            left+=1
            np.save(out/f'{tag}_{path}',y)
            print(j,tag,path or '.',round(best,6),'open',flush=True)
            return [-1]
        _,t,v=min(trial)
        print(j,tag,path or '.',round(best,6),'split',t,v,flush=True)
        return [t,v,walk(d.child(b,t,1,v),y,path+'0'),walk(d.child(b,t,0,v),y,path+'1')]
    result=walk(z,y)
    fn.write_text(json.dumps(result,separators=(',',':')))
    print('FINISH',j,tag,count,left,ctr,round(time.process_time()-start,3),flush=True)
if __name__=='__main__':
    kernel.init();fit.setup()
    jobs=[]
    for j in map(int,sys.argv[1:]):
        d,b=from_steps(j)
        print(j,digest(b),canonical(d,b))
        jobs+=[(j,s)for s in canonical(d,b)]
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS',5)))as team:team.map(propose,jobs,chunksize=1)
