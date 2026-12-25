"""Refine unresolved terminal boxes in an exploratory tree."""
from campaign import *

def enumerate_open(j):
    d,b=from_steps(j)
    for s in canonical(d,b):
        tok=token(s)
        fn=base/'campaign'/str(j)/f'{tok}.json'
        if not fn.exists():continue
        tree=json.loads(fn.read_text())
        def walk(z,n,path=''):
            if n==[-1]:yield (j,tok,path,z)
            elif len(n)==4:
                t,v,left,right=n
                yield from walk(d.child(z,t,1,v),left,path+'0')
                yield from walk(d.child(z,t,0,v),right,path+'1')
        yield from walk(start_box(d,b,s),tree)
def amend(j,tag,path,tree):
    fn=base/'campaign'/str(j)/f'{tag}.json'
    obj=json.loads(fn.read_text())
    node=obj
    if path:
        for i in path[:-1]:node=node[2+int(i)]
        assert node[2+int(path[-1])]==[-1]
        node[2+int(path[-1])]=tree
    else:
        assert obj==[-1]
        obj=tree
    tmp=fn.with_suffix('.tmp')
    tmp.write_text(json.dumps(obj,separators=(',',':')))
    os.replace(tmp,fn)
def candidate(job):
    j,tag,basepath,z=job
    y=np.load(base/'campaign'/str(j)/f'{tag}_{basepath}.npy')
    d,_=from_steps(j)
    t0=time.process_time()
    root=base/'campaign'/str(j)
    count=0
    cen=template(j)
    def trial(c,y,path):
        nonlocal count
        if c is None:return []
        guard=len(path)-len(basepath)
        low=min(c[t][1] for t in d.edges)
        sched=[(0,0,350,930,860)]if not guard else [(0,370,580,230,0)]
        sched.append((0,0,780,930,770))
        score=-1.e8
        proposal=y
        for sch in sched:
            u,rep=fit.optimize(j,y,c,sch)
            y=u
            if rep[0]<-.00185:
                if rep[0]>score:score=rep[0];proposal=u
                break
            cap=0 if rep[0]>.0055 else 240
            x=fit.vector(u);val=d.score(c,x,cap)
            if val>0:
                count+=1
                print('ok',j,tag,path,round(val/2**52,6),count,round(time.process_time()-t0,1),flush=True)
                return [cap,x.tolist()]
            if val/2**52>score:score=val/2**52;proposal=u
            if score<-.003:break
        if os.getenv('FINE') and score>-.00165:
            cap=180
            x=fit.vector(proposal)
            val=d.score(c,x,cap,high=True)
            if val>0:
                count+=1
                print('fine',j,tag,path,round(val/2**52,6),count,round(time.process_time()-t0,1),flush=True)
                return [cap,x.tolist(),156]
        pool=[]
        for t in d.edges:
            l,h=c[t]
            h0=cen[t]
            if j==20:
                for v in [500000,440000,560000,610000,380000]:
                    if l+15000<v<h-15000:
                        rank=[500000,440000,560000,610000,380000].index(v)
                        weight=0 if h<=500000 else h0
                        pool.append((rank+.2*weight+(0 if h0<.62 else 5),t,v))
            elif j==12:
                for v in [530000,440000,560000,610000,380000]:
                    if not l+16000<v<h-16000:continue
                    if t in first[j]:
                        if v==530000:continue
                        rank=2 if v in (440000,560000)else 5
                    elif h<=530000 and v==440000:rank=1
                    elif v==530000 and h0<.66:rank=0
                    elif v==530000:rank=3
                    else:rank=4
                    pool.append((rank+.25*abs(h0-v/1e6),t,v))
            else:
                for v in [530000,440000,560000,610000,380000]:
                    if not l+17000<v<h-17000:continue
                    if t in first[j]:
                        if v==530000:continue
                        rank=1 if v in (440000,560000) else 4
                        pool.append((rank+h0,t,v))
                    else:
                        rank=0 if v==530000 and h0<.627 else 2 if v==530000 else 5
                        pool.append((rank+abs(h0-v/1e6),t,v))
        if not pool or guard>=int(os.getenv('MAXDEPTH',6))or count>=int(os.getenv('MAXLEAVES',30)):
            print('open',j,tag,path,round(score,6),flush=True)
            np.save(root/f'{tag}_{path}',proposal)
            return [-1]
        _,t,v=min(pool)
        print('split',j,tag,path,round(score,6),t,v,flush=True)
        return [t,v,trial(d.child(c,t,1,v),proposal,path+'0'),trial(d.child(c,t,0,v),proposal,path+'1')]
    return j,tag,basepath,trial(z,y,basepath)
def main():
    kernel.init();fit.setup()
    if os.getenv('FINE'):kernel.init_fine()
    jobs=[arg for j in map(int,sys.argv[1:]) for arg in enumerate_open(j)]
    print('jobs',len(jobs),flush=True)
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS',2)))as team:
        for ans in team.imap_unordered(candidate,jobs,chunksize=1):amend(*ans)
if __name__=='__main__':main()
