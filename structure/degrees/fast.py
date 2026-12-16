from search import Strong,np,sys,time,os
from refine import screen
args=[float(v) for v in sys.argv[1:]]
d,a,b,D,G,steps,ex,ep=map(float,args)
d,D,G,steps,ex,ep=map(int,(d,D,G,steps,ex,ep))
cfg=[21,d,a,b,D,G,7,12,16,0,ex,ep]
m=Strong(*cfg)
S=[m.initial(p,1250 if p==3 else 670) for p in range(4)]
rng=np.random.default_rng(42); best=0
for i in range(steps):
    t0=time.time()
    x,dual=m.solve(S)
    ret=[screen(m,p,x,a,rng,i,i==steps-1) for p,a in enumerate(S)]
    loss=np.array([v[0] for v in ret])*m.w
    bound=m.w@x[:4]+sum(loss)
    print(i,round(time.time()-t0,2),'raw',round(m.w@x[:4],7),'corrected',round(bound,7),loss,flush=True)
    if bound>best:
        best=bound; np.savez(f'fast-{d}-{m.int[0][0]}-{D}-{G}.npz',x=x,args=np.array(cfg),loss=loss)
    T=[]
    for p,a in enumerate(S):
        keep=np.ones(len(a),bool)
        if i>=1:
            keep=dual[p]>.00002; keep[:100]=True
            keep[np.argsort(-dual[p])[:[280,400,400,600][p]]]=True
        T.append(np.vstack([a[keep],ret[p][1]]))
    S=T
    if bound>167.645 or i>=6 and m.w@x[:4]<167.64: break
