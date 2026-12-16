from fast import *
def tryit(args):
    j,n,style,a,b,c,k= args
    cfg=config.copy()
    cfg[[10,5,3,13,9,7,8,14]]=[1.,.008 if style==2 else .02,.55,-1,12,.00048,.00011,.00007]
    cfg[12]=.5
    opt.config_fast(cfg.ctypes.data)
    load(n)
    sched=np.array([0 if style==2 else 16,0 if style==2 else 5,a,b,c,style,1],dtype='i')
    t0=time.process_time()
    count,x=propose(rows[:k],sched)
    t1=time.process_time()
    score=check(rows[:k],x)
    t2=time.process_time()
    print(j,n,style,a,b,c,'vis',round(count/k,1),'CPU ms',round((t1-t0)*1000/k,3),round((t2-t1)*1000/k,3),'remaining',int((score<=0).sum()),k,'q',np.percentile(score,[1,5,20,50,95]).round(4),flush=True)
rows=np.fromfile('../degrees/quick.g6','u1').reshape(-1,37)
if __name__=='__main__':
    todo=[(n,u,*s,200)for n in [24,36]for u in [1,2]for s in [(28,0,0),(64,22,0),(105,80,0)]]
    with mp.get_context('fork').Pool(8)as team:
        team.map(tryit,[(i,*p)for i,p in enumerate(todo)],chunksize=1)
