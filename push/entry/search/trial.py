"""Discovery. Checkers recompute the full bound independently."""
from reduced import *
from model import QuickModel
from polish import improve
import os,resource
def run():
    name,w,D,mode,L,c,cores=sys.argv[1:8]
    D,L=int(D),int(L)
    Path(name+'.threads').write_text(cores)
    os.environ['FACTOR_THREADS_FILE']=name+'.threads'
    if int(cores)>1:
        import thread_limit
        thread_limit.apply()
    if mode!='full':
        QuickModel.fdeg=lambda m,a,b,k:min(m.d-k,int(mode[k])-1)
    cfg=config(name,boxes(widths(int(w)),440,792),c,L,D)
    Path(name+'.json').write_text(json.dumps(cfg))
    m,f,h=build(cfg,group)
    if os.environ.get('DRY'):return
    best=-1e30;saved=None;start=time.monotonic();U=cfg['reference']
    for i in range(90):
        try:h.iter()
        except (ValueError,np.linalg.LinAlgError) as e:
            print('stop',str(e));break
        pp,dd,gap,r1,r2=h.cost()
        print('%d %.2f pp %.12f dd %.12f gap %.3g %.3g %.3g %.0f'%(i+1,time.monotonic()-start,pp-U,dd-U,gap,r1,r2,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024))
        if r2<1e-4 and dd>best:
            best=dd;saved=h.z.copy();np.save(name+'.npy',saved);np.save(name+'x.npy',h.x)
        if saved is not None and pp-dd<6e-8 and gap<3e-12 and r1<1e-6:break
        if pp-U<-.0006 and r1<1e-6 and abs(pp-dd)<.00001:break
    print(name,'best',best,dict(h.tm))
    if saved is not None and best-U>-.0007:
        try:z=improve(f,h,saved.copy(),3,1e-14)
        except Exception as e:
            print('repair failed',e);z=saved
        np.save(name+'pol.npy',z)
        tocert(cfg,m,f,z,Path(name+'.cert.json.gz'),bits=48)
if __name__=='__main__':run()
