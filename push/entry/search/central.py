"""Variable intervals about the diagonal-symmetric reference."""
from reduced import *
from model import QuickModel
from polish import improve
import thread_limit,os,resource,config as cf
from pose import Z,I,J,groupof
def compact_classes():
    old=QuickModel.triple_blocks
    def new(m,tr):
        blocks,r=old(m,tr)
        return [b for b in blocks if b['kind'][:2] not in ('lo','hi')],r
    QuickModel.triple_blocks=new
def centercfg(name,w,D,L,c,mode):
    group=[p.tolist() for p in groupof(8)]
    center=np.round((Z@Z.T)[I,J],10)
    cf.centers=[Q(int(round(t*1.e10)),10**10) for t in center]
    assert all(cf.centers[pairs.index(move(e,p))]==cf.centers[k] for k,e in enumerate(pairs) for p in group)
    bounds=[]
    for i,t in enumerate(cf.centers):
        a,b=-1,Q('0.792')
        if mode=='deletion':
            if t>Q('.47'): a=Q('.44')
            else:b=Q('.44')
        if mode=='edge':
            if t>Q('.47'): a=Q('.44')
            if t<Q('.38'): b=Q('.44')
        if mode=='core':
            if t>Q('.55'):a=Q('.44')
            if t<Q('.30'):b=Q('.44')
        d=Q(w,1000)
        if mode.startswith("shape"):d=Q(int(json.loads((Path(__file__).resolve().parents[1]/(mode+".json")).read_text())[i]),1000)
        bounds.append((max(a,t-d),min(b,t+d)))
    cfg=cf.config(name,bounds,c,L,D)
    cfg['box_products']=True
    return cfg,group
def run():
    name,w,D,mode,L,c,cores=sys.argv[1:8]
    D,L=int(D),int(L)
    Path(name+'.threads').write_text(cores)
    os.environ['FACTOR_THREADS_FILE']=name+'.threads'
    if int(cores)>1:
        import thread_limit
        thread_limit.apply()
    compact_classes()
    cfg,group=centercfg(name,int(w),D,L,c,mode)
    Path(name+'.json').write_text(json.dumps(cfg))
    m,f,h=build(cfg,group)
    if os.environ.get('DRY'):return
    best=-1e30;saved=None;start=time.monotonic();U=cfg['reference']
    for i in range(90):
        if Path(name+".stop").exists():break
        try:h.iter()
        except (ValueError,np.linalg.LinAlgError) as e:
            print('stop',str(e));break
        pp,dd,gap,r1,r2=h.cost()
        print('%d %.2f pp %.12f dd %.12f gap %.3g %.3g %.3g %.0f'%(i+1,time.monotonic()-start,pp-U,dd-U,gap,r1,r2,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024))
        if r2<1e-4 and dd>best:
            best=dd;saved=h.z.copy();np.save(name+'.npy',saved);np.save(name+'x.npy',h.x)
        if saved is not None and pp-dd<1e-7 and gap<3e-12 and r1<1e-6:break
        if pp-U<-.0006 and r1<1e-6 and abs(pp-dd)<.00001:break
    print(name,'best',best,dict(h.tm))
    if saved is not None and best-U>-.0007:
        try:z=improve(f,h,saved.copy(),3,1e-14)
        except Exception as e:
            print('repair failed',e);z=saved
        np.save(name+'pol.npy',z)
        tocert(cfg,m,f,z,Path(name+'.cert.json.gz'),bits=48)
if __name__=='__main__':run()
