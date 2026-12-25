"""Repartition a difficult subtree with side products first, then reassess."""
from finish import *

def reconstruct(j,tag,prefix):
    d,b=from_steps(j)
    z=start_box(d,b,tuple(int(i) for i in tag.split(',')))
    obj=json.loads((base/'campaign'/str(j)/f'{tag}.json').read_text())
    for i in prefix:
        t,v,lower,upper=obj
        z=d.child(z,t,1-int(i),v)
        obj=(lower,upper)[int(i)]
    return d,z

def splice(j,tag,prefix,branch):
    fn=base/'campaign'/str(j)/f'{tag}.json'
    obj=json.loads(fn.read_text())
    w=obj
    for i in prefix[:-1]:w=w[2+int(i)]
    w[2+int(prefix[-1])]=branch
    fn.write_text(json.dumps(obj,separators=(',',':')))

def redirect(j,tag,prefix,ids):
    d,z=reconstruct(j,tag,prefix)
    y=np.load(base/'campaign'/str(j)/f'{tag}_{prefix}.npy')
    outf=base/f'override{j}.json'
    t0=time.process_time()
    count=0
    def trial(c,y,path,ids):
        nonlocal count
        if c is None:return []
        best=-1.e8
        proposal=y
        for sch in [(0,0,550,550,120),(0,0,500,1100,600)]:
            u,r=fit.optimize(j,y,c,sch)
            y=u
            if r[0]<-.00175:
                if r[0]>best:best=r[0];proposal=y
                break
            cap=0 if r[0]>.0055 else 160
            x=fit.vector(u);val=d.score(c,x,cap)
            if val>0:
                count+=1
                print('ok',path,round(val/2**52,6),count,round(time.process_time()-t0,1),flush=True)
                return [cap,x.tolist()]
            if val/2**52>best:best=val/2**52;proposal=u
        if best>-.00165:
            cap=180
            x=fit.vector(proposal)
            val=d.score(c,x,cap,high=True)
            if val>0:
                count+=1
                print('fine',path,round(val/2**52,6),count,round(time.process_time()-t0,1),flush=True)
                return [cap,x.tolist(),156]
        ids=[(t,v)for t,v in ids if c[t][0]<v<c[t][1]]
        if not ids or count>30:
            print('open',path,best,flush=True)
            np.save(base/f'override{j}_{path}',proposal)
            return [-1]
        t,v=ids[0]
        print('split',path,best,t,v,flush=True)
        return [t,v,trial(d.child(c,t,1,v),proposal,path+'0',ids[1:]),trial(d.child(c,t,0,v),proposal,path+'1',ids[1:])]
    branch=trial(z,y,prefix,ids)
    outf.write_text(json.dumps([j,tag,prefix,branch],separators=(',',':')))
if __name__=='__main__':
    kernel.init();kernel.init_fine();fit.setup()
    if sys.argv[1]=='21':
        redirect(21,'46,194,196','11111',[(t,530000)for t in [132,25,23,111,80,182,187,204,3,200,24,161]]+[(46,440000),(196,440000),(20,560000),(82,560000),(125,560000)])
    if sys.argv[1]=='4':
        redirect(4,'74,137,160,182','10011111',[(23,530000),(57,530000),(155,530000),(1,440000),(204,440000),(79,560000),(160,440000),(74,440000),(137,440000),(182,440000),(137,390000),(182,390000)])
    if sys.argv[1]=='12':
        redirect(12,'5,82,189','10001111111111',[(208,470000),(155,470000),(45,470000),(3,560000),(171,560000),(149,560000),(189,440000),(5,440000),(82,440000),(208,400000),(155,400000),(45,400000)])
