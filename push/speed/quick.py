"""Empirical small first-stage schedules, each with full exact verification."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path('v3').resolve()))
import fast
from fast import np,ct,time,mp
def cost(par):
    cfg=fast.config.copy()
    cfg[[10,1,2,3,5,9,13]]=[1.,*par[:5],.04]
    fast.opt.config_fast(cfg.ctypes.data)
    k,j=par[-2:]
    t0=time.process_time()
    count,x=fast.propose(rows,np.array([k,k//3,j,0,0,1,1],'i'))
    t1=time.process_time();score=fast.check(rows,x)
    t2=time.process_time()
    ms=(t2-t0)*1000/len(rows)
    print('cost',round(ms+15.32*(score<=0).mean(),3),'ms',round(ms,3),'rate',round((score>0).mean(),3),'steps',round(count/len(rows),1),par,flush=True)
if __name__=='__main__':
    rows=np.fromfile('ten8.g6','u1').reshape(-1,37)[:256]
    fast.load(18)
    todo=[[w,t,v,j,g,k,l]for w,t,v,j,g in [(.22,.62,.20,.035,9),(.25,.55,.2,.05,12),(.25,.66,.2,.065,10),(.24,.74,.19,.04,13),(.23,.68,.17,.047,15)]for k,l in [(10,14),(12,20),(14,24),(16,28)]]
    with mp.get_context('fork').Pool(4) as pool:pool.map(cost,todo)
