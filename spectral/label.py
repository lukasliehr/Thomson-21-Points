"""Numerical proposal in low-rank factor coordinates followed by integer certification."""
from replay import *
from fractions import Fraction as Q
import table
import ctypes as ct
RANKS=bytes([9,3,4,3,2,4])
def lookup(name):
    if name=='relaxed': a,b,c=.28,.795,.59
    if name=='relaxed50':a,b,c=.28,.795,.50
    if name=='contact':a,b,c=.43,.80,.43
    if name in ['contact44','gap44']:a,b,c=.44,.792,.44
    if name in ['narrow','gap','widegap','sparse','tight','verytight']: a,b,c=.35,.792,.46
    if name=='sparse': c=.48
    a,b,c=map(lambda x:Q(str(x)),(a,b,c))
    return [(2*m*a*a/(1+(m-1)*b)-1 if m else Q(-1),min(c, [Q(str(x)) for x in {"gap44":[.11,.44],"gap":[.2,.35],"widegap":[.3,.4],"tight":[.1,.25],"verytight":[-.05,.15]}.get(name,[1,1])][m]) if m<2 else c) for m in range(8)]+[(a,b)]
def setup(name,d=6,depth=5):
    intervals=lookup(name)
    lib=ct.CDLL(f'./lib21_{d}_stable.so')
    fast=lib.minimize
    fast.restype=ct.c_double
    fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    check=lib.check_bound
    check.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_int64),ct.c_char_p,ct.c_char_p,ct.c_char_p,ct.c_char_p]
    check.restype=ct.c_int64
    ranks=RANKS[:d]
    coeff,rows=table.table(d,depth,intervals)
    target=1676416224*(1<<42)//10**7
    domains=np.array(intervals,float)
    def one(types,it,seed=3):
        F=np.empty((sum(ranks),21))
        grids=domains[types]
        score=fast(grids.ctypes.data,F.ctypes.data,*it,.025,seed)
        assert np.isfinite(F).all()
        packed=np.rint(F*32768)
        if abs(packed).max()>=32768:return score,False,None
        buf=packed.astype(np.int16).tobytes()
        bound=check(d,rows,len(intervals),coeff,types.tobytes(),ranks,buf,None)
        return score,bound>target,buf
    return one
def run(args):
    trial=setup(args.domain)
    data=np.fromfile(args.file,'u1').reshape(-1,37)
    if args.n:data=data[np.random.default_rng(42).choice(len(data),min(len(data),args.n),replace=False)]
    A,D=decode(data)
    types=np.where(A[:,ii,jj],8,(A@A)[:,ii,jj]).astype('u1')
    start=time.process_time()
    scores=[]; results=[]
    for p,t in enumerate(types):
        s,ok,buf=trial(t,args.it)
        scores.append(s); results.append(ok)
    print(args.domain,args.file,'n',len(data),'it',args.it,'sampled margin quantiles',np.percentile(scores,[0,10,50,90,100]).round(6),'proven',sum(results),'cpu',round(time.process_time()-start,3),flush=True)
    if args.out:data[~np.array(results)].tofile(args.out)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--it',type=int,nargs=3,default=[120,160,150])
    p.add_argument('--n',type=int,default=0)
    p.add_argument('--out')
    p.add_argument('domain')
    p.add_argument('file')
    run(p.parse_args())
