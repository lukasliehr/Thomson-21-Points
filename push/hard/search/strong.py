from train import *
from certify import check,asint
def run(j):
    f=np.load(f'new{j}.npz')
    x=f['x'];st=time.process_time()
    z=asint(x);v=check(j,z)
    if v>0:return
    q=[]
    for s in [(0,1500,2700,3200,2100,1),(0,0,3200,4100,2900,1)]:
        rep,x,p=solve(j,x,s); zz=asint(x);vv=check(j,zz)
        q.append((round(rep[-1],8),round(vv/2**54,8)))
        if vv>v:
            z=zz;v=vv;np.savez(f'r{j}',x=x,p=p,r=rep)
        if v>0:np.save(f'base{j}',z);break
    print(j,'strict',round(v/2**54,8),q,'cpu',round(time.process_time()-st,2),flush=True)
if __name__=='__main__':
    with get_context('fork').Pool(int(sys.argv[1])) as pool:
        pool.map(run,[2,34,35,33,1,5,4,7,6,0,14,9,13,16,22,10,20,23,24,27,28,21,3,8,11,15,17,18,19,26,29,30],chunksize=1)
