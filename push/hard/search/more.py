from train import *
from certify import check,asint
def run(j):
    f=np.load(f'r{j}.npz')
    x=f['x'];st=time.process_time()
    z=asint(x);v=check(j,z)
    q=[]
    for s in [(0,900,1200,1550,1000,1),(0,2400,4000,4200,3000,1),(0,0,5000,6900,4000,1)]:
        rep,x,p=solve(j,x,s); zz=asint(x);vv=check(j,zz)
        q.append((round(float(rep[-1]),8),round(vv/2**54,8)))
        if vv>v:
            z=zz;v=vv;np.savez(f't{j}',x=x,p=p,r=rep)
        if v>0:np.save(f'top{j}',z);break
    print(j,'strict',round(v/2**54,8),q,'cpu',round(time.process_time()-st,2),flush=True)
if __name__=='__main__':
    with get_context('fork').Pool(int(sys.argv[1])) as pool:
        pool.map(run,[33,6,9,14,0,3,27,28,21,24,23,26,19,10,16,22,13,18,8,11,15,17,29,30],chunksize=1)
