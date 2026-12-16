from train import *
from certify import check,asint
def run(j):
    f=np.load(f'../tune/t{j}.npz')
    x=f['x'];st=time.process_time()
    z=asint(x);v=check(j,z)
    q=[]
    for s in [(0,1600,3700,2600,1700,1),(0,0,7500,9100,9500,1),(0,8500,11000,10000,5000,1)]:
        rep,x,p=solve(j,x,s); zz=asint(x);vv=check(j,zz)
        q.append((round(float(rep[-1]),8),round(vv/2**54,8)))
        if vv>v:
            z=zz;v=vv;np.savez(f't{j}',x=x,p=p,r=rep)
        if v>0:np.save(f'top{j}',z);break
        print(j,'margin',round(v/2**54,8),q[-1],'cpu',round(time.process_time()-st,2),flush=True)
    print(j,'strict',round(v/2**54,8),q,'cpu',round(time.process_time()-st,2),flush=True)
if __name__=='__main__':
    with get_context('fork').Pool(int(sys.argv[1])) as pool:
        pool.map(run,[0,11,10,18,8,9,13,14,29,30,22,17],chunksize=1)
