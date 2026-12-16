from train import *
from certify import check,asint
def run(j):
    seeds=[Path(f't{j}.npz'),Path(f'../tune/t{j}.npz'),Path(f'../r{j}.npz'),Path(f'../new{j}.npz')]
    st=time.process_time();v=-2**63
    for f in seeds:
        if not f.exists():continue
        x=np.load(f)['x']
        if not np.all(np.isfinite(x)) or np.max(abs(x))>=9:continue
        z=asint(x);val=check(j,z)
        if val>v:v=val;best=x
    x=best
    for i,stage in enumerate([(0,90,600,700,460,1),(0,600,2250,1800,1400,1),(0,900,4500,3300,1900,1)]*2):
        rep,x,p=solve(j,x,stage)
        if not np.all(np.isfinite(x)) or np.max(abs(x))>=9:
            x=best.copy();x[:924]*=.9999999
            print(j,'reject invalid proposal',flush=True)
            continue
        z=asint(x);vv=check(j,z)
        if vv>v:
            best=x;v=vv;np.savez(f't{j}',x=x,p=p,r=rep)
        print(j,'strict',round(vv/2**54,9),round(v/2**54,9),'cpu',round(time.process_time()-st,3),flush=True)
        if vv>0:
            np.save(f'top{j}',z);break
        if vv<0 and vv<v-int(.003*2**54):x=best
if __name__=='__main__':run(int(sys.argv[1]))
