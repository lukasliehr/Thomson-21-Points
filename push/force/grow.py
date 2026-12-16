from pool import *
import pickle
def weaken(pair):
    i,a=pair
    fx=fixed[:];fx[i]=a;V=[]
    for j in [5,6]:
        x=train(j,row,fx);v,c=assess(row,x);V.append(x)
        ok,value,d=run(fs,[(v,c)],fx)
        if ok:break
    print(i,a,len(V),round(value/2**52,6),ok,fx.count(1),fx.count(2),flush=True)
    Path('trial-%d-%d.xz'%(i,a)).write_bytes(lzma.compress(row+b''.join(V)))
if __name__=='__main__':
    init()
    row,ee,fs,W=read(0)
    vc=pickle.loads(Path('vc').read_bytes())
    fixed=[0]*57;ok,value,delta=run(fs,vc[19:21],fixed)
    for i in [3,6,21]:fixed[i]=1
    print('start',fixed,flush=True)
    with mp.get_context('fork').Pool(7,maxtasksperchild=1) as team:
        team.map(weaken,[(i,2)for i in [0,5,7,9,10,14,17,18,19,20,13,25,27,29,31,34,38,47,51,54]if not fixed[i]]+[(9,1)],chunksize=1)
