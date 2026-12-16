from pool import *
import pickle
def close(pair):
    i,a=pair
    fx=fixed[:];vec=[];out=[]
    if i>=0:fx[i]=a
    for j in [5,6]:
        x=train(j,row,fx);v,c=assess(row,x);vec.append(x);out.append((v,c))
        ok,value,d=run(fs,out,fx)
        if ok:break
    print(i,a,len(vec),round(value/2**52,6),ok,fx.count(1),fx.count(2),flush=True)
    Path('final-%d-%d.xz'%(i,a)).write_bytes(lzma.compress(row+b''.join(vec)))
if __name__=='__main__':
    init()
    row,ee,fs,W=read(0)
    vc=pickle.loads(Path('vc').read_bytes())
    fixed=[0]*57;ok,value,delta=run(fs,vc[19:21],fixed)
    for i in [3,6,21,0,5,10,14,18,19,20,13,25,27,29,31,34,38,47,51,54]:fixed[i]=1
    print('start',fixed,flush=True)
    with mp.get_context('fork').Pool(6,maxtasksperchild=1) as team:
        team.map(close,[(-1,0)]+[(i,a)for i in [7,9,17]for a in [1,2]],chunksize=1)
