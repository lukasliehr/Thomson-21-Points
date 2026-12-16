from train import *
def split(j):
    level=0
    z=np.load(f'new{j}.npz')
    q=[(z['x'],z['p'],np.tile([[0.,1.]],(210,1)),z['r'][-1])]
    for k in range(10):
        Q=[];vmin=1;num=0
        for x,p,b,r in q:
            if r>.0008: continue
            if len(Q)>28:break
            pair=p[:,0].argmax()
            pivot=np.clip(p[pair,1],.76*b[pair,0]+.24*b[pair,1],.24*b[pair,0]+.76*b[pair,1])
            for s in [0,1]:
                a=b.copy()
                a[pair,s]=pivot
                sol,y,d=solve(j,x,(0,95,205,185,0,1),a)
                flag=sol[-1]>.0008
                if not flag:Q.append((y,d,a,sol[-1]))
                num+=1
                vmin=min(vmin,sol[-1])
        print('graph',j,'depth',k+1,'total',num,'open',len(Q),'worst',round(vmin,6),flush=True)
        if not Q:break
        q=Q
if __name__=='__main__':
    with get_context('fork').Pool(3) as pool:
        pool.map(split,[35,34,33,1,6,0])
