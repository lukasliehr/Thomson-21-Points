import os
for t in "RAYON_NUM_THREADS OPENBLAS_NUM_THREADS OMP_NUM_THREADS MKL_NUM_THREADS".split(): os.environ[t]="1"
import numpy as np
from scipy.optimize import minimize, linprog
from numpy.polynomial.legendre import legvander
import json
from pathlib import Path
import math
import cone

def generate_points(N):
    rng = np.random.default_rng(20261215+N)
    def f(x):
        x=x.reshape(N,3)
        n=np.linalg.norm(x,axis=1)[:,None]
        u=x/n
        d=u[:,None,:]-u[None,:,:]
        g=np.sum(d*d,axis=2)
        np.fill_diagonal(g,np.inf)
        s=g**-.5
        v=-(s**3)@u+((s**3).sum(1))[:,None]*u
        return s.sum()/2, (-(v-u*(v*u).sum(1)[:,None])/n).flatten()
    best=np.inf
    for _ in range(20):
        x=rng.normal(size=(N,3))
        y=minimize(f,(x/np.linalg.norm(x,axis=1)[:,None]).flatten(),jac=True,method='BFGS',options={'gtol':1.e-10})
        if y.fun<best:
            best=y.fun
            u=y.x.reshape(N,3); u=u/np.linalg.norm(u,axis=1)[:,None]
            bestx=u
    U=math.ceil(best*1e8+0.2)/1e8
    Path(f'p{N}.json').write_text(json.dumps({'N':N,'U':U,'rows':np.rint(bestx*1e12).astype(int).tolist()}))
    print('candidate',N,best,U,(bestx@bestx.T-np.eye(N)).max(),flush=True)
    return U

def initial(N,U,top,D=16):
    t=np.unique(np.r_[np.linspace(-1,.999999,6000),top])
    m=np.hstack([legvander(t,D),(t>=top)[:,None]])
    obj=np.r_[-math.comb(N,2),np.full(D,N/2.),-1]
    result=linprog(obj,A_ub=m,b_ub=(2-2*t)**-.5,method='highs',options={'threads':1})
    h=result.x[:-1]; gain=result.x[-1]
    r=np.linspace(0,2,100001)
    A=r*(legvander(1-r*r/2,D)@h+gain*(1-r*r/2>=top))
    h[0]-=max(1e-6,max((A[1:]-1)/r[1:])+1e-7)
    return {'h': [round(float(z),13) for z in h], 'gain':round(float(gain),13),'top':top}, float(-obj[:-1]@h+gain-U)

def sampled(n,u,top,t,d=11,theta=None,steps=4):
    cone.N=n; cone.TARGET=u; cone.TOP=top; cone.THETA=theta or top; cone.T=t; cone.D=d; cone.STEPS=steps
    w=cone.generate()
    return w, float(cone.margin)

if __name__=='__main__':
    import sys
    for n in map(int,sys.argv[1:]):
        if not Path(f'p{n}.json').is_file(): generate_points(n)
        u=json.loads(Path(f'p{n}.json').read_text())['U']
        for v in [.8,.82,.84,.86,.88,.90,.92,.94,.96]:
            c,m=initial(n,u,v)
            print('initial',n,u,v,m,flush=True)
            if m>0.001: break
        for top,t in [(v,v-.04),(.8,.76),(.78,.74),(.77,.73),(.76,.72)]:
            k,m=sampled(n,u,top,t)
            print('stationary',n,u,top,t,m,flush=True)
