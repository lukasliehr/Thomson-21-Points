"""Numerical proposal only. The checker uses only the dyadic output."""
import numpy as np
from pathlib import Path
import sys,json
from numpy.polynomial.chebyshev import chebinterpolate,chebval
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'degrees'))
from search import Strong
def encode(path,name):
    raw=np.load(path)
    N,d,t,b,D,G,F,H,Z,eq,ex,ep=raw['args'][:12]
    m=Strong(int(N),int(d),t,b,*map(int,[D,G,F,H,Z,eq,ex,ep]))
    x=raw['x']
    assert len(x)==m.n+int('cut' in raw)
    scale=48;unit=1<<scale
    def enc(v):
        assert np.max(abs(np.asarray(v)))<2**14
        return np.rint(unit*np.asarray(v)).astype('int64').tolist()
    def mat(n,p,q,vals):
        B=np.zeros((n,n));B[p,q]=B[q,p]=vals
        e,Q=np.linalg.eigh(B)
        return enc(Q*np.sqrt(np.maximum(0,e)))
    kernels=[[mat(n,p,q,x[l]/w) for l,n,p,q,w in bank] for bank in m.psd]
    z=[]
    i,j=np.tril_indices(3)
    for row in x[m.lin['z']].reshape(-1,6):
        z.append(mat(3,i,j,row/np.where(i==j,1,np.sqrt(2))))
    for y in x[m.lin['zt']]:
        z.append(enc(np.ones((3,3))*np.sqrt(max(y,0)/3)))
    lin={k:enc(x[v]) for k,v in m.lin.items() if k not in ('z','zt')}
    Y=np.linspace(-1,1,10001)
    def approx(f,l):
        poly=chebinterpolate(f,l)
        err=1.15*np.max(np.abs(f(Y)-chebval(Y,poly)))+1e-10
        return [enc(poly),enc(err)]
    def inv(u):return (2-2*u)**(-.5)
    def arg(y):return (y*(1+b)+b-1)/2
    def radial(st):
        a,b0=(x[m.lin[k]] for k in st)
        def value(y):
            f=inv(arg(y))
            return f*(1-(1+arg(y))*.5*(chebval(y,a)+chebval(y,b0)))
        return approx(value,24)
    # Leave explicit slack to reduce the work of the exact verifier.
    if 'loss' in raw:
        goal=167.64162241
        slack=(m.w@x[:4]+sum(raw['loss'])-goal)*.78
        if slack>0:x[:4]+=(raw['loss']-slack*np.array([.19,.25,.24,.32]))/np.maximum(1,m.w)
    data=dict(n=int(N),d=int(d),theta=str(t),cap=str(b),exact=int(eq),scale=scale,C=enc(x[:4]),F=kernels,Z=z,lin=lin,
              inverse=approx(lambda y:inv(arg(y))**3,23),radial=[radial(k) for k in ['rw','ow','ss']])
    if 'cut' in raw: data['link']=[int(raw['cut']),enc(x[-1])]
    print('raw',m.w@x[:4])
    Path(name).write_text(json.dumps(data,separators=(',',':'))+'\n')
if __name__=='__main__': encode(*sys.argv[1:])
