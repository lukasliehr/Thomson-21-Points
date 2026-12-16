"""Repair reduced dual identities by Newton iteration on PSD matrix factors.
Numerical work only. Inputs are never assumed to solve those identities.
"""
from reduced import *
from core import ct,bt
from config import group
import core,os,resource
def make_lib():
    src=Path('ref/reduction/day/solver/nt.cpp').read_text()
    expr='v * a[l] + u * b[l]'
    assert src.count(expr)==1
    Path('jac.cpp').write_text(src.replace(expr,'(j==k)*a[l] + v*(i==l) + (i==k)*b[l] + u*(j==l)'))
def improve(f,h,z,iters=3,ridge=1e-14):
    old=core.lib
    lib=ct.CDLL('./jac.so')
    lib.accumulate.argtypes = [ct.c_int] + [ct.c_void_p]*9
    lib.accumulate.restype = ct.c_int
    core.lib=lib
    try:
        for i in range(iters):
            t0=time.monotonic()
            residual=f.c-f.A.T@z
            print('input',i,167.64162239927044-(f.f0-z@f.b),np.linalg.norm(residual))
            offsets=[];Zm={}
            for n,ix in h.group.items():
                m=mat(z[ix],n);Zm[n]=m
                offsets.append((m+ridge*np.eye(n)).ravel())
            h.D=np.concatenate(offsets)
            G=h.hess()
            if hasattr(h,'fact'):del h.fact
            h.factor(G)
            u=h.solve(residual)
            v=f.A@u
            for n,ix in h.group.items():
                W=mat(v[ix],n)+np.eye(n)
                z[ix]=svec(W@Zm[n]@bt(W))
            print('end',i,167.64162239927044-(f.f0-z@f.b),np.linalg.norm(f.c-f.A.T@z),np.linalg.norm(v),time.monotonic()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        return z
    finally:
        core.lib=old
def run(name,source,steps,eps):
    cfg=json.loads(Path(source+'.json').read_text())
    cfg['name']=name;Path(name+'.json').write_text(json.dumps(cfg))
    m,f,h=build(cfg,group)
    z=np.load(source+'.npy')
    z=improve(f,h,z,steps,eps)
    np.save(name+'.npy',z)
    tocert(cfg,m,f,z,Path(name+'.cert.json.gz'),bits=42)
if __name__=='__main__':
    if sys.argv[1]=='build':make_lib()
    else:run(sys.argv[1],sys.argv[2],int(sys.argv[3]),float(sys.argv[4]))
