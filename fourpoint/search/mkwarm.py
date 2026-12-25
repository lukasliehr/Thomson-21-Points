"""mkwarm.py RUN OUT.npz : restart file from the last saved primal (RUNx.npy) and dual (RUN.npy) of a run; the slack is recomputed"""
from fam import *
name,out=sys.argv[1:3]; m=make(json.loads(Path(name+'.spec').read_text())); x=np.load(name+'x.npy'); z=np.load(name+'.npy'); s=m.A@x+m.b; worst=1e9; wz=1e9
for n_,ix in m.groups.items():
    a,b=np.tril_indices(n_); f=np.where(a==b,1.,2**-.5)
    for k in range(0,len(ix),4000):
        for v,t in ((s,0),(z,1)):
            M=np.zeros((len(ix[k:k+4000]),n_,n_)); M[:,a,b]=v[ix[k:k+4000]]*f; M=M+np.transpose(np.tril(M,-1),(0,2,1)); e=np.linalg.eigvalsh(M)[:,0].min()
            if t: wz=min(wz,e)
            else: worst=min(worst,e)
print('smallest eigenvalues: slack %.2e dual %.2e, gap %.2e'%(worst,wz,s@z/m.nu)); assert worst>0 and wz>0; np.savez(out,x=x,z=z,s=s)
