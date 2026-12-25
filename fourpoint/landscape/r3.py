# room for a certificate E-U >= lam*(delta_Z^2-r^2) in 8-symmetric cells given as boxes (exploration): r3.py "name" r lam1,lam2.. "i,j:lo:hi" ...
from w8 import *
name,rad=sys.argv[1],float(sys.argv[2]); L=[float(v) for v in sys.argv[3].split(',')]; l,h=lo.copy(),hi.copy(); out=[]
for a in sys.argv[4:]:
    e,x,y=a.split(':'); e=tuple(map(int,e.split(',')))
    for p in perms: k=im(e,p); l[k]=max(l[k],float(x)); h[k]=min(h[k],float(y))
st=[np.zeros(39)]+[coords(X)*.6 for X in cp['T'][:4]]
for lam in L: v,c=minpen(l,h,gZ,rad**2,lam,50/len(L),st); out.append('lam %.3f: %+.5f of %.5f (delta %.2f)'%(lam,v,lam*rad**2,np.linalg.norm(tj(c)[0]-gZ)))
print(name,'radius',rad,' | '.join(out),flush=True)
