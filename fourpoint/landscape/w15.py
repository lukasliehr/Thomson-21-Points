# room for the ball about Z (delta<=.6462) or a larger one in cell A(tau) with floors: largest lambda and slack (exploration)
# usage: w15.py tau "D1,B,A,D2" radius lam1,lam2,...
from w8 import *
tau=float(sys.argv[1]); fl=[float(v) for v in sys.argv[2].split(',')]; rad=float(sys.argv[3]); l,h=cell('A',tau); out=[]
for e,v in zip(((0,15),(8,14),(3,12),(6,15)),fl):
    for p in perms: k=im(e,p); l[k]=max(l[k],v)
st=[np.zeros(39)]+[coords(X)*.6 for X in cp['T'][:4]]; L=[float(v) for v in sys.argv[4].split(',')]
for lam in L: v,c=minpen(l,h,gZ,rad**2,lam,45/len(L),st); out.append('lam %.3f: %+.5f of %.5f (delta %.2f)'%(lam,v,lam*rad**2,np.linalg.norm(tj(c)[0]-gZ)))
print('A(%.2f)'%tau,fl,'radius',rad,' | '.join(out),flush=True)
