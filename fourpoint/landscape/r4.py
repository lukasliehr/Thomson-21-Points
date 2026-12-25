# room for certificates E-U >= lam*(delta_Z^2-r^2) in the ring-broken families (exploration)
# patterns are given by boxes on the chart-labelled pairs; the certificate cell need not be symmetric here
from w8 import *
import json
fam=sys.argv[1]; rad=float(sys.argv[2]); L=[float(v) for v in sys.argv[3].split(',')]; l,h=lo.copy(),hi.copy(); s=lambda a,b:slot[a,b]; ring=[(6,7),(6,20),(7,16),(16,20)]; op={(6,7):(8,17),(6,20):(10,17),(7,16):(11,17),(16,20):(17,19)}
q0,q2,q3=fam[0],fam[1],fam[2]   # q0: N,1 (1-5 contact),0 (0-2 contact) ; q2,q3 in R,N,S,X,* (anything but R)
def quad(e,c):
    k,o=s(*e),s(*op[e])
    if c=='R': l[k]=.44; h[o]=.44
    if c=='N': h[k]=.44; h[o]=.44
    if c=='S': h[k]=.44; l[o]=.44
    if c=='X': l[k]=l[o]=.44; h[k]=h[o]=.5
    if c=='*': h[k]=.47
quad((6,7),'R'); quad((6,20),'R'); quad((7,16),q2); quad((16,20),q3)
if q0=='N': h[s(0,2)]=h[s(1,5)]=.45
if q0=='1': l[s(1,5)]=.44; h[s(0,2)]=.44
if q0=='0': l[s(0,2)]=.44; h[s(1,5)]=.44
st=[np.zeros(39)]+[coords(X)*q for X in cp['T'][:4] for q in (.5,1.)]; out=[]; R=off=None
if q0=='0': R=np.zeros((1,210)); R[0,s(0,15)]=1; R[0,s(0,2)]=-1; off=np.zeros(1)
for lam in L:
    v,c=minpen(l,h,gZ,rad**2,lam,50/len(L),st,R,off); out.append('lam %.3f: %+.5f of %.5f (delta %.2f)'%(lam,v,lam*rad**2,np.linalg.norm(tj(c)[0]-gZ)) if c is not None else 'none')
print(fam,'radius',rad,' | '.join(out),flush=True)
