# cost of low spokes in cell A(tau) with given floors, for planning the floor-raising steps (exploration): w14.py tau "D1,B,A,D2 floors" orbit values
from w6 import *
tau=float(sys.argv[1]); fl=[float(v) for v in sys.argv[2].split(',')]; e=tuple(map(int,sys.argv[3].split(','))); l,h=cell('A',tau); out=[]
for q,v in zip(((0,15),(8,14),(3,12),(6,15)),fl):
    for p in perms: k=im(q,p); l[k]=max(l[k],v)
vals=[float(v) for v in sys.argv[4].split(',')]
for th in vals:
    h2=h.copy(); h2[slot[e]]=th; r=run('none',0,45/len(vals),l=l,h=h2); out.append('%.3f: %s'%(th,'%.5f (delta %.2f)'%(r[0][0],np.linalg.norm(tj(r[0][1])[0]-gZ)) if r else 'none'))
print('A(%.2f) floors'%tau,fl,e,' '.join(out),flush=True)
