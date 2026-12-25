# box-type relabelling reduction with threshold tau on the two diagonals (0,2),(1,5) (exploration)
from w5 import *
def cell(kind,tau):
    l,h=lo.copy(),hi.copy(); s=lambda a,b:slot[a,b]
    if kind=='A': h[s(0,2)]=min(h[s(0,2)],tau); h[s(1,5)]=min(h[s(1,5)],tau)
    if kind=='B': l[s(0,2)]=l[s(0,15)]=l[s(2,13)]=tau; h[s(1,5)]=tau
    if kind=='C': l[s(0,2)]=l[s(1,5)]=l[s(0,15)]=l[s(2,13)]=l[s(1,14)]=l[s(5,12)]=tau
    if kind=='L': l[s(0,2)]=tau; h[s(0,15)]=tau; h[s(6,7)]=.44
    return l,h
if __name__=='__main__':
    task=sys.argv[1]; out=[]
    if task=='cells':
        kind=sys.argv[2]
        for tau in map(float,sys.argv[3].split(',')):
            l,h=cell(kind,tau); r=run('none',0,45/len(sys.argv[3].split(',')),l=l,h=h); out.append('%s(%.2f): %s'%(kind,tau,'%.5f |y| %.2f'%(r[0][0],np.linalg.norm(r[0][1][:3])) if r else 'none'))
    if task=='far':
        tau=float(sys.argv[2]); l,h=cell('A',tau)
        for v in map(float,sys.argv[3].split(',')): r=run('delta',v,45/len(sys.argv[3].split(',')),l=l,h=h); out.append('A(%.2f) delta>=%.2f: %s'%(tau,v,'%.5f |y| %.2f |v| %.2f'%(r[0][0],np.linalg.norm(r[0][1][:3]),np.linalg.norm(r[0][1][3:])) if r else 'none'))
    if task=='spokes':
        tau=float(sys.argv[2])
        for e,th in (((8,14),.52),((8,14),.46),((6,15),.52),((6,15),.46),((3,12),.56),((3,12),.50),((0,15),.50),((0,15),.45)): l,h=cell('A',tau); h[slot[e]]=th; r=run('none',0,5.5,l=l,h=h); out.append('A(%.2f) %s<=%.2f: %s'%(tau,e,th,'%.5f'%r[0][0] if r else 'none'))
    print(' | '.join(out),flush=True)
