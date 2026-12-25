# cost, over the whole box D without any relabelling reduction, of forcing one product of an orbit below (or above) a value (exploration)
from w5 import *
a=sys.argv[1].split(':'); e=tuple(map(int,a[0].split(','))); side=a[1]; vals=[float(v) for v in a[2].split(',')]; out=[]
for th in vals:
    l,h=lo.copy(),hi.copy()
    if side=='lo': h[slot[e]]=th
    else: l[slot[e]]=th
    r=run('none',0,45/len(vals),l=l,h=h); out.append('%.3f: %s'%(th,'%.5f'%r[0][0] if r else 'none'))
print(e,'Z %.3f box [%.3f,%.3f]'%(gZ[slot[e]],lo[slot[e]],hi[slot[e]]),'<=' if side=='lo' else '>=',' '.join(out),flush=True)
