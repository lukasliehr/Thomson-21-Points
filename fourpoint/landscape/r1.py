# true minimum of E-E* in each of the 50 labelled rows (joint chart box, intersected with the envelope), local searches from many starts (exploration)
from w5 import *
import json
B0='/home/lukas/thomson21-bend-check.VVGg6nCz/Thomson21-bend'
c=json.load(open(B0+'/joint/chart.json')); live=json.load(open(B0+'/bend/live.json'))['surviving_indices']; rows=[d for d in c['domains'] if d['index'] in live[str(d['case'])]]
part,parts=map(int,sys.argv[1].split('/')); T0=cp['T'][0]; t=(T0@T0.T)[I,J]
if part==0: print('T0:',{str(k):round(float(t[slot[k]]),3) for k in ((0,2),(1,5),(0,15),(2,13),(6,7),(6,20),(7,16),(16,20),(8,17),(10,17),(11,17),(17,19),(11,13),(13,19))})
for q,d in list(enumerate(rows))[part::parts]:
    v=np.array(d['intervals'],float)/1e6; l,h=np.maximum(v[:,0],lo),np.minimum(v[:,1],hi); r=run('none',0,55/len(rows[part::parts]),l=l,h=h)
    if not r: print(d['case'],d['index'],d['contacts'],'none found',flush=True); continue
    c_=r[0][1]; t=tj(c_)[0]; act=[(int(I[k]),int(J[k])) for k in range(210) if (t[k]<l[k]+1e-4 and l[k]>-.99) or t[k]>h[k]-1e-4]
    print(d['case'],d['index'],d['contacts'],'min %.6f'%r[0][0],'|y| %.2f'%np.linalg.norm(c_[:3]),'d(Z) %.2f'%dist(chart(c_)[0],Z),'at bounds',act[:7],'runs',len(r),flush=True)
