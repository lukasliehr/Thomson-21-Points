"""Numerical 0/1 optimization to select a small common scaffold. Only the result is trusted after explicit checks."""
import numpy as np,json
from pathlib import Path
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
data=json.loads(Path('options.json').read_text())
N=57+sum(map(len,data))
A=lil_matrix((len(data)*58,N),dtype=float)
m=57;lo=[];hi=[]
for i,d in enumerate(data):
    l=58*i;A[l,m:m+len(d)]=1
    lo.append(1);hi.append(1)
    for j in range(57):
        A[l+1+j,j]=-1
        for k,r in enumerate(d):
            if (int(r)>>j)&1:A[l+1+j,m+k]=1
        lo.append(-np.inf);hi.append(0)
    m+=len(d)
cent=np.zeros(N);cent[:57]=1
for i,r in enumerate([int(v).bit_count()for t in data for v in t]):cent[i+57]=r*.0001
out=milp(cent,integrality=np.r_[np.ones(57),np.zeros(N-57)],bounds=Bounds(0.,1.),constraints=LinearConstraint(A.tocsr(),lo,hi),options=dict(time_limit=50.,mip_rel_gap=.0005))
print(out.message,out.fun,out.mip_gap)
lost=sum(1<<int(i)for i in np.where(out.x[:57]>.5)[0])
result=[]
for d in data:
    x=min((r for r in d if int(r)&lost==int(r)),key=lambda t:int(t).bit_count())
    result.append(d[x])
print('Discarded',lost.bit_count(),'edges',list(int(i)for i in np.where(out.x[:57]>.5)[0]))
Path('labels.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
