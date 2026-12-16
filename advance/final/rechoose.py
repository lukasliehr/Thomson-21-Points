"""Look among optimal-size common subgraphs for a full face traversal."""
exec(open('share.py').read().split('out=milp')[0])
from itertools import combinations
r=Path('../compact/end/open.g6').read_bytes().splitlines()[8]
es=sorted((i,j)for j in range(21)for i in range(j) if (r[1+(k:=j*(j-1)//2+i)//6]-63)>>(5-k%6)&1)
def reached(ids):
 e={x for j,x in enumerate(es)if j not in ids}
 fs=[set(t)for t in combinations(range(21),3)if set(combinations(t,2))<=e]
 def reach(t):
    t=set(t)
    for _ in range(21):
        for f in fs:
            if len(f&t)>=2:t.update(f)
    return len(t)
 return max(map(reach,fs))
extra=[]
for _ in range(20):
 out=milp(cent,integrality=np.r_[np.ones(57),np.zeros(N-57)],bounds=Bounds(0.,1.),constraints=[LinearConstraint(A.tocsr(),lo,hi)]+extra,options=dict(time_limit=20.,mip_rel_gap=.0005))
 if out.x is None:break
 ids=np.where(out.x[:57]>.5)[0]
 print(out.fun,reached(ids),ids,flush=True)
 if len(ids)>9:break
 if reached(ids)==21:
    lost=sum(1<<int(i)for i in ids)
    result=[]
    for d in data:
        x=min((r for r in d if int(r)&lost==int(r)),key=lambda t:int(t).bit_count())
        result.append(d[x])
    Path('reach.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    break
 row=np.zeros(N);row[ids]=1
 extra.append(LinearConstraint(row,-np.inf,len(ids)-1))
