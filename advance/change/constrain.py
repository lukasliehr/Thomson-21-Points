"""Restrictions once the weak pair of a pentagon is assigned."""
from orbits import edges,adj,pentagons
import itertools
def condition(row,ww,mm,e,k):
    fixed=[int(i not in ww)for i in range(57)]
    rim=pentagons(row,fixed)[e,k]
    fixed[e]=fixed[k]=2
    for i in rim:fixed[i]=1
    a=adj(row);E=edges(row)
    degree=[len(v)for v in a]
    for i in (e,k):
        for v in E[i]:degree[v]-=1
    assert min(degree)>=3
    for i,(u,v)in enumerate(E):
        if i not in (e,k)and min(degree[u],degree[v])==3:fixed[i]=1
    banned=[1]*210
    ps=list(itertools.combinations(range(21),2))
    for idx in mm:
        if idx in [*rim,e,k]:continue
        u,v=E[idx]
        if min(degree[u],degree[v])==3:continue
        x,y=sorted(a[u]&a[v])
        banned[ps.index((x,y))]=0
    return fixed,banned
