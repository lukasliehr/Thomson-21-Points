"""Generate invariant labelled domain for the 21-point candidate."""
from pathlib import Path
from fractions import Fraction as Q
import itertools,json
case=Path(__file__).resolve().parent
meta=json.loads((case/'graph.json').read_text())
group=meta['automorphisms']
pairs=list(itertools.combinations(range(21),2))
orbit={tuple(e):k for k,r in enumerate(meta['pair_orbits']) for e in r['entries']}
centers=[Q(round(Q(meta['pair_orbits'][orbit[e]]['t'])*10**12),10**12) for e in pairs]
A=meta['adjacency']
def widths(w):
    return [w]*len(pairs)
def boxes(rad,a=430,b=800):
    bounds=[]
    for i,(p,q) in enumerate(pairs):
        lo,hi=(a,b) if A[p][q] else (-1000,a)
        bounds.append((max(Q(lo,1000),centers[i]-Q(rad[i],1000)),min(Q(hi,1000),centers[i]+Q(rad[i],1000))))
    return bounds
def config(name,bounds,c=0,L=8,D=4):
    C=Q(str(c)); pb={}; extra={}
    for i,(a,b) in enumerate(pairs):
        key=f'{a},{b}';lo,hi=bounds[i]
        assert -1<=lo<hi<1
        pb[key]=[str(lo),str(hi)]
        if C:extra[key]=[float(t) for t in (-C*centers[i]**2,2*C*centers[i],-C)]
    return dict(name=name,N=21,D=D,class_sizes=[1]*21,pair_bounds=pb,pair_extra=extra,zonal=L,minor_deg=max(L,D),box_products=False,reference=167.64162239927044)
