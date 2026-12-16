"""Optional T-domain helper. Bounds are integers in millionths.

adj is an array of 21 bitsets, one zero-diagonal adjacency mask per vertex.
Call only on 4-connected geodesic completions satisfying the assumptions in
PROOF.md. If the pentagon count is unknown the two cases are combined.
"""
def bounds(adj,u,v,H=None):
    if H is None:
        a,b=bounds(adj,u,v,0)
        c,d=bounds(adj,u,v,1)
        return min(a,c),max(b,d)
    assert H in (0,1) and u!=v
    if adj[u]>>v&1:return 299272,791500
    mask=adj[u]&adj[v]
    c=mask.bit_count()
    if not c:return -1000000,20000
    if c>4:return 1,0
    common=[x for x in range(21) if mask>>x&1]
    sub=[(mask&adj[x]).bit_count() for x in common]
    r=sum(sub)//2
    i=sub.count(0)
    if i>=3:return 1,0
    n=2*(c-1)-r
    top=(545800,534500)[H]
    # A Cauchy bound against the sum of common neighbors.
    gram=c*1000000+2*r*791500+(c*(c-1)-2*r)*top
    low=(2*c*c*299272**2)//gram-1000000
    if r:low=max(low,(-696000,-707000)[H])
    else:top=min(top,440000)
    if i:top=min(top,((388000,334000),(398000,351000))[H][i-1])
    if c>=3:top=min(top,(485000,460000)[H])
    if c==4:top=min(top,(400000,380000)[H])
    if n>=2:low=max(low,-730000)
    if n>=3:low=max(low,-454000)
    if n>=4:low=max(low,(230000,290000)[H])
    return low,top

if __name__=="__main__":
    # Smoke test, using the approximate display data only.
    import json
    from fractions import Fraction
    from pathlib import Path
    record=json.loads((Path(__file__).resolve().parents[2]/'data'/'graph.json').read_text())
    adj=[sum(int(x)<<i for i,x in enumerate(row)) for row in record['adjacency']]
    pairs=0
    for orbit in record['pair_orbits']:
        val=Fraction(orbit['t'])*10**6
        for u,v in orbit['entries']:
            lo,hi=bounds(adj,u,v,0)
            assert lo<=val<=hi,(u,v,val,lo,hi)
            pairs+=1
    assert pairs==210
    print('Accepted 210 displayed candidate products')
