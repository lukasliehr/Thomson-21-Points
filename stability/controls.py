"""Check the integer stopping tests against the reference tables and family envelopes."""
from verify import *
import argparse
parser=argparse.ArgumentParser()
parser.add_argument('--export',action='store_true')
args=parser.parse_args()
def floor(x):
    return int(x.lower().floor().unique_fmpz())
def center(e):
    v=floor(10**12*Z[e]+A('.5'))
    assert abs(Z[e]*10**12-v)<1
    return v
gset=[[[*e,center(e)] for e in part] for part in groups]
item=dict(groups=gset,widths=widths,floors=floors)
text=json.dumps(item,separators=(',',':'))+'\n'
path=here/'criteria.json'
if args.export:path.write_text(text)
else:assert path.read_text()==text
import screen
def box(G):
    return [[floor(G[e]*10**6),-floor(-G[e]*10**6)] for e in pairs]
tau=[1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6]
Q0={e:P[tuple(sorted(tau[i] for i in e))] for e in pairs}
other=gram(tree/'push/stationary/second.txt')
for G,name in [(P,'P'),(Q0,'tauP'),(Z,'Z'),(other,'second table')]:
    hits=screen.scores(box(G))
    print(name,hits)
    if G is other: assert hits==[]
    else: assert set(hits)==set(widths)|{'aggregate','floors'}
assert not screen.scores(chart['envelope'])
for j,v in chart['intervals'].items():
    assert not screen.scores(v)
    y=box(Z)
    # Use Z-width constraints on just the 24 spokes, all other entries unchanged.
    z=[u if e in star else w for e,u,w in zip(pairs,y,v,strict=True)]
    assert 'uniform' in screen.scores(z) and 'floors' in screen.scores(z)
print('PASS. All full family envelopes remain inconclusive. The 24-spoke controls pass.')

from exterior import data,branch,slot
count=0
for j,row in data.items():
    for i,(u,v,x) in enumerate(row['coarse']):
        trial=branch(int(j),i)
        assert trial and trial[slot[u,v]][1]<=x
        assert all(trial[slot[a,b]][0]>=trial[slot[u,v]][0]+r-x for a,b,r in row['combined'])
        count+=1
assert count==39
print('PASS. All 39 extremal branches have nonempty propagated intervals.')
