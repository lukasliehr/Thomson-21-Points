"""Find common subgraphs missing only a few representatives."""
from pathlib import Path
import sys,json,itertools
here=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(here.parent))
from coupled.residual import maps,data,rec,slot,pairs,selection,chart,star,C,label
from collections import Counter
import itertools
kv={tuple(map(tuple,maps[k]['R'])):k for k in json.load(open(here/'live.json'))['map_indices']}
d=data[8][0];p=rec['permutations']['8']
T=[(a,b)for a,b in pairs if slot(p[a],p[b])in d.edges]
rows=iter((here/'build/common.txt').read_text().splitlines());opts={}
for _ in kv:
 k,n=map(int,next(rows).split())
 a=set()
 for i in range(n):
  key=int(next(rows).split()[0])
  if key.bit_count()<=5:a.add(key)
 opts[k]=a
names={(j,i):kv[tuple(map(tuple,maps[label[j,i]]['R']))]for j,i in selection}
count=Counter(names.values())
opp=[]
for a,b in T:
 opp.append(sum(1<<l for l,(x,y)in enumerate(T)if len(set([x,y,a,b]))==3 and all(tuple(z)in T for z in itertools.combinations(sorted({x,y,a,b}),2))))
reg={0}
for k in opts:
 reg.update({a|b for a in reg for b in opts[k]if (a|b).bit_count()<=5})
def valid(z):
 return all(not z&opp[i]for i in range(57)if z>>i&1) and all(sum(k in e for i,e in enumerate(T) if not z>>i&1)>=4 for k in range(21))
scores=[]
for z in reg:
 un={k for k in opts if not any(z&a==a for a in opts[k])}
 if valid(z):scores.append((sum(count[k]for k in un),sorted(un),[e for i,e in enumerate(T)if z>>i&1]))
for q in range(5,2,-1):
 tests=[p for p in scores if len(p[-1])==q]
 print(57-q,sorted(tests)[:4])
 if tests:print([(j,i,k)for (j,i),k in names.items()if k in min(tests)[1]])
hits=[[row[2],row[1]]for row in sorted(scores)if row[0]==1 and row[1]==[52]]
print(len(hits),'single removals')
(here/'build/select52.json').write_text(json.dumps(hits,separators=(',',':')))
