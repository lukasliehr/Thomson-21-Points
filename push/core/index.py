"""Recognize the triangulations adjacent to the central configuration."""
import sys,itertools,json,math
from pathlib import Path
here=Path(__file__).resolve().parent
tree=here.parents[1]
sys.path.insert(0,str(tree/'classification'))
# Classification code imports the bridge checker under the name check.
import importlib.util
spec=importlib.util.spec_from_file_location('classify',tree/'classification'/'check.py')
cl=importlib.util.module_from_spec(spec);spec.loader.exec_module(cl)
from check import A,ctx,data,T
if not __debug__:raise SystemExit('enable assertions')
ctx.prec=220
p=list(itertools.combinations(range(21),2))
Z=data('saddle.txt');g=Z*T(Z)
forced={e for e in p if g[e[0],e[1]]>A('.56')}
possible={e for e in p if g[e[0],e[1]]>A('.32')}
swing=sorted(possible-forced)
assert len(forced)==52 and len(swing)==10
quad=[q for q in itertools.combinations(range(21),4) if set(itertools.combinations(q,2))<=possible]
assert len(quad)==5
links=[tuple(e for e in itertools.combinations(q,2) if e in swing)for q in quad]
assert all(len(j)==2 and len(set(j[0]+j[1]))==4 for j in links)
assert sorted(e for row in links for e in row)==swing
rim=set(e for q in quad for e in itertools.combinations(q,2))&forced
assert all(g[i,j]>A('.44')+A('.13448')for i,j in forced)
assert all(g[i,j]>A('.5458')+A('.13448')for i,j in rim)
assert all(g[i,j]+A('.13448')<A('.299272') for i,j in set(p)-possible)
def adj(entries):
 a=[set()for _ in range(21)]
 for i,j in entries:a[i].add(j);a[j].add(i)
 return a
def g6(a):
 bits=''.join('1' if i in a[j] else '0' for j in range(21)for i in range(j))
 return 'T'+''.join(chr(63+int(bits[i:i+6],2))for i in range(0,len(bits),6))
def sig(a):
 return tuple(sorted((len(n),tuple(sorted(len(a[i])for i in n)))for n in a))
def read(file):
 return [cl.g6(r)for r in (tree/file).read_bytes().splitlines()]
exact=read('hinges/after.g6')
left=read('push/hard/left.g6')
d6=read('push/six/r4.g6')
index={}
for i,x in enumerate(d6):index.setdefault(sig(x),[]).append((i,x))
def identify(a,b):
 return next(((i,x)for i,t in enumerate(b)if sig(t)==sig(a)for x in cl.maps(a,t)),None)
def info(a,masks):
 return {'graph6':g6(a),'masks':masks,'maxdeg':max(map(len,a)),'36':identify(a,exact),'remaining':identify(a,left),'d6':next(((i,p)for i,x in index.get(sig(a),[])for p in cl.maps(a,x)),None)}
if __name__=='__main__':
 gr=adj(forced)
 print('Aut(core)',len(list(cl.maps(gr,gr))),'links',links)
 groups=[]
 for mask in itertools.product(range(2),repeat=5):
  a=adj(forced|{e[x]for x,e in zip(mask,links)})
  assert sum(len(a[i]&a[j])for i,j in p if j in a[i])==114
  key=''.join(map(str,mask))
  for x,M in groups:
   if sig(x)==sig(a) and next(cl.maps(a,x),None):
    M.append(key);break
  else:groups.append((a,[key]))
 results=[info(A,M)for A,M in groups]
 print('T classes',len(results))
 for t in results: print(t['masks'],t['maxdeg'],*[t[k][0] if t[k]else '-' for k in ['36','remaining','d6']])
 out=json.dumps(results,indent=1)+'\n'
 if '--generate' in sys.argv:(here/'classes.json').write_text(out)
 else:assert (here/'classes.json').read_text()==out
