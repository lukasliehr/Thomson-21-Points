"""Refine unresolved product boxes in the order suggested by a feasible approximate shape."""
from recover import *
import recover
from equilibrium import I,J,get
def ordering(d,b,S,_):
 j=d.j;i=reps[j].index(S)
 path=Path(f'shapes/{j}.{i}.npy')
 if not path.exists():
  x,gap=get(j,i);np.save(path,x)
 x=np.load(path);T=(x@x.T)[I,J]
 marks={d.edges[d.inc[t][0]]for t in S if t not in d.edges}
 pool=[]
 for t in d.edges:
  l,h=b[t]
  levels=[(535000,0),(570000,2),(603000,4),(630000,6),(650000,7)]
  if t in marks:levels=[(480000,3),(510000,4)]
  if t in S:levels=[(390000,3.8),(415000,5)]
  for v,k in levels:
   if not l+11000<v<h-11000:continue
   if k==0 and l>=510000:continue
   if k==2 and l>=550000:continue
   cost=k+.2*T[t]+(2.5 if T[t]>.645 else 0)+(3 if T[t]>.68 else 0)
   pool.append((cost,t,v))
 return min(pool)
def run():
 init();recover.rank=ordering
 tasks=[tuple(map(int,t.split('.')))for t in sys.argv[1:]]
 jobs=[(j,i,p)for j,i in tasks for p,z,seq in gaps(j,i)]
 with mp.get_context('fork').Pool(int(os.getenv('WORKERS',2)))as pool:
  pool.map(job,jobs,chunksize=1)
 for j,i in tasks:collect(j,i)
if __name__=='__main__':run()
