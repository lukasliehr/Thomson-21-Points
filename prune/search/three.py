"""Optional additional sweeps at W=2 M=1 ordered by the most promising initial fits."""
from report import *
import bound

def menu():
 baselines={}
 if Path('../coupled/baseline.log').exists():
  for line in Path('../coupled/baseline.log').read_text().splitlines():
   j,i,_,score,_=line.split()
   baselines[int(j),int(i)]=float(score)
 jobs=[(j,i)for j in reps for i,s in enumerate(reps[j])if signature(j,s)[:2]==(2,1) and not Path(f'first/{j}.{i}.json').exists()]
 return sorted(jobs,key=lambda p:-baselines.get(p,-100.))
def warm(j,i):
 f=Path(f'../coupled/build/base{j}.{i}.npy')
 if f.exists():return np.load(f)
 return seed(j,i)
if __name__=='__main__':
 init();jobs=menu()
 print('jobs',jobs,flush=True)
 bound.seed=warm
 with mp.get_context('fork').Pool(int(os.getenv('WORKERS',2)))as team:team.map(walk,jobs,chunksize=1)
