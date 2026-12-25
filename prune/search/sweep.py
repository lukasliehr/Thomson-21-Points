"""Prioritize the exact one-crossing assignments with higher constrained trial values."""
from shaped import *
import bound

def launch(t):
    j,i=t
    alt=Path(f'../coupled/build/tree{j}-{i}/closed')
    if alt.exists():return False
    return walk(t)

def menu():
    with Path('priority.log').open()as f:
        source=[line.split()[:5]for line in f]
    scores=[(int(w),float(e),int(j),int(i))for j,i,w,e,n in source if float(e)>=float(os.getenv('MIN','0.009'))]
    jobs=[(j,i)for w,e,j,i in sorted(scores,reverse=True) if not Path(f'first/{j}.{i}.json').exists()]
    if 'LOW' in os.environ:jobs=[(j,i)for j,i in jobs if signature(j,reps[j][i])[0]<2]
    else:jobs=[(j,i)for j,i in jobs if signature(j,reps[j][i])[0]==2]
    return jobs
def cached(j,i):
    f=Path(f'../coupled/build/base{j}.{i}.npy')
    if f.exists():return np.load(f)
    return seed(j,i)
if __name__=='__main__':
    init();bound.rank=ordering;bound.seed=cached
    jobs=menu();print('jobs',jobs,flush=True)
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS',2)))as pool:pool.map(launch,jobs,chunksize=1)
