from probe import *
from collections import Counter

def signature(j,S):
 d,_,_=data[j]
 weak=[t for t in S if t in d.edges]
 marks=[t for t in S if t not in d.edges]
 r=set(d.edges)-set(weak+[d.edges[d.inc[t][0]]for t in marks])
 g=set(S)^set(d.edges)
 def n(x):return sum(sum(i in pairs[t]for t in x)==4 for i in range(21))
 return len(weak),len(marks),n(r),n(g)

def solver(job):
 j,i=job; d,b=assignment(j,i);x=seed(j,i)
 S=reps[j][i];a=signature(j,S)
 stem=Path('first')/f'{j}.{i}'
 if stem.with_suffix(f'.{i}.json').exists():return
 start=time.process_time();best=-1.e6
 for s in [(0,0,1000,880,380),(0,0,0,1540,1280),(0,0,0,0,2400)]:
  x,r,v=fitbox(d,b,x,s,2)
  print(j,i,*a,s[-1],round(r,8),round(v,8),round(v-r,7),round(time.process_time()-start,1),flush=True)
  if v>best:np.save(str(stem),x);best=v
  if v>0:
   Path(str(stem)+'.json').write_text(json.dumps(['H',100,fit.vector(x).tolist()]));return
  if v<-.009:break
def tasks():
 E=json.loads((src/'energy.json').read_text())
 items=[]
 for j in reps:
  for i,s in enumerate(reps[j]):
   w,m,r,g=signature(j,s);gap=167.6416224-float(E[str(j)][i])
   if (j,i)in ((3,212),(3,213)):continue
   if r==3 or w+2*m>=5 or gap<.0055:
    items.append((r!=3,w+2*m<5,gap,j,i))
 return [(j,i)for *_,j,i in sorted(items)]
if __name__=='__main__':
 Path('first').mkdir(exist_ok=True)
 kernel.init();kernel.init_fine();fit.setup()
 print('jobs',len(tasks()),flush=True)
 with mp.get_context('fork').Pool(int(os.getenv('WORKERS',4)))as team:team.map(solver,tasks(),chunksize=1)
