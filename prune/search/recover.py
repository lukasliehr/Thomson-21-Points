"""Continue incomplete searches by distributing independent unresolved leaf boxes."""
from report import *

def job(item):
 j,i,p=item
 d,b,path=prepare(j,i)
 yfile=Path(f'first/{j}.{i}.npy')
 y=np.load(yfile)if yfile.exists()else seed(j,i)
 for k,q in enumerate(p):
  f=path/('p'+p[:k])
  _,t,v=json.loads(f.read_text());y=np.load(str(f)+'.npy')
  b=branches.children(d,b,t,v)[int(q)]
 sig=signature(j,reps[j][i]);T=template(j);count=0
 start=time.process_time()
 def trial(c,y,q):
  nonlocal count
  if c is None:return
  f=path/('p'+q)
  if f.exists():return
  if count>=int(os.getenv('NODES',32)):return
  count+=1
  leaf,z,val=rawfit(d,c,y,False,refine=True)
  if leaf:
   f.write_text(json.dumps(leaf,separators=(',',':')))
   print('L',j,i,q or '-',round(val,7),round(time.process_time()-start,1),flush=True);return
  if len(q)>=int(os.getenv('DEPTH',18)):
   print('O',j,i,q or '-',round(val,7),round(time.process_time()-start,1),flush=True)
   np.save(str(f)+'.candidate',z)
   return
  _,t,v=rank(d,c,reps[j][i],T)
  np.save(str(f),z);f.write_text(json.dumps(['B',t,v]))
  print('B',j,i,q or '-',t,v,round(val,7),round(time.process_time()-start,1),flush=True)
  for bit,c1 in enumerate(branches.children(d,c,t,v)):trial(c1,z,q+str(bit))
 trial(b,y,p)

def collect(j,i):
 d,b,path=prepare(j,i)
 def visit(c,p):
  if c is None:return ['E']
  f=path/('p'+p)
  if not f.exists():return
  node=json.loads(f.read_text())
  if node[0]!='B':return node
  _,t,v=node
  l,r=branches.children(d,c,t,v)
  a,z=visit(l,p+'0'),visit(r,p+'1')
  if a and z:return node+[a,z]
 node=visit(b,'')
 if node:
  Path(f'first/{j}.{i}.json').write_text(json.dumps(node,separators=(',',':')))
  print('PROPOSAL',j,i,flush=True)
 return node is not None

if __name__=='__main__':
 init();tasks=[]
 for t in sys.argv[1:]:
  if '.'in t:tasks.append(tuple(map(int,t.split('.'))))
  else:tasks+=jobs_for(t)
 jobs=[]
 for j,i in tasks:
  if not Path(f'first/{j}.{i}.json').exists():jobs.extend((j,i,p)for p,c,s in gaps(j,i))
 jobs.sort(key=lambda t:(t[0:2]!=(8,40),-len(t[2])))
 print('tasks',tasks,'jobs',len(jobs),flush=True)
 num=Counter((j,i)for j,i,p in jobs)
 with mp.get_context('fork').Pool(int(os.getenv('WORKERS',2)))as team:
  for t,_ in zip(jobs,team.imap(job,jobs,chunksize=1)):
   rem=t[:2];num[rem]-=1
   if num[rem]==0:collect(*rem)
