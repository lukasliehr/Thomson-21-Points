"""Numerical, restartable subdivision. Every accepted vector needs independent verification."""
from early import *

def init():
 os.environ['FITTER']=str(root/(os.getenv('FIT','plain')+'.so'))
 fit.setup();kernel.init();kernel.init_fine()
def prepare(j,i):
 d,b=assignment(j,i)
 path=Path(f'search/{j}.{i}');path.mkdir(parents=True,exist_ok=True)
 return d,b,path
def rawfit(d,b,y,first=False,refine=False):
 best=-10.;z=y
 schedules=[(0,0,350,380,100),(0,0,500,700,400)]if not first else [(0,0,850,850,500),(0,0,0,1200,900)]
 if refine:schedules+=[(0,0,0,1400,1300)]
 for step,schedule in enumerate(schedules):
  u,r,f=fitbox(d,b,y,schedule)
  if r>best:best=r;z=u
  if r<-.0025:break
  y=z
  if not step and r<.0005:continue
  if r<-.00075:continue
  x=fit.vector(u)
  for high,cap in ([(False,0 if r>.006 else 130),(True,95)]if r>.0011 else [(True,120)]):
   val=d.score(b,x,cap,high)
   if val>0:return ['H'if high else 'L',cap,x.tolist()],u,val/2**52
   if val/(int(x[991])*2**28)<-.0024:break
 return None,z,best
def rank(d,b,S,T):
 marks=[d.edges[d.inc[t][0]]for t in S if t not in d.edges]
 opts=[]
 for t in d.edges:
  l,h=b[t]
  if t in S:values=[(.397,3.8),(.42,6)]
  elif t in marks:values=[(.50,1.9),(.47,3.6),(.56,7)]
  else:values=[(.50 if T[t]<.55 else .53 if T[t]<.665 else .56,0),(.58,2),(.615,4),(.65,5.5)]
  for v,k in values:
   w=round(v*1e6)
   if l+14500<w<h-14500:
    opts.append((k+T[t]+(1.7 if T[t]>.66 else 0.),t,w))
 return min(opts)
def walk(job):
 j,i=job
 srcfile=Path(f'first/{j}.{i}.json')
 if srcfile.exists():return True
 d,b,path=prepare(j,i)
 S=reps[j][i];T=template(j)
 yfile=Path(f'first/{j}.{i}.npy')
 y=np.load(yfile)if yfile.exists()else seed(j,i)
 count=closed=0;limit=int(os.getenv('NODES',26))
 t0=time.process_time()
 def visit(c,y,p):
  nonlocal count,closed
  if c is None:return ['E']
  fn=path/('p'+p)
  if fn.exists():
   node=json.loads(fn.read_text())
   if node[0]!='B':return node
   _,t,v=node;z=np.load(str(fn)+'.npy')
  else:
   if count>=limit:return
   count+=1
   leaf,z,r=rawfit(d,c,y,not p)
   if leaf:
    closed+=1
    print(j,i,p or '-',leaf[0],round(r,7),round(time.process_time()-t0,2),flush=True)
    fn.write_text(json.dumps(leaf,separators=(',',':')))
    return leaf
   if len(p)>=int(os.getenv('DEPTH',10)):
    print(j,i,p,'O',round(r,7),flush=True);return
   _,t,v=rank(d,c,S,T)
   print(j,i,p or '-','B',t,v,round(r,7),flush=True)
   np.save(str(fn)+'.npy',z);fn.write_text(json.dumps(['B',t,v]))
  l,h=branches.children(d,c,t,v)
  a=visit(l,z,p+'0');b=visit(h,z,p+'1')
  if a and b:return ['B',t,v,a,b]
 tree=visit(b,y,'')
 if tree:srcfile.write_text(json.dumps(tree,separators=(',',':')))
 print('DONE',j,i,closed,count,'pass'if tree else 'open',round(time.process_time()-t0,2),flush=True)
 return bool(tree)
if __name__=='__main__':
 init();jobs=[t for t in tasks()if signature(t[0],reps[t[0]][t[1]])[2]==3]
 if sys.argv[1:]:jobs=[tuple(map(int,x.split('.')))for x in sys.argv[1:]]
 with mp.get_context('fork').Pool(int(os.getenv('WORKERS',4)))as team:team.map(walk,jobs,chunksize=1)
