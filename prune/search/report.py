from bound import *
from collections import Counter

def jobs_for(tag):
 result=[]
 E=json.loads((src/'energy.json').read_text())
 for j in reps:
  for i,s in enumerate(reps[j]):
   w,m,r,g=signature(j,s)
   if (Path('first')/f'{j}.{i}.json').exists():continue
   if tag=='R' and r!=3:continue
   if tag=='W' and (w+2*m!=5 or r==3):continue
   if tag=='M' and (w!=0 or m!=2):continue
   if tag=='4' and (w!=4 or m):continue
   if tag=='3W' and (w!=3 or m):continue
   if tag=='2G' and g!=2:continue
   if tag=='G' and not(g==2 and w==2 and m==0):continue
   result.append((j,i))
 return sorted(result,key=lambda p:-float(E[str(p[0])][p[1]]))

def gaps(j,i):
 d,b,folder=prepare(j,i)
 result=[]
 def visit(c,p,seq):
  f=folder/('p'+p)
  if c is None:return
  if not f.exists():
   result.append((p,c,seq));return
  node=json.loads(f.read_text())
  if node[0]=='B':
   _,t,v=node
   for k,z in enumerate(branches.children(d,c,t,v)):visit(z,p+str(k),seq+[(t,v)])
 visit(b,'',[])
 return result
if __name__=='__main__':
 for tag in sys.argv[1:]or ['R','W','M','4']:
  jobs=jobs_for(tag)
  print(tag,len(jobs))
  for j,i in jobs:
   print(j,i,[p for p,c,s in gaps(j,i)])
