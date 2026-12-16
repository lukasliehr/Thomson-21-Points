"""Proof that every direction has a product > .806 with some point.
Requires the verified stationary separation t<=.795 for U=167.64162241.
All polynomial arithmetic is rational, then integer directed Bernstein.
"""
from pathlib import Path
from math import comb,lcm
from itertools import product
from flint import fmpq as Q,fmpq_mpoly_ctx
import subprocess,json,sys
if not __debug__:raise SystemExit("use ordinary Python, no -O")
R=fmpq_mpoly_ctx.get(["X","Y","Z"])
X,Y,Z=R.gens(); one=1+0*X
def cheb(t,n):
 b=[one,t]
 while len(b)<n:b.append(2*t*b[-1]-b[-2])
 return b
def leg(t,n):
 b=[one,t]
 for i in range(2,n+1):b.append(((2*i-1)*t*b[-1]-(i-1)*b[-2])*Q(1,i))
 return b
def coefficients(p,deg,up=False):
 # Axiswise power -> Bernstein change of basis as in N16's check.py.
 a=p.to_dict()
 d=lcm(*(int(v.denominator) for v in a.values()))
 v={tuple(map(int,i)): int(q.numerator)*(d//int(q.denominator)) for i,q in a.items()}
 for n in deg:
  D=lcm(*(comb(n,j)for j in range(n+1)))
  B=[[D*comb(i,j)//comb(n,j) for i in range(n+1)]for j in range(n+1)]
  u={}
  for (i,j,k),val in v.items():
   assert 0<=i<=n
   y=u.setdefault((j,k),[0]*(n+1))
   for r in range(i,n+1): y[r]+=B[i][r]*val
  v={(j,k,i):a for (j,k),row in u.items() for i,a in enumerate(row) if a}
  d*=D
 e=48
 while max(map(abs,v.values()))*(1<<e)>(1<<59)*d:e-=1
 assert e>=26
 sign=-1 if up else 1
 return [sign*((sign*v.get(i,0)<<e)//d)for i in product(*(range(n+1)for n in deg))]
def check(P,D,exe):
 deg=[max(map(int,k))for k in zip(P.degrees(),D.degrees())]
 print("degrees",deg,flush=True)
 a=coefficients(P,deg);b=coefficients(D,deg,True)
 data=' '.join(map(str,[z+1 for z in deg]+a+b))
 proc=subprocess.run([exe],input=data,text=True,stdout=subprocess.PIPE,check=True)
 assert proc.stdout.split()[0]=='PASS'
 print(proc.stdout.strip())
def polynomial(file,case=None):
 w=json.loads(Path(file).read_text())
 d=w["d"];assert type(d)==int and d>0
 force=[Q(y,d)for y in w["force"]];zonal=[Q(y,d) for y in w["Z"]]
 assert min(zonal)>=0
 F=[]
 for i,arr in enumerate(w["F"]):
  m=len(w["F"])-i
  assert len(arr)==m and all(len(row)==m for row in arr)
  F.append([[Q(sum(a*b for a,b in zip(row,col)),d*d) for col in arr]for row in arr])
 bound=Q(806,1000) if case is None else Q(795,1000)
 def feat(t):return cheb(2/(1+bound)*(t+1)-1,max(len(force),len(F)))
 def K(u,v,t):
  a,b=feat(u),feat(v)
  p,q=one,t-u*v
  out=0
  for mat in F:
   out+=p*sum(ai*sum(c*bj for c,bj in zip(row,b)) for ai,row in zip(a,mat))
   p,q=q,2*(t-u*v)*q-(1-u*u)*(1-v*v)*p
  return out
 def lam(t):return sum(x*y for x,y in zip(force,feat(t)))
 u=(1+bound)*X-1;v=(1+bound)*Y-1
 # Enlarge downwards by less than 5e-8.
 r0=Q(6403124,10**7)
 assert r0>0 and r0*r0<=2-2*Q(795,1000)
 r=r0+(2-r0)*Z;t=1-Q(1,2)*r*r
 B=Q(167642,1000)
 if case is None:
  A=B/210+2*K(u,v,t)+(K(u,u,one)+K(v,v,one))/20
  A+=2*sum(w*(p+Q(1,20)) for w,p in zip(zonal,leg(t,len(zonal))[1:]))
  P=r*r-r**3*A-lam(u)*(v-t*u)-lam(v)*(u-t*v)
 else:
  mu=Q(w["lambda"],d)
  assert mu>=0
  cut=Q(675,1000)
  cm=Q(8062257,10**7)
  assert r0<cm and cm**2<=2-2*cut<=(cm+Q(1,10**7))**2
  def slot(bit,T):
   a=cm if not bit else r0
   b=2 if not bit else cm+Q(1,10**7)
   l=a+(b-a)*T
   v=1-l*l/2
   return l,v,bit*(v-cut)
  s,u,du=slot(case[0],X);q,v,dv=slot(case[1],Y)
  A=(B-mu*Q(255,1000))/190+2*K(u,v,t)+(K(u,u,one)+K(v,v,one)+mu*(du+dv))/19
  A+=2*sum(w*(p+Q(1,19)) for w,p in zip(zonal,leg(t,len(zonal))[1:]))
  P=s*q*(r*r-r**3*A-lam(u)*(v-t*u)-lam(v)*(u-t*v))
  P+=r**3*(q*(1-lam(u)*(1+u)/2)+s*(1-lam(v)*(1+v)/2))/19
 return P,1+2*u*v*t-u*u-v*v-t*t
if __name__=="__main__":
 check(*polynomial("cap806.json"),"./bern")
 print("Empty cap through product .806 forces E >= 167.642 > 167.64162241")
 for a in ((1,1),(0,1),(0,0)):
  check(*polynomial("pole.json",a),"./bern")
 print("At each root sum (t-.675)_+ < .255")
