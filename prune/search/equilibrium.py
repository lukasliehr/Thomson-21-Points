"""Estimate minimizers in a product domain for selection of the next price tests."""
from report import *
from scipy.optimize import minimize
I,J=np.triu_indices(21,1)
def shape(d,b,base):
 y=base.copy()
 lo,hi=np.asarray(b).T/1.e6
 p=np.array(d.edges)
 opp=np.array(d.opp)
 i,k=I[p],J[p]
 j,l=I[opp],J[opp]
 marked=lo[opp]>=.44
 weak=hi[p]<=.44
 def objective(x):
  lengths=np.linalg.norm(x.reshape(21,3),axis=1)[:,None]
  Y=x.reshape(21,3)/lengths
  T=Y@Y.T
  t=T[I,J];f=1/np.sqrt(2-2*t)
  errs=np.maximum(t-hi,0)+np.minimum(t-lo,0)
  a,u,v=T[i,k],T[i,j],T[k,j]
  w,z=T[i,l],T[k,l]
  D=np.sqrt(np.maximum(.001,1-a*a-u*u-v*v+2*a*u*v));H=np.sqrt(np.maximum(.001,1-a*a-w*w-z*z+2*a*w*z))
  r=u+v-1-a;q=w+z-1-a
  wrong=np.maximum(T[j,l]-a,0)*marked
  support=np.maximum((r/D+q/H)*.25,0)*weak
  val=f.sum()+pen*(errs@errs+wrong@wrong+support@support)
  B=np.zeros((21,21));B[I,J]=f**3+2*pen*errs
  np.add.at(B,(i,k),-2*pen*wrong);np.add.at(B,(j,l),2*pen*wrong)
  for m,t,s,V,R in [(j,u,v,D,r),(l,w,z,H,q)]:
   S=.5*pen*support
   np.add.at(B,(i,k),S*(-1/V-(t*s-a)*R/V**3))
   np.add.at(B,(i,m),S*(1/V-(a*s-t)*R/V**3))
   np.add.at(B,(k,m),S*(1/V-(a*t-s)*R/V**3))
  G=(B+B.T)@Y
  return val,((G-(G*Y).sum(1)[:,None]*Y)/lengths).ravel()
 for pen in [8,100,1500,30000]:
  opt=minimize(objective,y.ravel(),jac=True,method='L-BFGS-B',options=dict(maxiter=760,gtol=1.e-10,ftol=1.e-15))
  y=opt.x.reshape(21,3);y=y/np.linalg.norm(y,axis=1)[:,None]
 return y,opt.fun-167.6416224

def get(j,i,b=None):
 d,z=assignment(j,i)
 if b is None:b=z
 T=np.eye(21);T[I,J]=T[J,I]=template(j)
 u,v=np.linalg.eigh(T)
 y=v[:,-3:]*np.sqrt(u[-3:])
 return shape(d,b,y)

if __name__=='__main__':
 Path('shapes').mkdir(exist_ok=True)
 targets=sum([jobs_for(v)for v in ['R','W','M','4']],[])
 for j,i in targets:
  out=Path('shapes')/f'{j}.{i}.npy'
  if out.exists():continue
  y,gap=get(j,i);T=(y@y.T)[I,J]
  print(j,i,round(gap,7),[(t,int(T[t]*1000))for t in data[j][0].edges if T[t]<.51],flush=True)
  np.save(out,y)
