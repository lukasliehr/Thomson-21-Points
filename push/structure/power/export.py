"""Turn a sampled SDP solution into N16-style dyadic Gram factors. Recheck using verify.py."""
from search import *
from numpy.polynomial.chebyshev import chebval,chebinterpolate
def export(path):
 raw=np.load(path)
 n,a,b,K,L,st,degree=raw['args'];n,K,L,st,degree=map(int,(n,K,L,st,degree))
 os.environ["COUNT_WIDE"]=str(int(raw.get("wide",0)))
 m=Model(n,a,b,K,str(raw['mode']),L,st,degree)
 x=raw['x']
 gamma=x[m.gamma]
 assert gamma>0
 C=m.C
 x=x/gamma
 bits=49;unit=1<<bits
 def enc(t):return np.rint(unit*np.asarray(t)).astype('int64').tolist()
 def factor(A):
  eig,U=np.linalg.eigh(A)
  return enc(U*np.sqrt(np.maximum(0,eig)))
 matrices=m.matrices(x)
 roots=[factor(M) for M in matrices[:K+1]]
 factors={f'{e}{name}':factor(M) for (e,name),M in zip(m.terms,matrices[K+1:])}
 zonal=enc(np.sqrt(np.maximum(0,x[m.z:m.gamma])))
 c=enc(x[0]+m.U/C+n/C*x[m.z:m.gamma].sum())
 stc=x[1:1+2*st].reshape(2,st)
 approx=[]
 for (lo,hi),lc in zip(((-1,a),(a,b)),stc):
  def f(y):return (lo+hi+(hi-lo)*y)/2
  h=chebinterpolate(lambda y:(1+(1+f(y))*chebval(y,lc))*(2-2*f(y))**(-.5),24)
  q=chebinterpolate(lambda y:(2-2*f(y))**(-1.5),23)
  y=np.linspace(-1,1,10001)
  approx.append(dict(h=enc(h),q=enc(q),ep=enc(1e-10+1.1*max(abs((1+(1+f(y))*chebval(y,lc))*(2-2*f(y))**(-.5)-chebval(y,h)))),er=enc(1e-10+1.1*max(abs((2-2*f(y))**(-1.5)-chebval(y,q))))))
 out=dict(n=n,dmax=int(raw.get('dmax',6)),theta=str(a),cap=str(b),scale=bits,roots=roots,noncontact=m.neg,zonal=zonal,
          st=enc(stc),factors=factors,approx=approx,constant=c,linear=enc(m.goal/gamma),name=m.mode,weight=enc(.004/gamma),power=m.pow,htarget=m.target,hmult=enc(.004*x[-1]))
 Path(path).with_suffix('.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':
 for path in sys.argv[1:]:export(path)
