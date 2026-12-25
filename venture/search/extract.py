"""Numerical repair and orbit compression of a higher-degree proposal."""
from degree import *
sys.path.insert(0,str(Path.cwd().parent))
import codec,lzma
def extract(src,name,steps,eps):
 caps()
 cfg=json.load(open(src+'.json'));cfg['name']=name
 compact_classes()
 m,f,h=build(cfg,group)
 z=np.load(src+'.npy')
 print('saved value',f.f0-z@f.b,'residual',np.linalg.norm(f.c-f.A.T@z),'largest variable',max(abs(z)),flush=True)
 for i in range(int(steps)):
    znew=improve(f,h,z,1,float(eps))
    np.save(name+'.'+str(i)+'.npy',znew)
    print(i,'repaired value',f.f0-znew@f.b,'residual',np.linalg.norm(f.c-f.A.T@znew),flush=True)
    z=znew
    if np.linalg.norm(f.c-f.A.T@z)<1.e-12:break
 v,ps=f.recons(z)
 print('model mismatch',np.linalg.norm(m.BF@v + m.BP@ps - m.rhs),flush=True)
 fs=certlib.factors_from_solution(m,ps,0)
 fc=certlib.floatcert(m,cfg,certlib.shares_of(m,v),fs)
 certlib.write_cert(fc,name+'.cert.json.gz',48)
 del f,h,m,fs,fc
 obj=json.load(gzip.open(name+'.cert.json.gz'))
 ct=codec.pack(obj,group,5.e-7,41)
 with lzma.open('../'+name+'.xz','wt',preset=3)as out:json.dump(ct,out,separators=(',',':'))
if __name__=='__main__':extract(*sys.argv[1:])
