"""Write the rounded cap factors. Never imported by the verifier."""
from pathlib import Path
import numpy as np,sys,json
import dense
w=np.load(sys.argv[1])
x=w["x"]; K,L,n=map(int,(w["K"],w["L"],w["force"]))
pole="pole" in sys.argv[1]; offset=1+n+pole;res=[];d=2**36
def enc(y):return np.rint(y*d).astype(np.int64).tolist()
for k in range(K+1):
 m=K+1-k
 q=dense.Semidefinite(m,offset)
 a,v=np.linalg.eigh(q.mat(x[q.sl]))
 res.append(enc(v*np.sqrt(np.maximum(a,0))))
 offset=q.sl.stop
zonal=enc(np.maximum(x[offset:],0))
while zonal[-1]==0:zonal.pop()
Path(sys.argv[2]).write_text(json.dumps({"d":d,"lambda":int(enc(x[1+n])) if pole else 0,"force":enc(x[1:n+1]),"F":res,"Z":zonal},separators=(',',':'))+"\n")
