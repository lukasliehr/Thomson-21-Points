"""Reorder the complete zero and one-seven generator stream into the two old groups."""
from pathlib import Path
import numpy as np,hashlib
if not __debug__:raise SystemExit('enable assertions')
b=Path('small.g6').read_bytes()
assert hashlib.sha256(b).hexdigest()=='2bc9f64fe9278fac699a569b6247b6af0459eb1f28b98f2f639a0e692a98df94'
B=np.frombuffer(b,'u1').reshape(-1,37)
assert np.all((B[:,0]==84)&(B[:,-1]==10))
bits=np.unpackbits((B[:,1:-1]-63)[:,:,None],axis=-1)[:,:,2:].reshape(len(B),210)
A=np.zeros((len(B),21,21),dtype='i1')
A[:,*np.tril_indices(21,-1)]=bits
d=(A+A.transpose(0,2,1)).sum(1)
assert np.all((d>=4)&(d<=7)) and np.all(d.sum(1)==114)
w=(d==7).sum(1)
assert np.bincount(w).tolist()==[1174,18337]
out=B[w==0].tobytes()+B[w==1].tobytes()
assert hashlib.sha256(out).hexdigest()=='bdc9fe246d91390bb9610a5ff459a62daf8f5bf5fae3a06b14840e57deecab6e'
Path('base.g6').write_bytes(out)
print('Two groups of sizes 1174 and 18337 confirmed')
