"""Count specific degree patterns in the six generator streams and the stress sample."""
from pathlib import Path
import numpy as np,subprocess,tarfile,hashlib
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent
def count(data):
    B=np.frombuffer(data,'u1').reshape(-1,37)
    bits=np.unpackbits((B[:,1:-1]-63)[:,:,None],axis=-1)[:,:,2:].reshape(len(B),210)
    A=np.zeros((len(B),21,21),dtype='i1')
    A[:,*np.tril_indices(21,-1)]=bits
    d=(A+A.transpose(0,2,1)).sum(1)
    assert np.all((d>=4)&(d<=8))
    return Counter('max8' if a==8 else str(b) for a,b in zip(d.max(1),(d==7).sum(1)))
total=Counter()
for j in [89,337,585,833,257,742]:
    data=subprocess.run(['./tri','-c4g','21',f'{j}/1000'],capture_output=True,check=True).stdout
    profile=count(data);total+=profile
    print(j,sorted(profile.items()),hashlib.sha256(data).hexdigest())
print('Total',sorted(total.items()))
assert total['max8']==193830 and sum(total.values())-total['0']==211452
with tarfile.open(base/'../fast/sample.tar.xz','r:xz') as ar:
    stress=b''.join(ar.extractfile(f'ten{d}.g6').read()for d in [7,8])
print('Stress',sorted(count(stress).items()))
