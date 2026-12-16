"""Cross-check the small intersection by graph isomorphisms, allowing generator relabels."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'core'))
from index import cl,sig
import tarfile,subprocess
import numpy as np
root=Path(__file__).resolve().parents[1]
def select(raw):
    B=np.frombuffer(raw,'u1').reshape(-1,37)
    bits=np.unpackbits((B[:,1:-1]-63)[:,:,None],axis=-1)[:,:,2:].reshape(len(B),210)
    A=np.zeros((len(B),21,21),dtype='i1')
    A[:,*np.tril_indices(21,-1)]=bits
    d=(A+A.transpose(0,2,1)).sum(1)
    return B[(d.max(1)==7)&((d==7).sum(1)==1)].tobytes().splitlines()
with tarfile.open(root.parent/'spectral/graphs.tar.xz','r:xz') as ar:
    one=ar.extractfile('tri7.g6').read().splitlines()
pending=set((root/'one/bits/open.g6').read_bytes().splitlines())
with tarfile.open(root/'fast/sample.tar.xz','r:xz') as ar:stress=select(ar.extractfile('ten7.g6').read())
six=[]
for j in [89,337,585,833,257,742]:
    data=subprocess.run(['./tri','-c4g','21',f'{j}/1000'],capture_output=True,check=True).stdout
    six+=select(data)
assert len(six)==105 and len(stress)==66
pool={}
for r in one:
    a=cl.g6(r)
    pool.setdefault(sig(a),[]).append((r,a))
seen=set()
for r in six+stress:
    a=cl.g6(r)
    hits=[k for k,x in pool[sig(a)]if next(cl.maps(a,x),None)]
    assert len(hits)==1 and hits[0]not in seen
    seen.add(hits[0])
print('Checked',len(seen),'distinct overlaps with the complete one-seven stratum. Also present in final 88:',len(seen&pending))
print('Indices',sorted(one.index(r)for r in seen&pending))
