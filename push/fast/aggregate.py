"""Audit all checkpoint digests, counts and transitions. Use mass.py --verify for inequality replay."""
from pathlib import Path
import argparse, numpy as np
import mass as m
if not __debug__:raise RuntimeError('Assertions required')
p=argparse.ArgumentParser()
p.add_argument('--output',type=Path,required=True)
p.add_argument('--min-degree',type=int,choices=[6,7,8],default=7)
p.add_argument('--chunk',type=int,default=256)
p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=1000)
p.add_argument('--source')
a=p.parse_args()
m.MINDEG=a.min_degree;m.CHUNK=a.chunk
assert 0<=a.start<a.stop<=m.PARTS and a.chunk>0
key=m.version()
shards=[a.start]if a.source else range(a.start,a.stop)
counts=np.zeros(3,dtype=np.int64)
stages=np.zeros((4,3),dtype=np.int64)
cpu=np.zeros((3,2))
final=[]
for j in shards:
    d=a.output/f'{j:04}'
    rows,profile,h=m.inputs(j,a.source)
    counts+=profile
    stages[0]+=np.bincount(m.domain(rows),minlength=9)[6:9]
    for k in (1,2,3):
        stride=min(a.chunk,(256,16,2)[k-1]);out=[]
        for i,start in enumerate(range(0,len(rows),stride)):
            piece=rows[start:start+stride].tobytes()
            z=m.load(d/f'{k}-{i:04}.json')
            assert z['key']==key and z['source']==m.digest(piece) and z['n']*37==len(piece)
            b=z['remaining'].encode('ascii')
            assert len(b)%37==0 and z['sha']==m.digest(b)
            it=iter(piece.splitlines(keepends=True))
            assert all(rec in it for rec in b.splitlines(keepends=True))
            out.append(b);cpu[k-1]+=z['search'],z['check']
        remain=b''.join(out)
        assert m.load(d/f'{k}.json')==dict(key=key,shard=j,input=h,census=profile,n=len(rows),remaining=len(remain)//37,output=m.digest(remain))
        assert (d/f'{k}.g6').read_bytes()==remain
        rows=np.frombuffer(remain,'u1').reshape(-1,37)
        stages[k]+=np.bincount(m.domain(rows),minlength=9)[6:9]
    final.append(remain)
if len(shards)==1000:assert list(counts)==[1174,3149774,33205663]
print('Shards',len(shards),'census',counts,'maximum degrees 6, 7, 8')
print('Survivors by stage\n',stages,'\nCPU seconds (fit, check)\n',cpu.round(3))
dest=a.output/f'open-{shards[0]:04}-{shards[-1]+1:04}.g6'
m.write(dest,b''.join(final))
print('Open file',dest,'SHA-256',m.file_digest(dest))
