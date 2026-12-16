"""Recompute the resource model from measured shards. These are projections."""
import re, json, math, sys, hashlib
from pathlib import Path
from collections import Counter
if not __debug__: raise RuntimeError('Assertions required')
root=Path(__file__).resolve().parent
logs=(root/'bench20.log').read_text()
rx=r'shard (\d+) stage (\d+) n (\d+) remaining (\d+) cached 0 CPU search ([\d.]+) check ([\d.]+) wall ([\d.]+)'
items=re.findall(rx,logs)
assert len(items)==12
N=3149774+33205663
times=[0.0,0.0,0.0]
n=0;z=0
for i,k,a,b,x,y,t in items:
    if k=='1':n+=int(a)
    if k=='3':z+=int(b)
    times[0]+=float(x);times[1]+=float(y);times[2]+=float(t)
    base=root/'run20'/f'{int(i):04}'
    log=json.loads((base/(k+'.json')).read_text())
    out=(base/(k+'.g6')).read_bytes()
    assert log['n']==int(a) and log['remaining']==int(b) and len(out)==37*int(b) and hashlib.sha256(out).hexdigest()==log['output']
total=248.482 # shell time including initialization, generator calls and worker startup
assert 0<=total-times[-1]<10
cpu=times[0]+times[1]
print('20 workers',n,'remaining',z,'CPU sec (fit,check)',[round(t,3)for t in times[:2]],'wall',total,'effective CPU',round(cpu/total,3))
print('Throughput',round(n/total,3),'per s. First 3 stages on',N,':',round(N*total/n/3600,3),'wall h at observed throughput; CPU h',round(N*cpu/n/3600,3))
size=0;remaining=(root/'remaining.g6').read_bytes().splitlines(keepends=True)
pool=[];profs=Counter();lefts=Counter()
stages=[0]*3
for i in [89,337,585,833,257,742]:
    if i==742:
        text=(root.parent/'fast/logs/shard742.log').read_text()
        rows=(root.parent/'fast/shard742-left.g6').read_bytes()
    else:
        text=(root/f'audit{i}.log').read_text()
        rows=(root/('p21'if i==257 else 'run20')/f'{i:04}'/'3.g6').read_bytes()
    assert hashlib.sha256(rows).hexdigest()==text.strip().split()[-1]
    census=list(map(int,re.search(r'census \[\s*(\d+)\s+(\d+)\s+(\d+)\]',text).groups()))
    profiles=[list(map(int,p))for p in re.findall(r'\[\s*(\d+)\s+(\d+)\s+(\d+)\]',text.split('Survivors by stage')[1].split('CPU seconds')[0])]
    assert len(profiles)==4 and profiles[0]==census and len(rows)==37*sum(profiles[-1])
    for s in range(3):stages[s]+=sum(profiles[s+1])
    profs[7]+=census[1];profs[8]+=census[2]
    selected=[]
    for row in rows.splitlines(keepends=True):
        if row in remaining:
            selected.append(row)
            deg=[0]*21
            for j in range(21):
                for v in range(j):
                    q=j*(j-1)//2+v
                    if (row[1+q//6]-63)>>(5-q%6)&1:deg[v]+=1;deg[j]+=1
            lefts[max(deg)]+=1
    print('Shard',i,'count',sum(census),'phase 3',len(rows)//37,'phase 4',len(selected))
    size+=sum(census);pool.extend(rows.splitlines(keepends=True))
assert b''.join(pool)==(root/'union.g6').read_bytes() and len(set(pool))==len(pool)
assert [r for r in pool if r in remaining]==remaining
print('Complete shards',size,'after stages',stages+[len(remaining)],'input by max degree',dict(profs),'left by max degree',dict(lefts))
residual=math.ceil(3149774*lefts[7]/profs[7]+33205663*lefts[8]/profs[8])+336
extras=stages[-1]/size*N*.576103
print('Stage-4 estimate CPU h',round(extras/3600,3),'projected open including degree six',residual)
for slots in [cpu/total,16,20,24,32]:
    core=N*cpu/n+extras
    remain=slots*22*3600-core
    print('effective CPU %5.2f  screens h %6.2f  remaining s/case %.2f (two wall hours reserved)'%(slots,core/(slots*3600),remain/residual))
