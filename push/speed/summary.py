"""Check the identical-input benchmark and estimate capacity, not coverage."""
from pathlib import Path
from math import ceil
import re, json, hashlib
if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent
rx=r'shard (\d+) stage (\d+) n (\d+) remaining (\d+) cached 0 CPU search ([\d.]+) check ([\d.]+) wall ([\d.]+)'
def run(path,folder,wall):
    q=re.findall(rx,path.read_text())
    assert len(q)==12
    a=b=t=n=0
    rem=[0,0,0]; end=[]
    for i,k,u,v,x,y,z in q:
        d=folder/f'{int(i):04}'
        meta=json.loads((d/f'{k}.json').read_text())
        data=(d/f'{k}.g6').read_bytes()
        assert meta['n']==int(u) and meta['remaining']==int(v) and len(data)==int(v)*37
        assert hashlib.sha256(data).hexdigest()==meta['output']
        if k=='1':n+=int(u)
        rem[int(k)-1]+=int(v)
        if k=='3':end.append((i,meta['input'],data))
        a+=float(x);b+=float(y);t+=float(z)
    assert 0<wall-t<10 and n==140381
    print(path.name,'n',n,'remaining',rem,'CPU search %.3f check %.3f s; wall %.3f s (%.3f inputs/s)'%(a,b,wall,n/wall))
    return end,(a+b)/n,(a+b)/wall
A,a,v=run(base.parent/'batch/bench20.log',base.parent/'batch/run20',248.482)
B,b,w=run(base/'bench20v2.log',base/'trial',285.781)
assert A==B
print('Identical generator digests and final survivors. CPU savings %.2f%%'%(100*(1-b/a)))
N=36355437
extra=N*181/211452*.576103
residual=ceil(3149774*117/17622+33205663*2/193830)+336
print('Quick first three stages %.3f ms/record %.3f CPU h %.3f wall h at measured rate'%(b*1000,N*b/3600,N*b/w/3600))
print('Allow %.3f extra CPU h in stage 4, estimate %d open afterwards'%(extra/3600,residual))
for s in (w,v,12,16,20,24,32):
    core=N*b+extra
    print('effective CPU %5.2f   screens h %6.2f   budget s/case %.2f (two wall hours reserved)'%(s,core/(s*3600),(s*22*3600-core)/residual))
