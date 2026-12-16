"""Independent integer replay of conditional weak and crossing exclusions."""
from pathlib import Path
import sys,os,ctypes as ct,lzma,json,time,multiprocessing as mp,hashlib
from orbits import edges,adj,orbits
here=Path(__file__).resolve().parent
tree=here.parent
sys.path.insert(0,str(tree/'difficult'))
import importlib.util
spec=importlib.util.spec_from_file_location('difficult_check',tree/'difficult'/'check.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
from price import run
if not __debug__ or sys.byteorder!='little':raise RuntimeError('Assertions required on little endian')
rows=(tree/'compact/open.g6').read_bytes().splitlines(keepends=True)
assert len(rows)==25 and hashlib.sha256(b''.join(rows)).hexdigest()=='618e865a6a41eef139fd992296f9b0c7746319c78c79273fc214b2790d3cb18f'
orb=[orbits(r)for r in rows]
def mark(r,e):
    a=adj(r);E=edges(r)
    i,j=E[e];p,q=sorted(a[i]&a[j])
    U=a[p]&a[q]
    assert p not in a[q] and i in U and j in U
    if len(U)>=4 or any(not(a[k]&U)for k in U):return None
    vv={i,j,p,q}
    ff=[k for k,(u,v)in enumerate(E)if u in vv and v in vv]
    assert len(ff)==5
    return ff
def task(args):
    j,e,x,kind,old=args
    s=time.process_time()
    r=rows[j];fixed=old.copy()
    if kind=='M':
        c.lib.setmark(e)
        for k in mark(r,e):fixed[k]=1
    else:
        c.lib.setmark(-1)
        if e>=0:
            assert fixed[e]==0
            fixed[e]=2
    v=c.assess(r,x,b'')
    assert run(c.faces(r),[v],fixed)[0],(kind,j,e)
    return time.process_time()-s
def inputs(name,kind,old):
    raw=lzma.decompress((here/(name+'.xz')).read_bytes())
    size=2+1334*4
    assert len(raw)%size==0
    selected=set()
    for i in range(0,len(raw),size):
        j=raw[i];e=raw[i+1]-int(kind=='W')
        assert 0<=j<25 and -1<=e<57 and (e==-1 or e in orb[j]) and (j,e)not in selected
        assert e!=-1 or kind=='W'
        selected.add((j,e))
        yield (j,e,raw[i+2:i+size],kind,old[j])
def phase(name,kind,old):
    jobs=list(inputs(name,kind,old))
    t=time.monotonic()
    cpu=sum(team.map(task,jobs,chunksize=1))
    print('PASS',name,'integer checks',len(jobs),'CPU %.2f wall %.2f'%(cpu,time.monotonic()-t),flush=True)
    for j,e,*_ in jobs:
        if e<0:closed.add(j)
        else:
            for k in orb[j][e]:
                if kind=='W':strong[j][k]=1
                else:denied[j].add(k)
    print('Forced strong',sum(map(sum,strong)),'impossible marked choices',sum(map(len,denied)),'excluded',sorted(closed),flush=True)
    return [s.copy()for s in strong]
if __name__=='__main__':
    c.init()
    c.lib.setmark.argtypes=[ct.c_int];c.lib.setmark.restype=None
    strong=[[0]*57 for r in rows];closed=set()
    denied=[{e for e in range(57)if mark(r,e)is None}for r in rows]
    print('Automorphism orbits',sum(map(len,orb)),'impossible marks before fits',sum(map(len,denied)),flush=True)
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS','10')))as team:
        early=phase('early','W',strong)
        if '--early' in sys.argv:sys.exit(0)
        late=phase('late','W',early)
        phase('marked1','M',early)
    result=[]
    for j,r in enumerate(rows):
        if j in closed:continue
        ww=[i for i in range(57)if not strong[j][i]]
        mm=[i for i in range(57)if i not in denied[j]]
        result.append(dict(index=j,record=r[:-1].decode('ascii'),weak=ww,marked=mm))
        print(j,len(ww),len(mm))
    out=json.dumps(result,separators=(',',':'))+'\n'
    f=here/'allowed.json'
    if '--save' in sys.argv:f.write_text(out)
    else:assert f.read_text()==out
