"""Minimize the number of retained integer factors after proof discovery."""
from probe import *
from price import run
import lzma,json
rows=Path('../order/pass10.g6').read_bytes().splitlines(keepends=True)
edges=[3,6,21];leaves=[0,5,10,14,18,19,20,13,25,27,29,31,34,38,47,51,54]
names=['case0','case1','final--1-0']+['case0-%d-2'%i for i in edges]+['trial-%d-2'%i for i in leaves]
W={}
for f in names:
    d=lzma.decompress(Path(f+'.xz').read_bytes())
    assert d[:37]==rows[int(f=='case1')] and (len(d)-37)%4880==0
    W[f]=[(d[:37],d[i:i+4880])for i in range(37,len(d),4880)]
W['case0']=W['case0'][:2]
def job(b):return assess(*b)
def test(fs,cost,fixed,mask):
    v=fixed[:]
    for i in mask:v[i]=1
    return run(fs,cost,v)[0]
if __name__=='__main__':
    init()
    with mp.get_context('fork').Pool(6) as team:
        vals={key:team.map(job,item)for key,item in W.items()}
    ee,fs=graph(rows[0]);f=[0]*57
    assert run(graph(rows[1])[1],vals['case1'],[0]*57)[0]
    assert not run(fs,vals['case0'],f)[0]
    print('Core',f.count(1),f.count(2))
    for i in edges:
        assert not f[i]
        g=[0]*57;g[i]=2
        ok,v,_=run(fs,vals['case0-%d-2'%i],g)
        print(i,ok,v/2**52)
        assert ok
        f[i]=1
    applicable=[]
    for i in leaves:
        if f[i]:continue
        g=f[:];g[i]=2
        name='trial-%d-2'%i
        ok,v,_=run(fs,vals[name],g)
        print(i,ok,v/2**52)
        if ok:applicable.append(i)
    print('Applicable',applicable)
    last='final--1-0';keep=applicable[:]
    assert test(fs,vals[last],f,keep)
    for i in sorted(keep,key=lambda i:-len(vals['trial-%d-2'%i])):
        new=[e for e in keep if e!=i]
        if test(fs,vals[last],f,new):keep=new
    modes=['case0','case1']+['case0-%d-2'%i for i in edges]+['trial-%d-2'%i for i in keep]+[last]
    print('Keep',keep)
    for name in modes:
        start=[0]*57
        faces=fs
        if name=='case1':faces=graph(rows[1])[1]
        elif name.startswith('trial'):start=f[:];start[int(name.split('-')[1])]=2
        elif name.startswith('case0-'):start[int(name.split('-')[1])]=2
        elif name==last:
            start=f[:]
            for i in keep:start[i]=1
        if name=='case0':continue
        for m in range(len(vals[name])-1,-1,-1):
            trial=vals[name][:m]+vals[name][m+1:]
            if trial and test(faces,trial,start,[]):
                vals[name]=trial;W[name].pop(m)
    meta=[(k,len(W[k]))for k in modes]
    print(meta,'vectors',sum(k for f,k in meta))
    Path('steps.json').write_text(json.dumps(meta)+'\n')
    Path('proof.xz').write_bytes(lzma.compress(b''.join(r+x for k in modes for r,x in W[k])))
