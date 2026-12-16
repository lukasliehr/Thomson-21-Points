"""Recompute the two finite covers from integer factors only."""
import sys,ctypes as ct,lzma,json,itertools
from pathlib import Path
from price import run
if not __debug__ or sys.byteorder!='little':raise RuntimeError('Assertions and little endian required')
base=Path(__file__).resolve().parent
def graph(r):
    bits=''.join(format(t-63,'06b')for t in r[1:-1])
    edges=sorted((i,j)for j in range(21)for i in range(j) if bits[j*(j-1)//2+i]=='1')
    lookup={e:i for i,e in enumerate(edges)}
    fs=[]
    for i,j,k in itertools.combinations(range(21),3):
        q=[(j,k),(i,k),(i,j)]
        if all(e in lookup for e in q):fs.append([lookup[e] for e in q])
    assert len(edges)==57 and len(fs)==38
    return edges,fs
def assess(r,vec):
    c=(ct.c_int64*(38*8))()
    x=(ct.c_int32*1220).from_buffer_copy(vec)
    v=lib.proof(ct.create_string_buffer(r),x)
    assert v>-(1<<63)
    lib.export_table(c)
    return int(v),[list(c[8*i:8*i+8]) for i in range(38)]
if __name__=='__main__':
    lib=ct.CDLL('./forced.so')
    for f,name in [(lib.read_table,b'tab96-640.bin'),(lib.read_boundary,b'bd96.bin'),(lib.read_extra,b'extra96.bin')]:
        f.argtypes=[ct.c_char_p];f.restype=None;f(name)
    lib.proof.restype=ct.c_int64;lib.proof.argtypes=[ct.c_void_p,ct.c_void_p]
    lib.export_table.argtypes=[ct.c_void_p];lib.export_table.restype=None
    rows=(base/'../tail/batch.g6').read_bytes().splitlines(keepends=True)
    assert len(rows)==2 and all(len(r)==37 for r in rows)
    d=lzma.decompress((base/'proof.xz').read_bytes())
    vals={}; k=0
    for name,n in json.loads((base/'steps.json').read_text()):
        assert name not in vals and n>0
        vals[name]=[]
        r=rows[int(name=='case1')]
        for j in range(n):
            assert d[k:k+37]==r
            vals[name].append(assess(r,d[k+37:k+4917]))
            k+=4917
    assert k==len(d)==18*4917
    assert run(graph(rows[1])[1],vals['case1'],[0]*57)[0]
    print('Second record excluded')
    ee,fs=graph(rows[0]);f=[0]*57
    assert not run(fs,vals['case0'],f)[0]
    print('First record initially forced',f.count(1),'strong',f.count(2),'weak')
    for i in [3,6,21]:
        assert not f[i]
        g=[0]*57;g[i]=2
        assert run(fs,vals['case0-%d-2'%i],g)[0]
        f[i]=1
    print('After three independent weak tests',f.count(1),'strong')
    final=f.copy()
    for i in [10,14,18,19,20,13,31,34,38,51]:
        assert not final[i]
        g=f[:];g[i]=2
        assert run(fs,vals['trial-%d-2'%i],g)[0]
        final[i]=1
    print('Final conditional test starts with',final.count(1),'strong')
    assert run(fs,vals['final--1-0'],final)[0]
    print('PASS both remaining shard families excluded with 18 integer witnesses')
    six=(base/'../tail/six.g6').read_bytes().splitlines(keepends=True)
    left=(base/'reduced.g6').read_bytes().splitlines(keepends=True)
    assert len(six)==70 and len(left)==57 and [r for r in six if r in left]==left
    q=lzma.decompress((base/'supplement.xz').read_bytes());k=0
    for i,r in enumerate(six):
        if r in left:continue
        n=q[k];assert n==2 and q[k+1:k+38]==r
        k+=38
        vc=[]
        for j in range(n):
            vc.append(assess(r,q[k:k+4880]));k+=4880
        assert run(graph(r)[1],vc,[0]*57)[0]
        print('Confirmed degree-six index',i)
    assert k==len(q)
    print('PASS 13 more degree-six families, 57 remaining')
