"""Cross-check the census, intersections and evidence sizes. Not a replacement for energy replay."""
from pathlib import Path
import lzma,tarfile,hashlib
if not __debug__:raise SystemExit('enable assertions')
b=Path(__file__).resolve().parent
def read(data):
    a=data.splitlines(keepends=True)
    assert len(set(a))==len(a) and all(t[-1]==10 and len(t)==37 and t[0]==84 for t in a)
    return a
def rows(f):return read((b/f).read_bytes())
def filtered(inputs,files,sizes):
    t=inputs
    assert len(t)==sizes[0]
    for f,n in zip(files,sizes[1:],strict=True):
        u=rows(f);s=set(u)
        assert len(u)==n and [x for x in t if x in s]==u
        t=u
    return t
def checkbatches(before,post,folder,layout):
    t=before
    for fmt in layout:
        i=0;out=[]
        for f in sorted((b/folder).glob(fmt)):
            z=lzma.decompress(f.read_bytes());p=0
            while p<len(z):
                assert z[p:p+37]==t[i]
                k=z[p+37];assert k<=(3 if folder.endswith('bits')else 1)
                if k==0:out.append(t[i])
                i+=1;p+=38+4880*k
            assert p==len(z)
        assert i==len(t);t=out
    assert t==post
with tarfile.open(b.parent/'spectral/graphs.tar.xz','r:xz') as ar:
    lo=read(ar.extractfile('tri6.g6').read())
    one=read(ar.extractfile('tri7.g6').read())
assert lo==rows('../geometry/max6.g6')
a=filtered(lo,['six/r1.g6','six/r2.g6','six/r3.g6','six/r4.g6','tail/six.g6','force/reduced.g6'],[1174,1031,678,479,336,70,57])
c=filtered(one,['one/1.g6','one/2.g6','one/3.g6','one/4.g6','one/certs/open.g6','one/bits/open.g6'],[18337,13726,4823,2650,783,141,88])
checkbatches(rows('one/4.g6'),rows('one/certs/open.g6'),'one/certs',['0-*.xz','1-*.xz'])
checkbatches(rows('one/certs/open.g6'),c,'one/bits',['*.xz'])
assert len(set(a+c))==145
assert rows('tail/batch.g6')==rows('order/pass10.g6')[:2]
assert not rows('tail/stress.g6')
assert len(rows('hard/left.g6'))==9
assert len(rows('batch/union.g6'))==181
assert len(lzma.decompress((b/'force/proof.xz').read_bytes()))==18*4917
print('Stream accounting checked. Low-degree population',len(lo)+len(one),'open',len(a),len(c))
print('Larger population',36356611-1174-18337,'sample cases outside low-degree population',211452-105+20000-66)
print('Unprocessed outside low-degree population',36356611-1174-18337-211452+105-20000+66)
