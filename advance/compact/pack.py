"""Consolidate old compatible integer witnesses. The independent stream checker validates every result."""
import lzma,sys,hashlib
from pathlib import Path
assert __debug__
def rows(p):
    data=p.read_bytes().splitlines(keepends=True)
    assert len(set(data))==len(data) and all(len(r)==37 for r in data)
    return data
def packed(r,vec):
    return r+bytes([len(vec),0])+b''.join(b'\0'+v+bytes(114*4)for v in vec)
def old(root):
    have={}
    for p in (root/'tail').glob('data*.xz'):
        b=lzma.decompress(p.read_bytes())
        assert len(b)%4917==0
        for i in range(0,len(b),4917):
            r=b[i:i+37];have[r]=packed(r,[b[i+37:i+4917]])
    for p in (root/'one').glob('*/*.xz'):
        b=lzma.decompress(p.read_bytes());i=0
        while i<len(b):
            r=b[i:i+37];n=b[i+37];i+=38
            if n:have[r]=packed(r,[b[k:k+4880]for k in range(i,i+4880*n,4880)])
            i+=4880*n
        assert i==len(b)
    b=lzma.decompress((root/'force/supplement.xz').read_bytes());i=0
    while i<len(b):
        n=b[i];r=b[i+1:i+38];i+=38
        have[r]=packed(r,[b[k:k+4880]for k in range(i,i+n*4880,4880)])
        i+=4880*n
    assert i==len(b)
    return have
def stream(p):
    b=lzma.decompress(p.read_bytes())
    i=0;out={}
    while i<len(b):
        start=i;r=b[i:i+37];n=b[i+37];nw=b[i+38];i+=39+nw
        for k in range(n):
            flag=b[i]
            assert flag in [0,1]
            i+=1+1334*4+flag*96*57*4
        if n:out[r]=b[start:i]
    assert i==len(b)
    return out
if __name__=='__main__':
    root=Path(sys.argv[1])
    inp=rows(Path(sys.argv[2]))
    have=old(root)
    for name in sys.argv[3:]:
        extra=stream(Path(name))
        print('Reading',len(extra),'accepted from',name,flush=True)
        for r,v in extra.items():
            if r not in have or len(v)<len(have[r]):have[r]=v
    result=b''.join(have.get(r,r+b'\0\0')for r in inp)
    remaining=b''.join(r for r in inp if r not in have)
    Path('open.g6').write_bytes(remaining)
    Path('cert.xz').write_bytes(lzma.compress(result))
    print(len(inp),'->',len(remaining)//37,'output sha256',hashlib.sha256(remaining).hexdigest())
