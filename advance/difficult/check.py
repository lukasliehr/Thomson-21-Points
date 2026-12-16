"""Check the supplied integer prices in the exact order of the two prior lists."""
import ctypes as ct,sys,hashlib,lzma,time,os,multiprocessing as mp,itertools
from pathlib import Path
base=Path(__file__).resolve().parent
push=base.parents[1]/'push'
sys.path.insert(0,str(push/'force'))
from price import run
if not __debug__ or sys.byteorder!='little':raise RuntimeError('asserts, little endian required')
def rows():
    six=(push/'force/reduced.g6').read_bytes()
    one=(push/'one/bits/open.g6').read_bytes()
    assert len(six)==57*37 and len(one)==88*37
    raw=six+one
    assert hashlib.sha256(raw).hexdigest()=='b0e78d18156b503c615166d55163a85911f5f9252a026cbb5c4ac16a62817bef'
    records=raw.splitlines(keepends=True)
    assert len(set(records))==len(records)==145 and all(len(r)==37 for r in records)
    return records
def faces(r):
    bits=''.join(format(t-63,'06b')for t in r[1:-1])
    edges=sorted((i,j)for j in range(21)for i in range(j) if bits[j*(j-1)//2+i]=='1')
    lookup={e:i for i,e in enumerate(edges)}
    fs=[]
    for i,j,k in itertools.combinations(range(21),3):
        q=[(j,k),(i,k),(i,j)]
        if all(e in lookup for e in q):fs.append([lookup[e] for e in q])
    assert len(edges)==57 and len(fs)==38
    return fs
def init():
    global lib
    lib=ct.CDLL('./replay.so')
    for f,name in [(lib.read_table,b'tab96-640.bin'),(lib.read_boundary,b'bd96.bin'),(lib.read_extra,b'extra96.bin')]:
        f.argtypes=[ct.c_char_p];f.restype=None;f(name)
    lib.proof.restype=ct.c_int64;lib.proof.argtypes=[ct.c_void_p,ct.c_void_p]
    for f in [lib.assign_shifts,lib.export_table]:
        f.argtypes=[ct.c_void_p];f.restype=None
def assess(r,x,h):
    assert len(x)==1334*4 and len(h) in (0,57*96*4)
    t=(ct.c_int32*(57*96)).from_buffer_copy(h) if h else (ct.c_int32*(57*96))()
    lib.assign_shifts(t)
    v=lib.proof(ct.create_string_buffer(r),(ct.c_int32*1334).from_buffer_copy(x))
    assert v>-(1<<63)
    c=(ct.c_int64*(38*8))()
    lib.export_table(c)
    return int(v),[list(c[8*i:8*i+8]) for i in range(38)]
def test(fs,bounds,weak):
    # Every vector is valid before and after each implication.
    f=[0]*57
    for e in weak:
        assert 0<=e<57
        ok,s,d=run(fs,bounds,f)
        if ok:return True
        if f[e]==1:continue
        w=f.copy();w[e]=2
        ok,s,d=run(fs,bounds,w)
        if not ok:return False
        if f[e]==2:return True
        f[e]=1
    return run(fs,bounds,f)[0]
def verify(job):
    i,r,vec,weak=job
    t=time.process_time()
    b=[assess(r,x,h)for x,h in vec]
    assert b and test(faces(r),b,weak),i
    return i,len(vec),len(weak),time.process_time()-t
if __name__=='__main__':
    start=time.monotonic(); init()
    assert len(sys.argv) in (1,3)
    extra=len(sys.argv)==3
    if extra:
        src,dest=map(Path,sys.argv[1:])
        inp=src.read_bytes().splitlines(keepends=True)
        assert all(len(r)==37 and r[0]==84 and r[-1]==10 and all(63<=k<127 for k in r[1:-1])for r in inp)
    else:
        inp=rows();dest=base
    cert=(dest/'cert.xz').read_bytes()
    print('Certificate SHA256',hashlib.sha256(cert).hexdigest())
    d=lzma.decompress(cert)
    pos=0
    def read(n):
        global pos
        b=d[pos:pos+n];assert len(b)==n;pos+=n
        return b
    jobs=[];left=[[],[]];nshift=0
    for i,r in enumerate(inp):
        assert read(37)==r
        n,m=read(2);weak=list(read(m));vec=[]
        for j in range(n):
            flag=read(1)[0];assert flag<=1
            vec.append((read(1334*4),read(flag*57*96*4)))
            nshift+=flag
        if n:jobs.append((i,r,vec,weak))
        else:
            assert not weak
            left[int(i>=57 and not extra)].append(r)
    assert pos==len(d)
    for name,q in zip(['open.g6']if extra else ['six.g6','one.g6'],left):
        assert (dest/name).read_bytes()==b''.join(q)
    print('Input SHA256',hashlib.sha256(b''.join(inp)).hexdigest())
    workers=int(os.getenv('WORKERS','8'))
    with mp.get_context('fork').Pool(workers)as team:
        totals=sorted(team.map(verify,sorted(jobs,key=lambda p:-len(p[2])),chunksize=1))
    for i,n,m,t in totals:print('PASS',i,'vectors',n,'weak tests',m)
    print('PASS vectors',sum(n for i,n,m,t in totals),'with nodal arrays',nshift,'weak tests',sum(m for i,n,m,t in totals))
    if extra:print('PASS stream',len(inp),'->',len(left[0]),', total excluded',len(jobs))
    else:print('PASS 57 ->',len(left[0]),', 88 ->',len(left[1]),', total excluded',len(jobs),'of 145')
    print('CPU %.3f wall %.3f workers %d'%(sum(t for i,n,m,t in totals),time.monotonic()-start,workers))
