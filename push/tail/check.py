"""Recompute the signed integer inequalities on every recorded family."""
from pathlib import Path
import ctypes as ct,lzma,sys,os,tarfile,multiprocessing as mp,time
if not __debug__ or sys.byteorder!='little':raise RuntimeError('Assertions and little endian required')
base=Path(__file__).resolve().parent
def read(file):
    b=(base/file).read_bytes().splitlines(keepends=True)
    assert all(len(r)==37 and r[0]==84 for r in b) and len(set(b))==len(b)
    return b
def score(raw):
    key=ct.create_string_buffer(raw[:37])
    x=(ct.c_int32*1220).from_buffer_copy(raw[37:])
    return lib.proof(key,x)
if __name__=='__main__':
    lib=ct.CDLL('./check.so')
    for f,name in [(lib.read_table,b'tab96-640.bin'),(lib.read_boundary,b'bd96.bin'),(lib.read_extra,b'extra96.bin')]:
        f.argtypes=[ct.c_char_p];f.restype=None;f(name)
    lib.proof.restype=ct.c_int64;lib.proof.argtypes=[ct.c_void_p,ct.c_void_p]
    batch=read('../batch/union.g6')
    with tarfile.open(base/'../fast/sample.tar.xz','r:xz') as ar:
        stress=b''.join(ar.extractfile(f'deep{d}.g6').read()for d in [7,8]).splitlines(keepends=True)
    assert batch+stress==read('../diagonal/after3.g6')
    six=read('../six/r4.g6')
    assert [len(s)for s in [batch,stress,six]]==[181,42,336]
    pool=batch+stress+six
    assert len(set(pool))==559
    files=['../diagonal/total5.g6','../diagonal/pass5.g6','../order/pass6.g6','../order/pass7.g6','../order/pass8.g6','../order/pass9.g6','../order/pass10.g6']
    n=37+1220*4
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS',8))) as team:
        for j,f in enumerate(files):
            begin=time.monotonic()
            left=read(f)
            assert [r for r in pool if r in left]==left
            data=lzma.decompress((base/f'data{j}.xz').read_bytes())
            assert len(data)==(len(pool)-len(left))*n
            proofs=[data[k:k+n] for k in range(0,len(data),n)]
            assert [r[:37] for r in proofs]==[r for r in pool if r not in left]
            vals=team.map(score,proofs,chunksize=1)
            assert min(vals)>0,(j,[(i,v)for i,v in enumerate(vals)if v<=0])
            print('PASS stage',4+j,'confirmed',len(vals),'least margin in 2^-52 units',min(vals),'wall',round(time.monotonic()-begin,3),flush=True)
            pool=left
    for name,s in [('batch',batch),('stress',stress),('six',six)]:
        out=[r for r in s if r in pool]
        print('Remaining',name,len(out))
        assert out==read(name+'.g6')
    assert len(pool)==72
    print('PASS 487 exclusions on 559 hard families. 72 remain.')
