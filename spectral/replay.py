"""Combine independently checked lower support files on graph6 records."""
from pathlib import Path
import numpy as np
import sys
import argparse
import ctypes
import time
ii,jj=np.triu_indices(21,1)
def decode(raw):
    if not __debug__: raise RuntimeError("Run with assertions enabled")
    assert raw.ndim==2 and raw.shape[1]==37
    assert np.all(raw[:,0]==84) and np.all(raw[:,-1]==10)
    bits=raw[:,1:-1]-63
    assert np.all(bits<64)
    A=np.zeros((len(raw),21,21),dtype=np.int8)
    A[:,*np.tril_indices(21,-1)]=np.unpackbits(bits[:,:,None],axis=-1)[:,:,2:].reshape(len(raw),-1)
    A+=A.transpose(0,2,1)
    D=A.sum(1)
    assert np.all((D>=3)&(D<=7))
    return A,D
def labels(A,D):
    return 72*A[:,ii,jj]+8*(D[:,ii]+D[:,jj]-6)+(A@A)[:,ii,jj]
def histogram(path):
    data=np.loadtxt(path,dtype=np.int64)
    assert data.shape==(145,2) and data[0,0]==0 and (data[1:,0]==np.arange(144)).all()
    assert all(abs(int(z))<2**54 for z in data[:,1])
    return lambda L:data[0,1]+data[1:,1][L].sum(1)
def spectral(path):
    lib=ctypes.CDLL('./rank.so')
    lib.supports.argtypes=[ctypes.c_char_p]
    lib.supports.restype=None
    lib.supports(bytes(path))
    lib.screen.argtypes=[ctypes.c_int,ctypes.c_void_p,ctypes.c_int,ctypes.c_longlong,ctypes.c_double,ctypes.c_void_p]
    lib.screen.restype=None
    def screen(rows,it):
        inp=np.ascontiguousarray(rows,dtype='u1')
        out=np.zeros(len(rows),dtype='u1')
        lib.screen(len(rows),inp.ctypes.data,it,0,.60,out.ctypes.data)
        return out
    return screen
def replay(args):
    tables=[histogram(Path(p)) for p in args.hist]
    rank=spectral(Path(args.rank)) if args.rank else None
    outputs=[]
    for p in args.files:
        raws=np.fromfile(p,dtype='u1').reshape(-1,37)
        if not len(raws):continue
        buckets=np.zeros(args.it+2,dtype=np.int64)
        start=time.process_time()
        for off in range(0,len(raws),5000):
            r=raws[off:off+5000]
            A,D=decode(r)
            L=labels(A,D)
            good=np.zeros(len(A),dtype=bool)
            for h in tables:good|=h(L)>0
            buckets[0]+=good.sum()
            r=r[~good]
            it=rank(r,args.it) if rank is not None and len(r) else np.zeros(len(r),dtype='u1')
            bins=np.bincount(it,minlength=args.it+1)
            buckets[1:-1]+=bins[1:]
            buckets[-1]+=bins[0]
            outputs.append(r[it==0])
        assert buckets.sum()==len(raws)
        print(p,'total',len(raws),'hist',buckets[0],'rank by 1,3,6,12,24,all',[int(buckets[1:-1][:i].sum()) for i in [1,3,6,12,24,args.it]],'left',buckets[-1],'cpu %.3f'%(time.process_time()-start),flush=True)
    if args.out:
        np.concatenate(outputs).tofile(args.out)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--hist',action='append',default=[])
    p.add_argument('--rank')
    p.add_argument('--out')
    p.add_argument('--it',type=int,default=30)
    p.add_argument('files',nargs='+')
    replay(p.parse_args())
