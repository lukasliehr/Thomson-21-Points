"""Numerical search only, give one dense factorization several threads."""
import ctypes
import os,sys
from pathlib import Path
import core

def apply():
    base=core.NT
    library=ctypes.CDLL(str(next((Path(sys.prefix)/'lib').glob('libopenblasp*.so'))))
    get=library.openblas_get_num_threads
    assert get()==1
    put=library.openblas_set_num_threads
    put.argtypes=[ctypes.c_int]
    put.restype=None
    def factor(self,G):
        n=int(Path(os.environ['FACTOR_THREADS_FILE']).read_text())
        assert 1<=n<=12
        put(n)
        try:
            assert get()==n
            self.gre=1/core.np.sqrt(core.np.maximum(core.np.diag(G),1e-20))
            G*=self.gre[:,None]
            G*=self.gre[None,:]
            self.fact,err=core.dpotrf(G.T,lower=0,overwrite_a=1,clean=0)
            if err:
                raise ValueError(('factor',err,self.ng))
        finally:
            put(1)
    hess0=base.hess
    def hess(self):
        if hasattr(self,'fact'): del self.fact
        if hasattr(self,'ops'): del self.ops
        return hess0(self)
    base.factor=factor
    base.hess=hess
