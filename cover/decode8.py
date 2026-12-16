"""Read a graph6 triangulation of order 21. Check bounds needed by the family test."""
import numpy as np
def decode8(rows):
    if not __debug__:raise RuntimeError('Assertions required')
    assert rows.shape[1]==37 and rows.ndim==2
    assert np.all(rows[:,0]==84) and np.all(rows[:,-1]==10)
    bits=rows[:,1:-1]-63
    assert np.all(bits<64)
    A=np.zeros((len(rows),21,21),dtype='i1')
    A[:,*np.tril_indices(21,-1)]=np.unpackbits(bits[:,:,None],axis=-1)[:,:,2:].reshape(len(rows),-1)
    A+=A.transpose(0,2,1)
    D=A.sum(1)
    assert np.all((D>=4)&(D<=8)) and np.all(D.sum(1)==114)
    return A,D
