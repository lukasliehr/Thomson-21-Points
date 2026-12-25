"""Numerical tangent-basis proposal for the aggregate contraction."""
from pathlib import Path
import json,lzma,os,sys
import numpy as np
here=Path(__file__).resolve().parents[1]
src=here.parent/'push/stationary'
os.chdir(src)
sys.path.insert(0,str(src/'search'))
import base
base.setup('saddle')
base.arrays()
from base import X,H,U,Y,M,L,J,I,a
E=np.hstack((Y,M))
weights=(a>.55)*3.9
metric=.95*(H+(13-5.5)*U.T@U)+((L@J).T*weights)@(L@J)-I
ev,V=np.linalg.eigh(E.T@metric@E)
out=here/'proposed'
out.mkdir(exist_ok=True)
with lzma.open(out/'rigidity.xz','wt') as f:
    json.dump(np.rint(np.vstack((ev,E@V))*1e10).astype('int64').tolist(),f,separators=(',',':'))
