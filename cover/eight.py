"""Experimental hull/marked completion fit for a deterministic degree-eight sample."""
from pathlib import Path
import numpy as np
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'hinges'))
import probe
from decode8 import decode8
probe.decode=decode8
import multiprocessing as mp
if __name__=='__main__':
    data=np.fromfile('stratum.g6','u1').reshape(-1,37)
    sample=data[np.random.default_rng(20261216).choice(len(data),16,replace=False)]
    sample.tofile('eight.g6')
    if '--fit' in sys.argv:
        with mp.Pool(4) as pool:
            pool.map(probe.test,[(i,r,'hull',120) for i,r in enumerate(sample)])
