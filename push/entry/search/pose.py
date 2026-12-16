"""Symmetric labels, boxes and normalized coordinate moments."""
import numpy as np
from itertools import combinations
from config import group,pairs,A
from pathlib import Path
base=Path(__file__).resolve().parents[1]
def normalized(name):
    x=np.loadtxt(base/name)
    return x/np.linalg.norm(x,axis=1)[:,None]
X=normalized('reference.txt')
Z=normalized('saddle.txt')
n=21;N=210;I,J=np.triu_indices(21,1)
E=np.zeros((n,n),int); E[I,J]=np.arange(1,N+1);E+=E.T
f1=np.array([0,5,2,9,18,1,6,20,10,3,8,19,14,13,12,15,16,17,4,11,7])
f2=np.array([2,1,0,4,3,5,16,7,19,18,11,10,12,15,14,13,6,17,9,8,20])
swap=np.array([1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6])
def groupof(sz):
    assert sz in (1,2,4,8)
    return [np.arange(n),f1,f2,f1[f2],swap,swap[f1],swap[f2],swap[f1[f2]]][:sz]
