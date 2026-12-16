"""Optional input bounds for the stationary-point corollary of PROOF.md."""
from itertools import combinations
from pathlib import Path
from flint import arb as A, arb_mat as Mat, ctx
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=220
def table(name):
    rows=[[A(int(w)) for w in line.split()] for line in Path(__file__).with_name(name).read_text().splitlines()]
    assert len(rows)==21 and all(len(r)==3 for r in rows)
    return Mat(rows)
def norm(X):
    return Mat([[v/sum(w*w for w in row).sqrt() for v in row] for row in X.tolist()])
def gram(X):
    G=X*X.transpose()
    return [G[i,j] for i,j in combinations(range(21),2)]
def E(X):
    return sum(1/(2-2*a).sqrt() for a in gram(X))
P=norm(table('reference.txt'))
tau=[1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6]
v=Mat([[2382255],[7882202],[5674130]])
O=Mat([[1,0,0],[0,1,0],[0,0,1]])-2*(v*v.transpose())/(v.transpose()*v)[0,0]
T=table('midpoint.txt')
B=norm(T+Mat([T.tolist()[i] for i in tau])*O)
assert sum(a*a for a in (P-B).entries())<A('.054')**2
assert sum((a-b)**2 for a,b in zip(gram(P),gram(B)))>A('.1417')**2
assert A('.00000627592')<E(B)-E(P)<A('.00000627593')
assert A('.0008')*A('.101')**2>A('.000006276')
assert A('.0008')*(A('.106')/2)**2>A('.000002247')
print("Verified trial energy excess over P",E(B)-E(P))
