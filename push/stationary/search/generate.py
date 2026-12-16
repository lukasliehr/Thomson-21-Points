"""Optional proposal generator from this directory's parent. Saved witnesses stay unchanged."""
import sys,lzma,json
import numpy as np
from pathlib import Path
assert sys.argv[1:] in [['balls'],['candidate'],['second']]
out=Path('proposed')
out.mkdir(exist_ok=True)
if sys.argv[1]=='balls':
    from saveballs import graphs,solution,propose
    from saddle2 import newton
    Y=[solution(A,1000)[0] for A in graphs]
    for k in range(len(Y)):
        print(k,flush=True)
    records=[propose(t,Y) for t in range(36) if t not in (9,14)]
    with lzma.open(out/'balls.xz','wt',preset=1) as f:
        json.dump(records,f,separators=(',',':'))
    from base import X
    permutation=[3,4,11,18,9,10,7,16,1,12,8,20,17,19,5,2,14,15,0,13,6]
    y=newton(Y[9])[permutation]
    a,_,b=np.linalg.svd(y.T@X)
    np.savetxt(out/'second.txt',np.round(y@(a@b)*1e14),fmt='%d')
else:
    from opt import run
    from base import e,Y,M
    if sys.argv[1]=='second':
        score,q=run(12,12,count=70,full=True,eta=1.6)
        np.savetxt(out/'second-basis.txt',np.round(np.vstack((e,np.hstack((Y,M[:,:36]))))*1e15),fmt='%d')
        name='saddle-witness.xz'
    else:
        score,q=run(11,11,count=90,full=True,eta=1.5)
        name='witness.xz'
    print('numerical Schur cost',score)
    with lzma.open(out/name,'wt') as f:np.savetxt(f,np.rint(q*1e7),fmt='%d')
