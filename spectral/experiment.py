import numpy as np
from replay import decode
r=np.fromfile('tri44-end.g6','u1').reshape(-1,37)
_,D=decode(r)
rng=np.random.default_rng(433)
for k in [6,7]:
    arr=r[D.max(1)==k]; rsel=arr[rng.choice(len(arr),36,replace=False)]
    for j in range(3):rsel[j*12:(j+1)*12].tofile(f'select{k}_{j}.g6')
