"""Reconstruct the reproducible degree-stratified stress subsets."""
import numpy as np
from pathlib import Path
from mass import domain
rng=np.random.default_rng(20261216)
files=sorted([Path(f'shard{i}.g6') for i in [41,110,297,489,534,601,719,817,939]])
raw=np.concatenate([np.fromfile(p,'u1').reshape(-1,37) for p in files])
assert len(raw)==324912
rng.shuffle(raw)
d=np.concatenate([domain(r)for r in np.array_split(raw,60)])
for deg in [7,8]:
    p=raw[d==deg]
    p[:10000].tofile(f'ten{deg}.g6')
    print(deg,len(p))
