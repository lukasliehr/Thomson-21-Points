from pathlib import Path
import numpy as np
rng=np.random.default_rng(42)
r=np.fromfile('../spectral/tri7.g6','u1').reshape(-1,37)
s=r[rng.choice(len(r),10,replace=False)]
s.tofile('trial.g6')
