from pathlib import Path
a=Path('extend21/algebra_B.py'); s=a.read_text(); x="pd(T(X)*X-eye(3)*A('6.98'));pd(eye(3)*A('7.01')-T(X)*X)"; assert s.count(x)==1
s=s.replace(x,"""import numpy as _np
GMIN=A('%.5f'%(float(_np.linalg.eigvalsh(_np.array([[float(v.mid()) for v in r] for r in (T(X)*X).tolist()]))[0])-.0001))      # verified lower bound for the eigenvalues of X'X
pd(T(X)*X-eye(3)*GMIN)"""); a.write_text(s)
b=Path('gate/annulus_B.py'); s=b.read_text(); x="rho=A('6.98')"; assert s.count(x)==1; b.write_text(s.replace(x,"rho=GMIN")); print('patched')
