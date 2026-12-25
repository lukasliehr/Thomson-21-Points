"""Optional proposal of 39-dimensional diagonal majorants."""

import sys
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
import curve as c
import numpy as np
import cvxpy as cp
import json

out = []
for file in c.paths:
    c.setup(file)
    H = np.array([[float(e.mid()) for e in row] for row in c.H0.tolist()])
    w = cp.Variable(39)
    cp.Problem(cp.Minimize(cp.sum(w)), [cp.diag(w) - H >> 0]).solve(solver="CLARABEL")
    vals = np.ceil(1000 * w.value + 0.1).astype(int).tolist()
    c.diagonal(vals)
    out.append(vals)
    for width in [3200, 3300, 3600, 3700, 3800, 4000, 4200, 4300, 4400, 4500]:
        print(file, width, float(c.distance(width, 12).upper()), flush=True)
(c.here / "diags.json").write_text(json.dumps(out) + "\n")
