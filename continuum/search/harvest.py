"""Pack proposed witnesses. Only verify.py certifies an output file."""

import sys
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
import json, sys, lzma
from pathlib import Path
from domain import *
import testfit, kernel


def take(j):
    d = Domain(j)
    for prefix in ["finish", "reduced", "after", "cuts"]:
        f = here / f"build/{prefix}{j}"
        if f.exists():
            return json.loads(f.read_text())
    x = testfit.vector(np.load(here / f"build/seed{j}.npy"))
    z = d.score(d.root, x)
    return [[-1, 0, 0, x.tolist(), z]] if z > 0 else []


def pack(name, jobs):
    data = bytearray()
    for j in jobs:
        s = take(j)
        print(j, len(s), "closed" if s and s[-1][0] < 0 else "cuts")
        data.extend(rows[j] + len(s).to_bytes(4, "little"))
        for step in s:
            t, k, v, x, z, *other = step
            assert len(x) == 1391 and z > 0 and len(other) <= 1
            data.extend(np.array([t, k, v, other[0] if other else 0] + x, "<i4").tobytes())
    p = Path(name)
    p.write_bytes(lzma.compress(data, preset=7))
    print(len(data), p.stat().st_size)


if __name__ == "__main__":
    kernel.init()
    pack(sys.argv[1], [int(i) for i in sys.argv[2:]] or range(25))
