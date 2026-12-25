from pathlib import Path
import sys

sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
"""Reprice signed leaves under sharpened necessary bounds, using the old cover."""
from states import *
import numpy as np

sys.path.insert(0, str(tree / "coupled/search"))
from floorfit import restore
from probe import pack
import models, balance, scalar

place = here / "build" / os.getenv("MODE", "gain")
goal = float(os.getenv("GOAL", "-.00985"))


def item(job):
    j, i, key, c, t, r = job
    dst = place / f"{j}.{i}.{key}.json"
    if dst.exists():
        return
    old = scores[j, i, key]
    if old >= goal:
        return
    d = proof.data[j][0]
    b = tighten(d, c, r)
    if not b:
        return
    x = np.array(t[-1][:1391]) / 2**34 if t[0] == "Q" else restore(t[-1])
    start = time.process_time()
    z, a = models.fit.optimize(j, x, b, (0, 0, 0, 380, 280))
    best = old
    node = None
    if a[0] > goal + 0.002:
        u = models.fit.vector(z)
        v = d.score(b, u, 84) / (int(u[991]) * 2**28)
        if v > best:
            node = ["L", 84, u.tolist()]
            best = v
    if best < goal:
        w = pack(j, None, z)
        s = scalar.verify(d, b, w, 7, 2.0e-6)[0]
        if s > best:
            best = s
            node = ["Q", 7, 2.0e-6, w]
    dst.write_text(json.dumps([best, node], separators=(",", ":")))
    print(
        j,
        i,
        key or "-",
        round(old, 7),
        round(best, 7),
        round(time.process_time() - start, 3),
        flush=True,
    )


if __name__ == "__main__":
    proof.begin()
    place.mkdir(exist_ok=True, parents=True)
    scores = {(j, i, k): v for j, i, k, v in json.loads((here / "build/values.json").read_text())}
    jobs = sorted([job for job in leaves() if scores[job[:3]] < goal], key=lambda j: scores[j[:3]])
    print("jobs", len(jobs), flush=True)
    balance.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 10))) as team:
        team.map(item, jobs, chunksize=1)
