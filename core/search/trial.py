from pathlib import Path
import sys

sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
import tasks as ta
from whole import *


def sample(job):
    j, t, qs = job
    d = data[j][0]
    b = ta.hull(d, qs)
    if not b:
        return
    q = b[t][1]
    y = seed(j)
    start = time.process_time()
    for it in [(0, 220, 330, 150, 0), (0, 0, 500, 630, 360), (0, 0, 0, 910, 940)]:
        y, r = fit.optimize(j, y, b, it)
        if r[0] > 0.006:
            break
    z = fit.vector(y)
    s = d.score(b, z, 95) / (int(z[991]) * 2**28)
    np.save(core / f"build/{os.environ['DIR']}/{j}_{t}", y)
    print(
        j,
        t,
        q,
        len(qs),
        round(r[0], 6),
        round(s, 6),
        round(time.process_time() - start, 2),
        flush=True,
    )


if __name__ == "__main__":
    limits = list(map(int, sys.argv[1:]))
    root = core / "build" / os.environ["DIR"]
    root.mkdir(exist_ok=True)
    jobs = [(j, t, qs) for (j, t), qs in ta.targets(limits).items()]
    setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        team.map(sample, jobs, chunksize=1)
