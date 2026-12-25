"""Refits on the exact threshold assignments with no degree multipliers."""

from models import *
import kernel
from collections import Counter
import lzma


def code(j, i):
    return f"build/base{j}.{i}"


def single(idx):
    j, i = idx
    d, b, y = problem(j, i)
    t = time.process_time()
    z = fit.vector(y)
    old = d.score(b, z, 95) / (int(z[991]) * 2**28)
    best = old
    best_y = y.copy()
    for n, it in enumerate([(0, 0, 350, 400, 120), (0, 0, 0, 870, 640)]):
        y, r = fit.optimize(j, y, b, it)
        z = fit.vector(y)
        lo = d.score(b, z, 100) / (int(z[991]) * 2**28)
        if lo > best:
            best = lo
            best_y = y.copy()
        if best > 0 or best < -0.006:
            break
        if best > -0.0023 and n:
            val = d.score(b, z, 100, True) / (int(z[991]) * 2**28)
            if val > best:
                best = val
                best_y = y.copy()
    np.save(code(j, i), best_y)
    print(j, i, round(old, 7), round(best, 7), round(time.process_time() - t, 3), flush=True)


if __name__ == "__main__":
    os.environ["FITTER"] = (
        str(tree / "prune/plain.so") if (tree / "prune/plain.so").exists() else "speed.so"
    )
    fit.setup()
    kernel.init()
    kernel.init_fine()
    jobs = []
    for j in (3, 7, 8):
        d = data[j][0]
        for i, S in enumerate(patterns[str(j)]["changes"]):
            if len(S) > 4 or sum(t not in d.edges for t in S) >= 2:
                continue
            R = set(d.edges) - {t if t in d.edges else d.edges[d.inc[t][0]] for t in S}
            if sum(sum(k in pairs[e] for e in R) == 4 for k in range(21)) >= 3:
                continue
            jobs.append((j, i))
    jobs.sort(key=lambda t: (-len(patterns[str(t[0])]["changes"][t[1]]), t))
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        team.map(single, jobs, chunksize=1)
