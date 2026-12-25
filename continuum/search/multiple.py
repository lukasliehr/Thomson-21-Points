"""Try implications with two or more simultaneous departures from the completion."""

from grow import *
from conflicts import inputs, event, images
from screen import matching
from itertools import combinations

out = here / "build" / "multi"


def job(args):
    j, S = args
    d, b, keys = data[j]
    fn = out / str(j) / ("-".join(map(str, S)) + ".json")
    if fn.exists():
        return bool(json.loads(fn.read_text()))
    c = event(d, b, S)
    y = seeds[j]
    best = -1
    val = -1
    ans = []
    for n, it in enumerate([(0, 370, 470, 140, 0), (0, 0, 660, 700, 160), (0, 0, 0, 850, 560)]):
        u, r = fit.optimize(j, y, c, it)
        y = u
        best = max(best, r[0])
        if r[0] < -0.0015:
            break
        if r[0] < 0.0001:
            continue
        x = fit.vector(u)
        cap = 0 if r[0] > 0.007 else 94
        val = d.score(c, x, cap)
        if val > 0:
            ans = ["L", cap, x.tolist()]
            break
        if val < -0.0035 * 2**52:
            break
        if n > 0 and val > -0.00165 * 2**52:
            val = d.score(c, x, cap, True)
            if val > 0:
                ans = ["H", cap, x.tolist()]
                break
    print(j, *S, "closed" if ans else "open", round(best, 6), round(val / 2**52, 7), flush=True)
    fn.write_text(json.dumps(ans, separators=(",", ":")))
    return bool(ans)


if __name__ == "__main__":
    data = inputs()
    fit.setup()
    kernel.init()
    kernel.init_fine()
    seeds = {}
    for j, (d, b, keys) in data.items():
        (out / str(j)).mkdir(exist_ok=True, parents=True)
        y = np.load(here / f"build/top{j}.npy")
        seeds[j] = fit.optimize(j, y, b, (0, 1200, 1200, 600, 0))[0]
    bad = {j: set() for j in data}
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 10))) as team:
        for size in range(2, int(os.getenv("SIZE", 2)) + 1):
            jobs = []
            for j, (d, b, keys) in data.items():
                for S in combinations(keys, size):
                    if any(s in bad[j] for m in range(2, size) for s in combinations(S, m)):
                        continue
                    if min(images(d, b, S)) != S:
                        continue
                    c = event(d, b, S)
                    if c is None or not matching(d, c):
                        continue
                    jobs.append((j, S))
            print("wave", size, "jobs", len(jobs), flush=True)
            if size > 2 and "CAP" in os.environ:
                value = {j: template(j) for j in data}
                jobs = sorted(jobs, key=lambda p: -sum(abs(value[p[0]][t] - 0.44) for t in p[1]))[
                    : int(os.environ["CAP"])
                ]
            ok = team.map(job, jobs, chunksize=1)
            for (j, S), flag in zip(jobs, ok):
                if flag:
                    bad[j].update(images(*data[j][:2], S))
            print("verified", size, sum(ok), {j: len(z) for j, z in bad.items()}, flush=True)
