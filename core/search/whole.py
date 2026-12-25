from assess import *
import kernel
from collections import Counter
import itertools

orbits = []
for e in pairs:
    O = sorted(set(tuple(sorted(p[k] for k in e)) for p in groups))
    if e == O[0]:
        orbits.append(O)
Z = np.loadtxt(tree / "bridge/saddle.txt")
Z = Z / np.linalg.norm(Z, axis=1)[:, None]
orbits.sort(key=lambda r: -(Z @ Z.T)[r[0]])


def group(j):
    d = data[j][0]
    rows = [r for r in rec.values() if r["case"] == j]
    bounds = []
    for r in rows:
        bounds.append(box(j, r["index"]))
    b = [[min(l for l, h in z), max(h for l, h in z)] for z in zip(*bounds, strict=True)]
    assert d.refine(b)
    return b


def mapj(r):
    return [slot(r["to_record"][a], r["to_record"][b]) for a, b in pairs]


def cutjobs(k):
    for j in (3, 7, 8):
        d = data[j][0]
        b = group(j)
        slots = set()
        for r in rec.values():
            if r["case"] != j:
                continue
            u = mapj(r)
            slots.update(u[slot(*e)] for e in orbits[k])
        yield j, sorted(set(min(g[t] for g in d.perms) for t in slots))


def seed(j):
    seed = core / f"build/root{j}.npy"
    if seed.exists():
        return np.load(seed)
    y = problem(j, 0)[-1]
    b = group(j)
    for it in [(0, 490, 450, 190, 0), (0, 0, 500, 680, 200), (0, 0, 0, 880, 650)]:
        y, r = fit.optimize(j, y, b, it)
    np.save(seed, y)
    return y


def job(arg):
    j, t, q = arg
    d = data[j][0]
    y = seed(j)
    b = group(j)
    if b[t][0] >= q:
        return
    b[t][1] = q
    if not d.refine(b):
        return
    start0 = time.process_time()
    for it in [(0, 260, 390, 110, 0), (0, 0, 430, 650, 210), (0, 0, 0, 860, 450)]:
        y, a = fit.optimize(j, y, b, it)
        if a[0] > 0.006:
            break
    z = fit.vector(y)
    s = d.score(b, z, 95) / (int(z[991]) * 2**28)
    np.save(core / f"build/b{j}_{t}_{q}", y)
    print(j, t, q, round(a[0], 7), round(s, 7), round(time.process_time() - start0, 2), flush=True)


def setup():
    os.environ["FITTER"] = str(tree / "prune/plain.so")
    fit.setup()
    kernel.init()
    kernel.init_fine()


if __name__ == "__main__":
    setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(seed, [3, 7, 8])
        for k in range(12):
            print("orbit", k, orbits[k][0], list(cutjobs(k)))
        jobs = list(
            dict.fromkeys((j, t, 475000) for k in range(9) for j, T in cutjobs(k) for t in T[:2])
        )
        team.map(job, jobs, chunksize=1)
