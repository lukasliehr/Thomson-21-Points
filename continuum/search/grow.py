"""Seek a chain of cuts for one completed triangulation."""

import sys
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
from domain import *
import kernel
import testfit as fit
import multiprocessing as mp, time, os, lzma


def template(j):
    old = (tree / "hinges/after.g6").read_bytes().splitlines(keepends=True)
    i = old.index(rows[j]) if rows[j] in old else -1
    if i in (-1, 14, 9):
        x = np.loadtxt(tree / ("push/stationary/second.txt" if i == 9 else "local/reference.txt"))
        if i == 9:
            p = [0, 4, 12, 13, 1, 5, 8, 15, 9, 11, 7, 14, 6, 19, 10, 2, 20, 16, 3, 18, 17]
        else:
            p = F["reference_to_record"]
            if i == -1:
                p = [F["cases"][j]["anchor_to_record"][k] for k in p]
        x = x[np.argsort(p)]
    else:
        with lzma.open(tree / "push/stationary/balls.xz") as f:
            tests = json.load(f)
        x = np.array(next(q["shape"] for q in tests if q["index"] == i), dtype=float)
    x = x.reshape(21, 3)
    x /= np.linalg.norm(x, axis=1)[:, None]
    return np.array([x[u] @ x[v] for u, v in pairs])


def pool(d, cent, phase):
    tasks = []
    for e, t in enumerate(d.edges):
        group = d.orbits[t]
        if t != group[0]:
            continue
        hi, lo = max(cent[group]), min(cent[group])
        if phase == 0:
            # First target the ends of the interval on potential diagonals.
            cand = [(1, 440000, lo - 0.44), (0, 690000, 0.69 - hi)]
            if lo > 0.56:
                cand.append((1, 510000, lo - 0.51))
            if hi < 0.625:
                cand.append((0, 745000, 0.745 - hi))
        else:
            gap = phase
            cand = [
                (0, int(np.ceil((hi + gap) * 100)) * 10000, 1 - hi),
                (1, int(np.floor((lo - gap) * 100)) * 10000, lo - 0.3),
            ]
        for k, v, score in cand:
            if d.root[t][0] + 20000 < v < d.root[t][1] - 10000:
                w = (
                    18 * score
                    + np.log(len(group))
                    + (1.6 if t in d.edges and d.root[t][0] < 440000 else 0)
                )
                tasks.append((-w, t, k, v))
    return sorted(tasks)


def work(j):
    start = time.process_time()
    d = Domain(j)
    cent = template(j)
    b = d.root
    y = np.load(here / f"build/seed{j}.npy")
    out = here / "build" / f"cuts{j}"
    steps = []

    def record(t, k, v, x, z):
        steps.append((t, k, v, x.tolist() if x is not None else [], z))
        out.write_text(json.dumps(steps))
        print(
            j,
            len(steps),
            t,
            k,
            v,
            "score",
            round(z / 2**52, 7),
            "time",
            round(time.process_time() - start, 2),
            flush=True,
        )

    def full(y):
        x = fit.vector(y)
        r = d.score(b, x)
        if r > 0:
            record(-1, 0, 0, x, r)
            return True
        print(
            j,
            len(steps),
            "root",
            round(r / 2**52, 6),
            "forced",
            sum(b[t][0] >= 440000 for t in d.edges),
            flush=True,
        )
        return False

    if full(y):
        return
    if d.score(b, fit.vector(y)) > -0.008 * 2**52:
        y0, rep = fit.optimize(j, y, b, (0, 560, 1200, 1200, 500))
        if full(y0):
            return
        y = y0
    count = 0
    miss = 0
    for phase in (0, 0.145, 0.105, 0.08):
        for _, t, k, v in pool(d, cent, phase):
            if not b[t][0] + 7000 < v < b[t][1] - 5000:
                continue
            if phase == 0 and (
                k == 1 and cent[t] < v / 1e6 + 0.055 or k == 0 and cent[t] > v / 1e6 - 0.055
            ):
                continue
            c = d.child(b, t, k, v)
            if c is None:
                z = 2**62
                x = None
            else:
                u, rep = fit.optimize(j, y, c, (0, 430, 330, 0, 0))
                miss += 1
                if rep[0] < -0.001:
                    continue
                if rep[0] < 0.006:
                    u, rep = fit.optimize(j, u, c, (0, 0, 700, 400, 0))
                    if rep[0] < 0.0005:
                        continue
                x = fit.vector(u)
                z = d.score(c, x)
                if z <= 0:
                    if z < -0.004 * 2**52:
                        continue
                    u, rep = fit.optimize(j, u, c, (0, 0, 780, 650, 160))
                    x = fit.vector(u)
                    z = d.score(c, x)
                    if z <= 0:
                        continue
            record(t, k, v, x, z)
            b = d.child(b, t, 1 - k, v, True)
            if b is None:
                print(j, "EMPTY", flush=True)
                return
            count += len(d.orbits[t])
            miss = 0
            if count >= 5 or len(steps) % 5 == 0:
                u, rep = fit.optimize(j, y, b, (0, 460, 820, 570, 170))
                y = u
                count = 0
                if full(y):
                    return
            if time.process_time() - start > float(os.getenv("BUDGET", 140)):
                break
        if full(y):
            return
        if time.process_time() - start > float(os.getenv("BUDGET", 140)):
            break
    print(j, "open", len(steps), "cpu", round(time.process_time() - start, 3), flush=True)


if __name__ == "__main__":
    kernel.init()
    fit.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(work, [int(i) for i in sys.argv[1:]], chunksize=1)
