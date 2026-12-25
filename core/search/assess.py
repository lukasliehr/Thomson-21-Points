from pathlib import Path
import sys, os, time, json, itertools

here = Path(__file__).resolve().parents[1]
tree = here.parent
sys.path.insert(1, str(here))
sys.path.insert(1, str(tree))
sys.path.insert(0, str(tree / "coupled/search"))
from models import *
from anchor import center
from probe import pack
import scalar, balance

core = Path(__file__).resolve().parents[1]
ev = json.load(open(tree / "joint/events.json"))
chart = json.load(open(tree / "joint/chart.json"))
rec = {(a["case"], a["index"]): a for a in chart["domains"]}
groups = ev["permutations"]
S = {(i, j): v for i, j, v in ev["spokes"]}


def box(j, i):
    a = rec[j, i]
    p = a["to_record"]
    b = [None] * 210
    for (x, y), z in zip(pairs, a["intervals"]):
        b[slot(p[x], p[y])] = z.copy()
    return b


def domain(j, i, k, lo, hi, pid=0):
    a = rec[j, i]
    p = [a["to_record"][t] for t in groups[pid]]
    b = box(j, i)
    u = ev["branches"][k]
    e = tuple(u["edge"])
    for f, q in S.items():
        t = slot(p[f[0]], p[f[1]])
        b[t][0] = max(b[t][0], q - hi)
        if f == e:
            b[t][1] = min(b[t][1], q - lo)
    assert data[j][0].refine(b)
    return b


def approx(job):
    j, i, k, u, v = job
    start0 = time.process_time()
    d, _, y = problem(j, i)
    b = domain(j, i, k, u, v)
    x, e = center(j, i, b)
    for it in [(0, 0, 410, 660, 210), (0, 0, 0, 850, 770)]:
        y, a = fit.optimize(j, y, b, it)
    w = pack(j, None, y)
    s = scalar.verify(d, b, w, 7, 1.0e-6)[0]
    print(
        j,
        i,
        k,
        u,
        v,
        round(e, 7),
        round(a[0], 7),
        round(s, 7),
        round(time.process_time() - start0, 2),
        flush=True,
    )


if __name__ == "__main__":
    balance.setup()
    jobs = [
        (j, i, k, l, h)
        for j, i in [(8, 0), (3, 0), (7, 0), (8, 70)]
        for l, h in [
            (0, 10000),
            (10000, 30000),
            (30000, 65000),
            (65000, 95000),
            (95000, 127000),
            (127000, 155000),
            (155000, 240000),
        ]
        for k in range(4)
        if ev["branches"][k]["floor"] - l > 440000
    ]
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(approx, jobs, chunksize=1)
