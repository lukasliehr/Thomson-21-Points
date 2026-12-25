"""Propose fixed-label omission trees. Search only. No proposal is a proof."""

from collections import Counter
import ctypes as ct
import heapq
import json
import multiprocessing as mp
import os
from pathlib import Path
import sys
import time

import numpy as np

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree / "strict/search"))
from base import problem, fit, pack, balance, data
import compare as cv
import swapped
import adjacent
import ring

name = os.getenv("NAME", "base")
sources = {
    "base": cv.cases,
    "swapped": swapped.cases,
    "extra": adjacent.singles,
    "joint2": ring.cases,
    "opposite": adjacent.cases,
}
double = name in ("swapped", "joint2", "opposite")
dest = here / "build" / name


def setup():
    cv.init()
    os.environ["FITTER"] = str(tree / "flux/build/pressure.so")
    fit.setup()
    for f, args in [
        (fit.fit.condition, [ct.c_void_p]),
        (fit.fit.getspread, [ct.c_void_p, ct.c_int]),
    ]:
        f.argtypes = args
        f.restype = None


def path(k, c):
    return dest / ".".join(map(str, k)) / ("r" + c)


def solve(item):
    key, p = item
    j, t, k, v = key[:4]
    d = data[j][0]
    b = domains[key]
    fn = path(key, p)
    for n, r in enumerate(p):
        f = path(key, p[:n])
        _, u, q = json.loads(f.read_text())
        b = d.child(b, u, 1 - int(r), q)
    if not b:
        fn.write_text('["E"]')
        return "E", 0
    if p:
        z = np.load(str(f) + ".npy")
    else:
        z = problem(j, 0)[-1].copy()
        z[945] = .1
    pr = cv.price(d, t)
    second = k if double else None
    if double:
        pr += cv.price(d, k)
    bound = max(abs(pr))
    pr = pr.astype("d") / 1000
    fit.fit.condition(pr.ctypes.data)
    first = (0, 0, 180, 245, 0) if p else (0, 350, 490, 250, 0)
    for m, steps in enumerate([first, (0, 0, 0, 490, 265), (0, 0, 0, 0, 690)]):
        z, r = fit.optimize(j, z, b, steps)
        st = 4 if steps[-1] else 3
        if r[0] < -.0014:
            break
        if r[0] < .00005:
            continue
        if r[0] > .0018:
            u = fit.vector(z).tolist()
            w = u[945] // 1000
            u[945] = 0
            node = ["L", w, u]
            if w * bound <= 2**24 and cv.check(d, b, t, node, second) > 0:
                fn.write_text(json.dumps(node, separators=(",", ":")))
                return "L", r[0]
        if m or r[0] > .0006:
            u = pack(j, None, z)
            w = round(z[945] * 2**34 / 1000)
            node = ["Q", w, u]
            h = cv.check(d, b, t, node, second)
            if h > 0:
                fn.write_text(json.dumps(node, separators=(",", ":")))
                return "Q", r[0]
            if m and h < -.0025:
                break
    opts = balance.opts(d, b, balance.spread(st))
    if not opts or len(p) >= int(os.getenv("DEPTH", "35")):
        return "O", r[0]
    _, q, l = opts[0]
    np.save(str(fn) + ".npy", z)
    fn.write_text(json.dumps(["B", int(q), int(l)]))
    return "B", r[0]


def pending(k, p=""):
    f = path(k, p)
    if f.exists():
        if f.read_text().startswith('["B"'):
            for r in "01":
                yield from pending(k, p + r)
    else:
        yield k, p


def go():
    global domains
    setup()
    domains = {k: b for k, b, n in sources[name]() if double or k != swapped.exception}
    allow = os.getenv("KEYS", "").split()
    if allow:
        domains = {k: b for k, b in domains.items() if ".".join(map(str, k)) in allow}
    items = []
    for k in domains:
        path(k, "").parent.mkdir(exist_ok=True, parents=True)
        for u, p in pending(k):
            heapq.heappush(items, (len(p), k, p))
    workers = int(os.getenv("WORKERS", 10))
    print("start", len(items), flush=True)
    t0 = time.monotonic()
    mark = 20
    active = {}
    cnt = Counter()
    with mp.get_context("fork").Pool(workers) as team:
        while items or active:
            for (k, p), job in list(active.items()):
                if not job.ready():
                    continue
                tag, s = job.get()
                del active[k, p]
                cnt[tag] += 1
                if not p or tag == "O":
                    print(k, p or "-", tag, round(s, 6), flush=True)
                if tag == "B":
                    for r in "01":
                        heapq.heappush(items, (len(p) + 1, k, p + r))
            if time.monotonic() - t0 >= mark:
                print("progress", mark, cnt, len(items), Counter(n for n, _, _ in items), flush=True)
                mark += 20
            if time.monotonic() - t0 >= int(os.getenv("BUDGET", 600)):
                if not active:
                    break
            else:
                while items and len(active) < 2 * workers:
                    n, k, p = heapq.heappop(items)
                    active[k, p] = team.apply_async(solve, ((k, p),))
            if active:
                time.sleep(.02)
    print("final", cnt, [(k, len(list(pending(k)))) for k in domains if list(pending(k))])


if __name__ == "__main__":
    go()
