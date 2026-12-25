from radtree import *
import rad, heapq
from collections import Counter
import collections


def task(key):
    j, i, R, path = key
    f = work / f"{j}.{i}.{R}" / ("n" + path)
    d = data[j][0]
    if f.exists():
        return json.loads(f.read_text())[0]
    b = original[j, i]
    if path:
        for m, c in enumerate(path):
            g = f.with_name("n" + path[:m])
            _, t, q = json.loads(g.read_text())
            b = d.child(b, t, 1 - int(c), q)
        z = np.load(str(g) + ".npy")
    else:
        z = np.load(home / f"build/radius/{j}.{i}.6480.npy")
    if not b:
        f.write_text('["E"]')
        return "E"
    p = array(j, i, R)
    rad.lib.condition(p.ctypes.data)
    t0 = time.process_time()
    for m, it in enumerate(
        ([(0, 0, 490, 710, 190)] if not path else [(0, 0, 220, 325, 0)])
        + [(0, 0, 0, 530, 350), (0, 0, 0, 0, 940)]
    ):
        z, v = cost(rad.lib, j, b, z, it)
        st = 4 if it[4] else 3
        if v < -0.00145:
            break
        if v > 0.00012:
            s, node = extract(j, i, R, b, z, v < 0.004)
            if s > 0:
                f.write_text(json.dumps(node, separators=(",", ":")))
                return node[0]
    if len(path) >= 32:
        return "open"
    cut = split(j, i, b, z, st)
    if not cut:
        return "open"
    t, q = cut
    np.save(str(f) + ".npy", z)
    f.write_text(json.dumps(["B", t, q], separators=(",", ":")))
    return "B"


def collect(p):
    t = json.loads(p.read_text())
    if t[0] == "B":
        t.extend(collect(p.with_name(p.name + v)) for v in "01")
    return t


def go(keys, workers, limit):
    init()
    q = collections.deque()
    live = {}

    def dst(j, i, r):
        return home / "build/radius" / f"{j}.{i}.{r}.json"

    def visit(j, i, r, path):
        f = work / f"{j}.{i}.{r}" / ("n" + path)
        if f.exists():
            if f.read_text().startswith('["B"'):
                for v in "01":
                    visit(j, i, r, path + v)
        else:
            q.append((j, i, r, path))

    for j, i, r in keys:
        if dst(j, i, r).exists():
            continue
        (work / f"{j}.{i}.{r}").mkdir(exist_ok=True, parents=True)
        visit(j, i, r, "")
    print(len(q), "jobs", flush=True)
    start = time.monotonic()
    tick = start + 25
    tally = Counter()
    with mp.get_context("fork").Pool(workers) as team:
        while q or live:
            for k, r in list(live.items()):
                if r.ready():
                    tag = r.get()
                    tally[tag] += 1
                    del live[k]
                    if tag == "B":
                        for c in "01":
                            q.append((*k[:3], k[-1] + c))
                    if tag == "open":
                        print("OPEN", k, flush=True)
            if time.monotonic() > tick:
                print(
                    round(time.monotonic() - start),
                    tally,
                    "remaining",
                    len(q),
                    len(live),
                    flush=True,
                )
                tick += 25
            if time.monotonic() - start >= limit:
                if not live:
                    break
            else:
                while q and len(live) < 2 * workers:
                    k = q.popleft()
                    live[k] = team.apply_async(task, (k,))
            if live:
                time.sleep(0.03)
    print("counts", tally)
    for j, i, r in keys:
        if dst(j, i, r).exists():
            continue
        try:
            t = collect(work / f"{j}.{i}.{r}" / "n")
        except FileNotFoundError:
            print("open", j, i, r)
            continue
        dst(j, i, r).write_text(json.dumps(t, separators=(",", ":")))
        print("closed", j, i, r)


if __name__ == "__main__":
    work = home / "build/prices"
    work.mkdir(exist_ok=True)
    keys = [(j, i, int(os.getenv("R", 4000))) for j, i in radial.keys]
    go(keys, int(os.getenv("WORKERS", 10)), int(os.getenv("BUDGET", 550)))
