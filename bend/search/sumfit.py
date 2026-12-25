from diagfit import *
from collections import Counter
import heapq


def node(j, i, m, h, path):
    dest = root((j, i, m, h))
    dest.mkdir(parents=True, exist_ok=True)
    f = dest / ("r" + path)
    if f.exists():
        return json.loads(f.read_text())[0]
    d = data[j][0]
    b = dg.restrict(j, i, original[j, i], m, h)
    for k, c in enumerate(path):
        near = dest / ("r" + path[:k])
        _, t, q = json.loads(near.read_text())
        b = d.child(b, t, 1 - int(c), q)
        if b:
            b = dg.restrict(j, i, b, m, h)
    if not b:
        f.write_text('["E"]')
        return "E"
    p, N = dg.coeffs(j, i, m, h)
    cond = p.astype("d") / N
    rad.lib.condition(cond.ctypes.data)
    if path:
        z = np.load(str(near) + ".npy")
    else:
        z = np.load(root((j, i, "sum", 955)) / "init.npy")
        z[945] = 0.255
    for it in ([(0, 0, 410, 660, 350)] if not path else [(0, 0, 250, 375, 0)]) + [
        (0, 0, 0, 640, 390),
        (0, 0, 0, 0, 795),
    ]:
        z, v = cost(rad.lib, j, b, z, it)
        stage = 4 if it[4] else 3
        if v < -0.00145:
            break
        if v > 0.00012:
            val, n = test(j, i, b, z, p, N, True)
            if val > 0:
                f.write_text(json.dumps(n, separators=(",", ":")))
                return n[0]
    opt = balance.opts(d, b, balance.spread(stage))
    if not opt or len(path) >= int(os.getenv("DEPTH", 18)):
        return "O"
    _, t, q = opt[0]
    np.save(str(f) + ".npy", z)
    f.write_text(json.dumps(["B", int(t), int(q)]))
    return "B"


def missing(key, path=""):
    f = root(key) / ("r" + path)
    if not f.exists():
        yield (*key, path)
    elif f.read_text().startswith('["B"'):
        for c in "01":
            yield from missing(key, path + c)


def run(keys):
    rad.init()
    q = []
    live = {}
    for key in keys:
        for t in missing(key):
            heapq.heappush(q, (len(t[-1]), t))
    start = time.monotonic()
    mark = 20
    tally = Counter()
    workers = int(os.getenv("WORKERS", 7))
    with mp.get_context("fork").Pool(workers) as team:
        while q or live:
            for k, v in list(live.items()):
                if v.ready():
                    tag = v.get()
                    del live[k]
                    tally[tag] += 1
                    if tag == "B":
                        for c in "01":
                            heapq.heappush(q, (len(k[-1]) + 1, (*k[:-1], k[-1] + c)))
            if time.monotonic() - start > mark:
                print(mark, tally, len(q), flush=True)
                mark += 20
            if time.monotonic() - start > int(os.getenv("BUDGET", 400)):
                if not live:
                    break
            else:
                while q and len(live) < 2 * workers:
                    _, k = heapq.heappop(q)
                    live[k] = team.apply_async(node, k)
            if live:
                time.sleep(0.03)
    print(tally, [(j, i, len(list(missing((j, i, m, h))))) for j, i, m, h in keys])


if __name__ == "__main__":
    jobs = [
        (j, i, "sum", int(sys.argv[1]))
        for j, i in dg.singlekeys()
        if (j, i) not in [(3, 4), (7, 2)]
    ]
    run(jobs)
