from study import *
from collections import Counter
import heapq


def root(key):
    return home / "build/band" / (".".join(map(str, key)))


def job(info):
    key, path = info
    j, i, k, h = key
    f = root(key) / ("r" + path)
    d = data[j][0]
    if f.exists():
        return json.loads(f.read_text())[0]
    b = domains[key]
    for q, e in enumerate(path):
        g = root(key) / ("r" + path[:q])
        _, t, v = json.loads(g.read_text())
        b = d.child(b, t, 1 - int(e), v)
    if not b:
        f.write_text('["E"]')
        return "E"
    old = home / "build/gate" / (".".join(map(str, key)))
    if not path and old.exists():
        f.write_text(old.read_text())
        return "L"
    if path:
        z = np.load(str(g) + ".npy")
    elif Path(str(old) + ".npy").exists():
        z = np.load(str(old) + ".npy")
    else:
        z = problem(j, i)[2]
    for m, it in enumerate(
        ([(0, 0, 420, 660, 270)] if not path else [(0, 0, 230, 285, 60)])
        + [(0, 0, 0, 380, 270), (0, 0, 0, 0, 720)]
    ):
        z, r = fit.optimize(j, z, b, it)
        if r[0] < -0.001:
            break
        if r[0] < 0.0001:
            continue
        u = fit.vector(z)
        if r[0] > 0.0018 and d.score(b, u, 88) > 0:
            f.write_text(json.dumps(["L", 88, u.tolist()], separators=(",", ":")))
            return "L"
        if m or r[0] > 0.0006:
            v = pack(j, None, z)
            val = scalar.verify(d, b, v, 8, 7e-7)[0]
            if val > 0:
                f.write_text(json.dumps(["Q", 8, 7e-7, v], separators=(",", ":")))
                return "Q"
            if val < -0.0025:
                break
    opts = balance.opts(d, b, balance.spread(4))
    if not opts or len(path) >= int(os.getenv("DEPTH", 10)):
        return "O"
    _, t, v = opts[0]
    np.save(str(f) + ".npy", z)
    f.write_text(json.dumps(["B", int(t), int(v)]))
    return "B"


def openkeys(k):
    def go(path):
        f = root(k) / ("r" + path)
        if not f.exists():
            yield (k, path)
        elif f.read_text().startswith('["B"'):
            yield from go(path + "0")
            yield from go(path + "1")

    return list(go(""))


def both():
    return [
        (k, b)
        for k, b in focus.gated()
        if (st.ta.rec[k[:2]]["map_id"] in [92, 145]) != bool(os.getenv("REST"))
    ]


def run():
    global domains
    balance.setup()
    domains = dict(both())
    jobs = []
    live = {}
    workers = int(os.getenv("WORKERS", 9))
    t0 = time.monotonic()
    mark = t0 + 25
    cnt = Counter()
    priority = Counter()

    def offer(k, p):
        heapq.heappush(jobs, (priority[k[:2]], len(p), k, p))

    for k in domains:
        root(k).mkdir(exist_ok=True, parents=True)
        priority[k[:2]] += len(openkeys(k))
    for k in domains:
        for k0, p in openkeys(k):
            offer(k, p)
    print("start", len(jobs), flush=True)
    with mp.get_context("fork").Pool(workers) as team:
        while jobs or live:
            for (k, p), w in list(live.items()):
                if w.ready():
                    tag = w.get()
                    cnt[tag] += 1
                    del live[k, p]
                    if tag == "B":
                        for c in "01":
                            offer(k, p + c)
            if time.monotonic() > mark:
                print(round(time.monotonic() - t0), cnt, len(jobs), flush=True)
                mark += 25
            if time.monotonic() - t0 >= int(os.getenv("BUDGET", 430)):
                if not live:
                    break
            else:
                while jobs and len(live) < 2 * workers:
                    _, _, k, p = heapq.heappop(jobs)
                    live[k, p] = team.apply_async(job, ((k, p),))
            if live:
                time.sleep(0.03)
    print(cnt)
    print("residual", [(k, len(openkeys(k))) for k in domains if openkeys(k)])


if __name__ == "__main__":
    run()
