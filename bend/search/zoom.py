from refine import *
import refine, polar
from collections import Counter, deque


def base(key):
    return wd / "build/hub" / (".".join(map(str, key)))


def folder(key):
    return wd / "build" / os.getenv("ZOOM", "zone") / (".".join(map(str, key)))


def pathfile(key, path):
    return folder(key) / ("r" + path)


def current(key, path):
    j, i, k = key
    d = data[j][0]
    b = polar.project(key, polar.start(key))
    sf = base(key)
    for n, r in enumerate(path):
        sf = pathfile(key, path[:n])
        _, t, q = json.loads(sf.read_text())
        b = polar.child(key, b, t, q, r)
    return d, b, sf


def loadroot(key, sf):
    state = np.load(str(sf) + ".npz")
    par = json.loads(Path(str(base(key)) + ".par").read_text())
    return state["y"], state["t"], state["G"], state["pr"], par


def choose(key, d, b, rg, path):
    opt = options(d, b, rg)
    x, y = polar.polar(*key[:2])
    if key[0] == 3 and os.getenv("POLAR", "1") == "1":
        for u in [x, y]:
            if b[u][1] - b[u][0] > 60000 and b[u][0] < 494000 < b[u][1]:
                return (u, 494000)
    if not opt:
        return
    _, u, q = opt[0]
    return int(u), int(q)


def job(arg):
    key, path = arg
    j, i, k = key
    dest = pathfile(key, path)
    if dest.exists():
        return json.loads(dest.read_text())[0]
    d, b, sf = current(key, path)
    if not b:
        dest.write_text('["E"]')
        return "E"
    y, tau, rg, pr, params = loadroot(key, sf)
    trial.lib.price(pr.ctypes.data)
    models.config(j, tau, [11, 6, 3, 2], True)
    obs = []
    best = -1
    t0 = time.process_time()
    schedule = [(2, 240), (3, 385), (4, 565), (4, 940)]
    if not path:
        schedule = [(3, 350), (4, 670), (4, 1230)]
    for st, n in schedule:
        y, v, rg = remesh.refine(j, b, y, rg, st, n)
        obs.append(round(float(v), 6))
        if v > best:
            best = v
            keep = y.copy(), rg.copy()
        if v > 0.00012 or (n > 890 and v > 0):
            u = node(j, params, y, tau, 9)
            val = float(law.score(d, b, u))
            obs.append(round(val, 7))
            if val > 0:
                dest.write_text(json.dumps(u, separators=(",", ":")))
                return "T"
        if v < -0.00055 and st >= 3:
            break
        if v < -0.00145:
            break
        if v < -0.00028 and st == 4:
            break
    Y, G = keep
    opt = choose(key, d, b, G, path)
    if not opt or len(path) >= int(os.getenv("DEPTH", 18)):
        print("OPEN", key, path, best, flush=True)
        return "O"
    t, q = opt
    np.savez(str(dest) + ".npz", y=Y, G=G, t=tau, pr=pr)
    dest.write_text(json.dumps(["B", int(t), int(q)]))
    if len(path) < 4 or os.getenv("VERBOSE"):
        print(
            j,
            i,
            k,
            path or "-",
            round(float(best), 7),
            t,
            q,
            obs,
            round(time.process_time() - t0, 1),
            flush=True,
        )
    return "B"


def leaves(key, path=""):
    f = pathfile(key, path)
    if not f.exists():
        yield (key, path)
    elif f.read_text().startswith('["B"'):
        for c in "01":
            yield from leaves(key, path + c)


def run(keys):
    prep()
    js = deque()
    live = {}
    kinds = Counter()
    for key in keys:
        folder(key).mkdir(parents=True, exist_ok=True)
        js.extend(leaves(key))
    print("start", len(js), flush=True)
    workers = int(os.getenv("WORKERS", 10))
    start = time.monotonic()
    mark = 20
    with mp.get_context("fork").Pool(workers) as team:
        while js or live:
            for x, r in list(live.items()):
                if r.ready():
                    t = r.get()
                    kinds[t] += 1
                    del live[x]
                    if t == "B":
                        for c in "01":
                            js.append((x[0], x[1] + c))
            if time.monotonic() - start >= mark:
                print("TIME", mark, kinds, len(js), Counter(k[0] for k, p in js), flush=True)
                mark += 20
            if time.monotonic() - start > int(os.getenv("BUDGET", 500)):
                if not live:
                    break
            else:
                while js and len(live) < 2 * workers:
                    x = js.popleft()
                    live[x] = team.apply_async(job, (x,))
            if live:
                time.sleep(0.07)
    print(kinds, [(k, len(list(leaves(k)))) for k in keys])


if __name__ == "__main__":
    keys = [
        key
        for key in sorted(polar.roots)
        if not base(key).exists()
        and Path(str(base(key)) + ".npz").exists()
        and str(key[0]) in os.getenv("CASES", "38")
    ]
    run(keys)
