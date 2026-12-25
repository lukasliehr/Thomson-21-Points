from fourfit import *
from collections import Counter, deque


def job(x):
    m, path = x
    j, s, b, n = jobs[m]
    d = data[j][0]
    f = work / str(m) / ("r" + path)
    if f.exists():
        return json.loads(f.read_text())[0]
    for k, c in enumerate(path):
        g = f.with_name("r" + path[:k])
        _, t, q = json.loads(g.read_text())
        b = d.child(b, t, 1 - int(c), q)
    if not b:
        f.write_text('["E"]')
        return "E"
    if path:
        z = np.load(str(g) + ".npy")
    else:
        z = problem(j, 0)[-1].copy()
        z[945] = 0.04
    p = four.polynomial(s, int(os.getenv("MARGIN", 100)))
    r = p.astype("d") / 6000
    rad.lib.condition(r.ctypes.data)
    for it in ([(0, 0, 490, 540, 150)] if not path else [(0, 0, 230, 340, 0)]) + [
        (0, 0, 0, 530, 350),
        (0, 0, 0, 0, 860),
    ]:
        z, a = cost(rad.lib, j, b, z, it)
        stage = 4 if it[4] else 3
        if a < -0.0025:
            break
        u = fit.vector(z).tolist()
        w = int(u[945]) // 6000
        u[945] = 0
        if not w:
            w = 1
        for high in [False, True]:
            h = four.compare(d, b, u, w, p, high)
            if h > 0:
                tag = "H" if high else "L"
                f.write_text(json.dumps([tag, w, u], separators=(",", ":")))
                return tag
            if h < -0.003 * (u[991] * 2**28):
                break
    opt = balance.opts(d, b, balance.spread(stage))
    if not opt or len(path) >= 32:
        return "O"
    _, t, q = opt[0]
    np.save(str(f) + ".npy", z)
    f.write_text(json.dumps(["B", int(t), int(q)]))
    return "B"


def collect(m, p):
    f = work / str(m) / ("r" + p)
    if f.exists():
        if f.read_text().startswith('["B"'):
            yield from collect(m, p + "0")
            yield from collect(m, p + "1")
    else:
        yield m, p


if __name__ == "__main__":
    init()
    jobs = list(four.groups())
    work = home / "build" / os.getenv("NAME", "q100")
    tasks = deque()
    live = {}
    kinds = Counter()
    for m in range(len(jobs)):
        (work / str(m)).mkdir(parents=True, exist_ok=True)
        tasks.extend(collect(m, ""))
    start = time.monotonic()
    mark = 20
    workers = int(os.getenv("WORKERS", 10))
    with mp.get_context("fork").Pool(workers) as team:
        while tasks or live:
            for x, r in list(live.items()):
                if r.ready():
                    t = r.get()
                    kinds[t] += 1
                    del live[x]
                    if t == "B":
                        for c in "01":
                            tasks.append((x[0], x[1] + c))
            if time.monotonic() - start >= mark:
                print(mark, kinds, len(tasks), Counter(k for k, p in tasks), flush=True)
                mark += 20
            if time.monotonic() - start > int(os.getenv("BUDGET", 500)):
                if not live:
                    break
            else:
                while tasks and len(live) < 2 * workers:
                    x = tasks.popleft()
                    live[x] = team.apply_async(job, (x,))
            if live:
                time.sleep(0.03)
    print(kinds, [(m, len(list(collect(m, "")))) for m in range(len(jobs))])
