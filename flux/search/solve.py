from pathlib import Path
import sys, os, time, json, ctypes as ct, heapq

here = Path(__file__).resolve().parents[1]
tree = here.parent
sys.path.insert(0, str(tree))
from core import states as st

sys.path.insert(0, str(tree / "coupled/search"))
from models import problem, fit, mp, np, data, pairs, rows
import balance, scalar
from probe import pack
import branches
from collections import Counter

os.environ["OPENBLAS_NUM_THREADS"] = "1"
place = here / "build" / os.getenv("JOB", "direct")
code = os.getenv("SOLVER", "default")
limit = int(os.getenv("DEPTH", "24"))
target = float(os.getenv("GOAL", "0"))


def setup():
    balance.setup()


def folder(j, i):
    return place / f"{j}.{i}"


def start(j, i):
    y = problem(j, i)[2]
    return root[j, i], y


def optimize(j, y, b, it):
    return fit.optimize(j, y, b, it)


def choose(j, i, d, b, a, stg):
    opts = balance.opts(d, b, balance.spread(stg))
    return None if not opts else opts[0][1:]


def run(arg):
    j, i, path, depth = arg
    path0 = folder(j, i)
    d = data[j][0]
    if path:
        b = root[j, i]
    else:
        b, z = start(j, i)
    for k, a in enumerate(path):
        f = path0 / ("r" + path[:k])
        _, t, q = json.loads(f.read_text())
        b = branches.children(d, b, t, q)[int(a)]
        if k + 1 == len(path):
            z = np.load(str(f) + ".npy")
    tasks = []
    closed = []
    other = []

    def visit(c, z, key, dep):
        f = path0 / ("r" + key)
        if f.exists():
            u = json.loads(f.read_text())
            if u[0] == "B":
                for r, bx in enumerate(branches.children(d, c, u[1], u[2])):
                    tasks.append((j, i, key + str(r), depth))
            return
        if not c:
            f.write_text('["E"]')
            return
        s = -1.0
        best = None
        opts = ([(0, 0, 410, 590, 260)] if not key else [(0, 0, 196, 154, 0)]) + [
            (0, 0, 0, 418, 265),
            (0, 0, 0, 0, 720),
        ]
        if code == "brief" and key:
            opts = [(0, 0, 0, 180, 0), (0, 0, 0, 0, 395)]
            if len(key) >= 16:
                opts.append((0, 0, 0, 0, 915))
        if code in ("care", "lift") and key:
            opts = [(0, 0, 200, 375, 150), (0, 0, 0, 590, 500), (0, 0, 0, 0, 840)]
        for num, it in enumerate(opts):
            z, a = optimize(j, z, c, it)
            stg = 4 if it[4] else 3
            if a[0] < target - 0.0015:
                break
            if a[0] < target + 0.00008:
                continue
            if a[0] > target + 0.002:
                vec = fit.vector(z)
                sc = d.score(c, vec, 88) / (int(vec[991]) * 2**28)
                if sc > target:
                    best = ["L", 88, vec.tolist()]
                    s = sc
                    break
            if num or a[0] > target + 0.00052:
                v = pack(j, None, z)
                dep1 = 8 if a[0] > target + 0.0015 else 9
                s, _ = scalar.verify(d, c, v, dep1, 1e-6)
                if s > target:
                    best = ["Q", dep1, 1e-6, v]
                    break
                if s < target - 0.0025:
                    break
        if not best and code in ("care", "lift") and s > target - 0.0015 and s < target:
            for high in [600, 1100]:
                z, r = dense(j, z, c, high)
                v = pack(j, None, z)
                s, _ = scalar.verify(d, c, v, 9, 3e-7)
                if s > target:
                    best = ["Q", 9, 3e-7, v]
                    break
                if s < target - 0.0007:
                    break
        if not best and code == "lift" and len(key) >= 17 and a[0] > target - 0.0045:
            tau = models.template(j)[d.edges]
            config(j, tau, True)
            Y = models.start(z)
            for count in (300, 800):
                Y, r = dense(j, Y, c, count, True)
                if r < target - 0.0006:
                    break
                v = pack(j, tau, Y)
                s, _ = scalar.verify(d, c, v, 9, 2.0e-7)
                if s > target:
                    best = ["Q", 9, 2.0e-7, v]
                    break
            config(j, tau, False)
        if best:
            f.write_text(json.dumps(best, separators=(",", ":")))
            closed.append((key, s))
            return
        pick = choose(j, i, d, c, a, stg)
        if not pick or len(key) >= limit:
            other.append((j, i, key, float(a[0]), s))
            np.save(path0 / ("o" + key), z)
            return
        t, q = map(int, pick)
        np.save(str(f) + ".npy", z)
        f.write_text(json.dumps(["B", t, q], separators=(",", ":")))
        for k, r in enumerate(branches.children(d, c, t, q)):
            if dep <= 1:
                tasks.append((j, i, key + str(k), depth))
            else:
                visit(r, z, key + str(k), dep - 1)

    visit(b, z, path, depth)
    return tasks, len(closed), other


def missing(j, i):
    def go(key):
        f = folder(j, i) / ("r" + key)
        if not f.exists():
            yield key
        elif f.read_text().startswith('["B"'):
            yield from go(key + "0")
            yield from go(key + "1")

    return list(go(""))


def ids():
    if len(sys.argv) > 1:
        return [tuple(map(int, t.split("."))) for t in sys.argv[1:]]
    return [k for k, r in st.ta.rec.items() if r["map_id"] in [92, 96, 145]]


def schedule():
    global root
    root = st.original()
    init = time.monotonic()
    keys = ids()
    jobs = []
    live = {}
    workers = int(os.getenv("WORKERS", 20))
    budget = int(os.getenv("BUDGET", 330))
    batch = int(os.getenv("BATCH", 2))
    stop = int(os.getenv("MAXOPEN", 30))
    fails = Counter()
    done = Counter()

    def add(task):
        j, i, p, k = task
        heapq.heappush(jobs, (keys.index((j, i)), len(p), i, j, p, k))

    for j, i in keys:
        folder(j, i).mkdir(exist_ok=True, parents=True)
        for key in missing(j, i):
            add((j, i, key, batch))

    def report():
        rem = Counter((k[3], k[2]) for k in jobs)
        rem.update((a[0], a[1]) for a in live)
        print(
            int(time.monotonic() - init),
            "elapsed",
            [(j, i, done[j, i], rem[j, i], fails[j, i]) for j, i in keys],
            flush=True,
        )

    print("jobs", len(jobs), place, flush=True)
    tick = init + 20
    with mp.get_context("fork").Pool(workers) as team:
        while jobs or live:
            for k, entry in list(live.items()):
                if entry.ready():
                    nxt, closed, other = entry.get()
                    del live[k]
                    done[k[:2]] += closed
                    for t in nxt:
                        add(t)
                    for row in other:
                        print("OPEN", *row, flush=True)
                        fails[k[:2]] += 1
            if time.monotonic() > tick:
                report()
                tick = time.monotonic() + 20
            if time.monotonic() - init > budget:
                if not live:
                    break
            else:
                while jobs and len(live) < workers * 2:
                    _, _, i, j, p, k = heapq.heappop(jobs)
                    if fails[j, i] >= stop:
                        continue
                    a = (j, i, p, k)
                    live[a] = team.apply_async(run, (a,))
            if live:
                time.sleep(0.065)
    report()
    print("Remaining", [(j, i, len(missing(j, i))) for j, i in keys])


def config(j, tau, yes):
    models.config(j, tau, [16, 9, 3, 7], yes)


def dense(j, z, c, count, full=False):
    a = z.copy() if full else np.r_[z, np.zeros(24 * 38)]
    x = np.ascontiguousarray(c, dtype="d") / 1e6
    seq = np.array([0, 0, 0, 0, count], "i4")
    report = np.zeros(6)
    denser.warm(
        ct.create_string_buffer(rows[j]),
        seq.ctypes.data,
        a.ctypes.data,
        x.ctypes.data,
        report.ctypes.data,
    )
    return (a if full else a[:1391].copy()), report[0]


if __name__ == "__main__":
    if code in ("care", "lift"):
        import models

        os.environ["MODEL"] = "refined.so"
        models.init()
        denser = models.lib
    setup()
    schedule()
