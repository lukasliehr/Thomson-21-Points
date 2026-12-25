"""Proposal generator for the 28 outer edges, with a recorded proof tree for each event."""

from trial import *
import tasks as ta
from pathlib import Path
import lzma, sys


def execute(job):
    j, t, qs = job
    root = core / "build" / os.environ["DIR"]
    f = root / f"case-{j}-{t}.json"
    if f.exists():
        return
    d = data[j][0]
    b = ta.hull(d, qs)
    if not b:
        f.write_text('["E"]')
        return
    q = b[t][1]
    y = seed(j)
    for folder in ("first", "low", "med", "upper"):
        g = core / "build" / folder / f"{j}_{t}.npy"
        if g.exists():
            y = np.load(g)
        if folder == os.environ["DIR"]:
            break
    g = root / f"{j}_{t}.npy"
    if g.exists():
        y = np.load(g)
    start = time.process_time()
    n = 0
    limit = int(os.getenv("NODES", 25))

    def solve(c, z, path):
        nonlocal n
        if not c:
            return ["E"]
        if n >= limit:
            return
        n += 1
        score = -10
        for num, it in enumerate(
            ([(0, 0, 390, 490, 190)] if not path else [(0, 180, 210, 90, 0)])
            + [(0, 0, 0, 530, 360), (0, 0, 0, 0, 1150)]
        ):
            z, a = fit.optimize(j, z, c, it)
            st = 4 if it[4] else 3
            if a[0] < -0.0019:
                break
            if a[0] < -0.00005:
                continue
            u = fit.vector(z)
            for high in [False, True]:
                score = d.score(c, u, 86, high) / (int(u[991]) * 2**28)
                if score > 0:
                    return ["H" if high else "L", 86, u.tolist()]
                if score < -0.00145:
                    break
            if num and score < -0.003:
                break
            if score > -0.00165 and not any(l < 440000 < h for l, h in [c[v] for v in d.edges]):
                v = pack(j, None, z)
                s, _ = scalar.verify(d, c, v, 8, 0.0000004)
                if s > 0:
                    return ["Q", 8, 0.0000004, v]
        if not path:
            np.save(root / f"{j}_{t}", z)
            print("root", j, t, q, round(a[0], 6), round(score, 6), flush=True)
        if len(path) > 16:
            return
        opts = balance.opts(d, c, balance.spread(st))
        if not opts:
            return
        _, u, k = opts[0]
        if len(path) < 3 and c[u][0] < 440000 and c[u][1] >= 540000:
            k = 490000
        l, r = ta.branches.children(d, c, u, k)
        h = solve(l, z, path + "0")
        if h:
            p = solve(r, z, path + "1")
            if p:
                return ["B", int(u), int(k), h, p]

    obj = solve(b, y, "")
    print(
        "done",
        j,
        t,
        q,
        n,
        "pass" if obj else "open",
        round(time.process_time() - start, 2),
        flush=True,
    )
    if obj:
        f.write_text(json.dumps(obj, separators=(",", ":")))


def startmain():
    limits = list(map(int, sys.argv[1:]))
    root = core / "build" / os.environ["DIR"]
    root.mkdir(exist_ok=True)
    (root / "caps.json").write_text(json.dumps(limits))
    jobs = [(j, t, qs) for (j, t), qs in ta.targets(limits).items()]
    balance.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        team.map(execute, jobs, chunksize=1)


if __name__ == "__main__":
    startmain()
