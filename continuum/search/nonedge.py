"""Explore exterior nonedge cuts and the extreme tails of the remaining diagonals."""

from testbranch import *


def events(d, T):
    tasks = []
    for t, (l, h) in enumerate(d.root):
        if t != d.orbits[t][0] or t in d.edges:
            continue
        for k, r in [(0, 330000), (1, 300000)]:
            v = int(round((T[t] * 1e6 + (1 - 2 * k) * r) / 10000)) * 10000
            if (v - l if k else h - v) > 270000:
                tasks.append(
                    (
                        -((v - l if k else h - v) + abs(T[t]) * 0.3e6) * len(d.orbits[t]) ** 0.3,
                        t,
                        k,
                        v,
                    )
                )
    yield from sorted(tasks)


def work(j):
    d, b, steps = existing(j)
    T = template(j)
    y = np.load(here / f"build/baseline{j}.npy")
    path = here / "build" / f"finish{j}"
    st = time.process_time()
    count = 0
    for _, t, k, v in events(d, T):
        if not b[t][0] + 90000 < v < b[t][1] - 90000:
            continue
        if time.process_time() - st > float(os.getenv("BUDGET", 80)):
            break
        c = d.child(b, t, k, v)
        if c is None:
            continue
        u, s = fit.optimize(j, y, c, (0, 355, 275, 0, 0))
        if s[0] < -0.001:
            continue
        if s[0] < 0.0065:
            u, s = fit.optimize(j, u, c, (0, 0, 570, 345, 0))
            if s[0] < 0.001:
                continue
        x = fit.vector(u)
        h = 0 if s[0] > 0.008 else 76
        z = d.score(c, x, h)
        if z <= 0:
            continue
        b = d.child(b, t, 1 - k, v, True)
        count += len(d.orbits[t])
        steps.append([t, k, v, x.tolist(), z, h])
        print(
            j,
            len(steps),
            t,
            k,
            v,
            round(z / 2**52, 6),
            round(time.process_time() - st, 2),
            flush=True,
        )
        if count >= 14:
            count = 0
            y, r = fit.optimize(j, y, b, (0, 400, 700, 390, 0))
            print(j, "root", r[0], flush=True)
    path.write_text(json.dumps(steps))
    y, r = fit.optimize(j, y, b, (0, 440, 990, 780, 180))
    np.save(here / f"build/top{j}", y)
    print(
        j,
        "done",
        len(steps),
        round(r[0], 6),
        round(d.score(b, fit.vector(y), 80) / 2**52, 6),
        round(time.process_time() - st, 2),
        flush=True,
    )


if __name__ == "__main__":
    kernel.init()
    fit.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        team.map(work, list(map(int, sys.argv[1:])), chunksize=1)
