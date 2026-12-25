"""Refine the remaining possible diagonals and selected side intervals."""

from testbranch import *
from random import Random


def work2(j):
    d, b, steps = existing(j)
    cen = template(j)
    src = here / "build" / f"after{j}"
    save = here / "build" / f"focus{j}.npy"
    if src.exists():
        steps = json.loads(src.read_text())
        if steps and steps[-1][0] < 0:
            return
        b = d.root
        for t, k, v, x, z in steps:
            b = d.child(b, t, 1 - k, v, True)
    y = np.load(save if save.exists() else here / f"build/seed{j}.npy")
    if not save.exists():
        y, r = fit.optimize(j, y, b, (0, 700, 1100, 610, 140))
    st = time.process_time()

    def commit(t, k, v, x, z):
        steps.append([t, k, v, x.tolist() if x is not None else [], z])
        src.write_text(json.dumps(steps))
        print(
            j,
            len(steps),
            t,
            k,
            v,
            "score",
            round(z / 2**52, 7),
            "time",
            round(time.process_time() - st, 2),
            flush=True,
        )

    def full(y):
        x = fit.vector(y)
        r = d.score(b, x)
        if r > 0:
            commit(-1, 0, 0, x, r)
            return True
        print(
            j,
            len(steps),
            "root",
            round(r / 2**52, 6),
            "forced",
            sum(b[t][0] >= 440000 for t in d.edges),
            flush=True,
        )
        return False

    if full(y):
        return
    rng = Random(10 + j)

    def events():
        critical = sorted(
            [t for t in d.edges if t == d.orbits[t][0] and cen[t] < 0.5],
            key=lambda t: (-len(d.orbits[t]), cen[t]),
        )
        for k, v in [
            (1, 365000),
            (0, 515000),
            (1, 380000),
            (0, 490000),
            (1, 350000),
            (0, 545000),
            (1, 395000),
            (0, 475000),
        ]:
            for t in critical:
                yield t, k, v
        for t in d.edges:
            if b[t][0] < 440000 and cen[t] > 0.57 and t == d.orbits[t][0]:
                yield t, 1, 440000
        # The opposite products affect the hinge even under a strong assignment.
        for t in critical:
            q = d.opp[d.edges.index(t)]
            for k, v in [(1, 270000), (0, 480000), (1, 310000), (0, 455000)]:
                yield q, k, v
        todo = []
        for t in d.edges:
            if t != d.orbits[t][0] or cen[t] < 0.5:
                continue
            for v in [65000, 95000]:
                for k, s in [(0, 1), (1, -1)]:
                    z = int(round((cen[t] * 1e6 + s * v) / 5000)) * 5000
                    lack = (z - b[t][0]) if k else (b[t][1] - z)
                    if lack > 16000:
                        todo.append((-(lack + v - 50000) * len(d.orbits[t]), t, k, z))
        for _, t, k, v in sorted(todo):
            yield t, k, v

    n = 0
    for t, k, v in events():
        if time.process_time() - st > float(os.getenv("BUDGET", 125)):
            break
        if not b[t][0] + 4000 < v < b[t][1] - 4000:
            continue
        c = d.child(b, t, k, v)
        if c is None:
            z = 2**62
            x = None
        else:
            u, rep = fit.optimize(j, y, c, (0, 480, 500, 130, 0))
            if rep[0] < -0.004:
                continue
            if rep[0] < 0.006:
                u, rep = fit.optimize(j, u, c, (0, 0, 790, 630, 0))
                if rep[0] < 0.0008:
                    continue
            x = fit.vector(u)
            z = d.score(c, x)
            if z <= 0:
                if z < -0.0025 * 2**52:
                    continue
                u, rep = fit.optimize(j, u, c, (0, 0, 530, 880, 230))
                x = fit.vector(u)
                z = d.score(c, x)
                if z <= 0:
                    continue
        commit(t, k, v, x, z)
        b = d.child(b, t, 1 - k, v, True)
        if b is None:
            print(j, "EMPTY", flush=True)
            return
        n += len(d.orbits[t])
        if n >= 4:
            y, r = fit.optimize(j, y, b, (0, 0, 940, 920, 290))
            np.save(save, y)
            n = 0
            if full(y):
                return
    y, r = fit.optimize(j, y, b, (0, 0, 1550, 1650, 680))
    np.save(save, y)
    if full(y):
        return
    print(j, "open", len(steps), "cpu", round(time.process_time() - st, 3), flush=True)


if __name__ == "__main__":
    kernel.init()
    fit.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        team.map(work2, [int(i) for i in sys.argv[1:]], chunksize=1)
