"""Use the two-face minimum ranges to complete selected partial trees."""

from balance import *
from reach import holes


def job(arg):
    j, i, key = arg
    out = here / "build" / f"tree{j}-{i}"
    d, b, y = problem(j, i)
    for k, s in enumerate(key):
        f = out / ("r" + key[:k])
        _, t, q = json.loads(f.read_text())
        b = split(d, b, t, q)[int(s)]
        y = np.load(str(f) + ".npy")
    t0 = time.process_time()
    limit = int(os.getenv("NODES", 70))
    visits = 0

    def visit(c, z, path):
        nonlocal visits
        if visits >= limit:
            return False
        visits += 1
        f = out / ("r" + path)
        assert not f.exists()
        if not c:
            f.write_text('["E"]')
            return True
        best = -1.0
        node = None

        def exact(z, dep):
            v = pack(j, None, z)
            s, m = scalar.verify(d, c, v, dep, 1.0e-6)
            return s, ["Q", dep, 1.0e-6, v]

        for num, it in enumerate(
            ([(0, 0, 410, 550, 180)] if path == key else [(0, 0, 265, 215, 0)])
            + [(0, 0, 0, 500, 370), (0, 0, 0, 0, 910)]
        ):
            z, r = fit.optimize(j, z, c, it)
            st = 4 if it[4] else 3
            if r[0] < -0.0013:
                break
            if r[0] < 0.00007:
                continue
            if r[0] > 0.0016:
                vec = fit.vector(z)
                if d.score(c, vec, 88) > 0:
                    node = ["L", 88, vec.tolist()]
                    break
            if num or r[0] > 0.00062:
                q, p = exact(z, 7 if r[0] > 0.0017 else 8)
                if q > 0:
                    node = p
                    break
                best = max(best, q)
                if q < -0.0025:
                    break
        if node is not None:
            f.write_text(json.dumps(node, separators=(",", ":")))
            return True
        choices = opts(d, c, spread(st))
        if not choices or len(path) >= int(os.getenv("DEPTH", 22)):
            print("STOP", j, i, path, float(r[0]), best, flush=True)
            return False
        _, t, q = choices[0]
        l, r = split(d, c, t, q)
        np.save(str(f) + ".npy", z)
        f.write_text(json.dumps(["B", t, q]))
        ok = visit(l, z, path + "0")
        return visit(r, z, path + "1") and ok

    ok = visit(b, y, key)
    print(j, i, key or "-", ok, visits, round(time.process_time() - t0, 2), flush=True)


if __name__ == "__main__":
    setup()
    jobs = [
        (j, i, key)
        for j, i in (map(int, q.split(".")) for q in sys.argv[1:])
        for key in holes(j, i)
    ]
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(job, sorted(jobs, key=lambda p: -len(p[-1])), chunksize=1)
