from reach import *
from probe import pack, scalar


def sub(j, i, key):
    d, b, y = problem(j, i)
    parent = here / f"build/tree{j}-{i}"
    seq = []
    for n, r in enumerate(key):
        f = parent / ("r" + key[:n])
        _, t, v = json.loads(f.read_text())
        a = b[t]
        b = split(d, b, t, v)[int(r)]
        seq.append((r, t, v))
        y = np.load(str(f) + ".npy")
    return d, b, y, seq


def examine(job):
    j, i, key = job
    out = here / f"build/tree{j}-{i}"
    d, b, old, seq = sub(j, i, key)
    T = template(j)
    t0 = time.process_time()
    tau = T[d.edges]
    y = start(old)
    config(j, tau, [16, 9, 3, 7], True)
    print(j, i, key, "cuts", seq, flush=True)
    for it in [(0, 0, 500, 680, 200), (0, 0, 0, 880, 650), (0, 0, 0, 0, 1800)]:
        y, r = warm(j, y, b, it)
        v = pack(j, tau, y)
        sc, stats = scalar.verify(d, b, v, 8, 2.0e-7)
        print(
            j,
            i,
            key,
            r.round(6).tolist(),
            round(sc, 7),
            round(time.process_time() - t0, 2),
            flush=True,
        )
        if sc > 0:
            (out / ("r" + key)).write_text(json.dumps(["Q", 8, 2.0e-7, v], separators=(",", ":")))
            return
        np.save(out / ("m" + key), y)
        if sc < -0.005:
            break


if __name__ == "__main__":
    init()
    scalar.init()
    jobs = [
        (j, i, s)
        for j, i in menu()
        if len(patterns[str(j)]["changes"][i]) == 4
        for s in holes(j, i)
    ]
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        team.map(examine, jobs, chunksize=1)
