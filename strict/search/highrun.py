from lens import *
from live import leaves
from richstart import seed, ref
import scipy.linalg


def name(j, i, key):
    return home / "build" / ("live%d.%d.%s" % (j, i, key))


def report(j, i, path, out, tt):
    print(
        f"{j} {i} {path} {int(name(j, i, path).exists())} "
        + " ".join(str(round(float(z), 7)) for z in out + [time.process_time() - tt]),
        flush=True,
    )


def save(j, i, path, n):
    name(j, i, path).write_text(json.dumps(n, separators=(",", ":")))


def rational(j, i, b, y, tau, path, depth=9, tol=4e-7):
    w = lifted(j, y, tau)
    s, stats = high.score(data[j][0], b, w, depth, tol)
    if s > 0:
        save(j, i, path, ["P", depth, tol, w])
    return s


def task(key):
    j, i, path = key
    f = name(j, i, path)
    if f.exists():
        return True
    d, b, x = get(j, i, path)
    tt = time.process_time()
    if not b:
        save(j, i, path, ["E"])
        return True
    parent = None
    if os.getenv("RESUME"):
        for n in range(len(path), 0, -1):
            sf = Path(str(name(j, i, path[:n])) + ".state.npz")
            if sf.exists():
                parent = np.load(sf)
                break
    if parent:
        y, tau, rg = parent["y"], parent["t"], parent["G"]
        sched = [(3, 350), (4, 740), (4, 1170), (4, 2170)]
    else:
        X = ref(j, i, b)[0]
        tau = (X @ X.T)[np.triu_indices(21, 1)][d.edges]
        z, a = cost(highfit.old, j, b, x, [0, 0, 320, 460, 80])
        w = seed(z, X, float(os.getenv("WIDTH", ".045")))
        w, r = cost(highfit.hsp, j, b, w, [0, 0, 0, 710, 480])
        rg = remesh.regime(highfit.hsp, 4, 41)
        y = np.r_[w, models.start(z)[1391:]]
        sched = [(2, 395), (3, 780), (4, 1210), (4, 1950)]
    models.config(j, tau, [16, 9, 3, 7], True)
    out = []
    best = -1e30
    keep = None
    for idx, (st, c) in enumerate(sched):
        y, r, rg = remesh.refine(j, b, y, rg, st, c)
        if r < -0.00014 and idx < 2:
            continue
        s = rational(j, i, b, y, tau, path)
        out.extend([r, s])
        if s > 0:
            break
        if s > best:
            keep = (y.copy(), rg.copy())
            best = s
        if idx >= 2 and best < -0.0015:
            break
    if not f.exists() and keep:
        np.savez(str(f) + ".state", y=keep[0], G=keep[1], t=tau)
    report(j, i, path, out, tt)
    return f.exists()


def need(j, i):
    def visit(path):
        if name(j, i, path).exists():
            return
        f = tree / f"flux/build/return/{j}.{i}" / ("r" + path)
        if not f.exists():
            yield path
            return
        if f.read_text().startswith('["B"'):
            for c in "01":
                yield from visit(path + c)

    return list(visit(""))


def jobs(j, i, n):
    return [(j, i, k) for k in sorted(set(k[:n] for k in need(j, i)))]


if __name__ == "__main__":
    setup()
    js = []
    for arg in sys.argv[1:]:
        j, i, n = map(int, arg.split("."))
        js += jobs(j, i, n)
    print("Paths", len(js), flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        rep = team.map(task, js, chunksize=1)
    print("Success", sum(rep), "of", len(js))
