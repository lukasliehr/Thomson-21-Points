from pathlib import Path
import sys, ctypes as ct, os, time, json
import lzma
from functools import lru_cache
import numpy as np
import multiprocessing as mp

here = Path(__file__).resolve().parents[1]
tree = here.parent
sys.path.insert(1, str(here))
sys.path.insert(2, str(tree / "continuum/search"))
from grow import template
from contacts import inputs, exact
import testfit as fit
from kernel import rows, slot, F, pairs

data = inputs()
patterns = json.loads((tree / "continuum/open_patterns.json").read_text())


def init():
    global lib
    os.environ["FITTER"] = str(here / "build" / os.getenv("MODEL", "model.so"))
    fit.setup()
    lib = fit.fit
    lib.lift_setup.argtypes = [ct.c_void_p] * 3 + [ct.c_int]
    lib.lift_setup.restype = None
    lib.metric_beta.argtypes = [ct.c_void_p] * 2
    lib.metric_beta.restype = ct.c_double


@lru_cache(maxsize=1)
def previous():
    with lzma.open(tree / "continuum/lower.xz") as src:
        return json.load(src)


def first_leaf(node):
    if node[0] == "E":
        return None
    if node[0] == "B":
        return first_leaf(node[3]) or first_leaf(node[4])
    assert node[0] in ("L", "H")
    return node[-1]


def problem(j, i):
    d, b, keys = data[j]
    S = patterns[str(j)]["changes"][i]
    c = exact(d, b, S)
    f = tree / "continuum/build/enclosure" / f"{j}.{i}.npy"
    if f.exists():
        y = np.load(f, allow_pickle=False)
    else:
        # A self-contained numerical seed from the previous signed certificate.
        flag, node = previous()[str(j)][i]
        assert flag == S
        y = np.array(first_leaf(node), dtype=float) / 2**24
        scale = y[991]
        assert scale > 0
        y[:525] /= np.sqrt(scale)
        y[525:] /= scale
        y[945:991] = 0
    return d, c, y


def config(j, t, params, enabled):
    a = np.asarray(params, dtype=float)
    lib.lift_setup(ct.create_string_buffer(rows[j]), t.ctypes.data, a.ctypes.data, int(enabled))


def warm(j, y, b, sched):
    z = np.ascontiguousarray(b, dtype="d") / 1e6
    x = np.ascontiguousarray(y, dtype="d").copy()
    assert z.shape == (210, 2) and len(x) == 1391 + 24 * 38
    steps = np.array(sched, "i4")
    report = np.zeros(6)
    lib.warm(
        ct.create_string_buffer(rows[j]),
        steps.ctypes.data,
        x.ctypes.data,
        z.ctypes.data,
        report.ctypes.data,
    )
    return x, report


def start(y, initial=0.12):
    out = np.zeros(38 * 24 + 1391)
    out[:1391] = y
    out[1391:].reshape(38, 24)[:, [0, 4, 8]] = initial
    return out


def beta(j, x):
    return lib.metric_beta(ct.create_string_buffer(rows[j]), x.ctypes.data)


def job(arg):
    j, i, choice = arg
    g, b, old = problem(j, i)
    t0 = time.process_time()
    cent = template(j)[g.edges]
    tests = [(0, 0, 0, 0), (7, 4, 2, 18), (14, 12, 6, 12), (30, 22, 32, 14), (6, 3, 7, 5)]
    params = tests[choice]
    config(j, cent, params, choice > 0)
    y = start(old)
    for it in [(0, 490, 450, 0, 0), (0, 0, 630, 550, 200), (0, 0, 0, 840, 560)]:
        y, r = warm(j, y, b, it)
        print(
            j,
            i,
            choice,
            round(time.process_time() - t0, 3),
            r.round(6).tolist(),
            round(beta(j, y), 6),
            np.max(abs(y[1391:].reshape(38, 24)), 0)[[0, 9, 15]].round(4).tolist(),
            flush=True,
        )
        np.save(here / f"build/{j}-{i}-{choice}", y)


if __name__ == "__main__":
    init()
    jobs = [
        (j, i, s) for j, i in [(8, 0), (3, 0), (3, 6), (7, 0), (8, 1), (3, 212)] for s in range(5)
    ]
    with mp.get_context("fork").Pool(5) as team:
        team.map(job, jobs, chunksize=1)
