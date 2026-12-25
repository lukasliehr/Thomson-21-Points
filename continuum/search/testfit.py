"""Numerical dual search functions. Use the independent replay for all conclusions."""

import numpy as np
import ctypes as ct
import sys, os, time, json, itertools
from pathlib import Path
import multiprocessing as mp

here = Path(__file__).resolve().parents[1]
tree = here.parent
p = list(itertools.combinations(range(21), 2))
F = json.loads((tree / "advance/final/frontier.json").read_text())
rows = [r["record"].encode() + b"\n" for r in F["cases"]]
old = [int(x.split()[2]) for x in (tree / "handoff/cases.tsv").read_text().splitlines()[1:]]


def setup():
    global fit
    fit = ct.CDLL(str(here / "build" / os.getenv("FITTER", "fit.so")))
    fit.warm.argtypes = [ct.c_void_p] * 5
    fit.warm.restype = ct.c_int
    fit.config_fast.argtypes = [ct.c_void_p]
    fit.config_fast.restype = None
    fit.init_warm.restype = None
    params = np.array(
        [
            0.025,
            0.135,
            0.42,
            0.55,
            0.048,
            0.0,
            0.005,
            0.00024,
            0.000055,
            24,
            1.0,
            0.0,
            1.0,
            -1.0,
            0.000015,
            1.0,
        ]
    )
    fit.config_fast(params.ctypes.data)
    fit.init_warm()


def start(j):
    import io, lzma

    return np.load(
        io.BytesIO(lzma.decompress((here / "search/starts.xz").read_bytes())), allow_pickle=False
    )[j]


def optimize(j, y, bounds, schedule=(0, 1300, 750, 250, 0)):
    z = np.ascontiguousarray(bounds, dtype="d") / 1e6
    assert z.shape == (210, 2) and y.shape == (1391,)
    x = y.copy()
    steps = np.array(schedule, "i4")
    report = np.zeros(6)
    fit.warm(
        ct.create_string_buffer(rows[j]),
        steps.ctypes.data,
        x.ctypes.data,
        z.ctypes.data,
        report.ctypes.data,
    )
    return x, report


def vector(x):
    y = x.copy()
    amp = max(
        1.0,
        np.abs(y[:525]).max() ** 2,
        np.abs(y[525:]).max(),
        (y[:525].reshape(25, 21) ** 2).sum(0).max() / 6,
    )
    y[:525] /= np.sqrt(amp)
    y[525:] /= amp
    return np.rint(y * (1 << 24)).astype("<i4")


def init(j):
    t = time.process_time()
    b = F["cases"][j]["intervals"]
    x, r = optimize(j, start(j), b, (0, 1800, 1200, 710, 190))
    np.save(here / f"build/seed{j}", x)
    print(
        j,
        r.round(6),
        round(time.process_time() - t, 3),
        "prices",
        x[1163:1220].max(),
        x[1334:].max(),
        flush=True,
    )


if __name__ == "__main__":
    setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(init, [int(j) for j in sys.argv[1:]] or range(25), chunksize=1)
