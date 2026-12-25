"""Writes the stored vectors.  Not part of the proof: check.py verifies the result without this program.

    python3 -u ../stored/export.py high|low [COUNT]        in advance/middle, after prepare.sh and with ../degrees/grouped.g6 resp. low0.g6

The proposals are those of sweep.py, low.py and late.py with the same schedules.  An accepted vector is rounded to as few fractional bits as
the integer comparison allows.  The families of m5.g6 and low3.g6 have stored factors in advance/middle/high and advance/compact and are left out.
Every other family must get a vector."""
import os, sys, time
from pathlib import Path
sys.path[:0] = [".", str(Path(__file__).resolve().parent)]
import numpy as np
import ctypes as ct
import multiprocessing as mp
from sweep import opt, lib, load, propose
import format as fmt
SHORT, LONG = [0, 0, 64, 22, 0, 2, 1], [0, 0, 140, 110, 115, 2, 1]
PASSES = {"high": [(24, SHORT), (36, SHORT), (36, LONG), (60, [0, 0, 230, 260, 300, 2, 1]), (96, [0, 0, 700, 780, 1300, 2, 1])], "low": [(24, SHORT), (36, SHORT), (36, LONG)]}
SOURCE = {"high": ("../degrees/grouped.g6", "m5.g6"), "low": ("low0.g6", "low3.g6")}


def scaled(x):
    """the real vector in the units of the checker, as in bench.check"""
    x = np.array(x, dtype=float); x[987:991] **= 2; x[1106:1220] **= 2
    amp = max(1., np.abs(x[:525]).max() ** 2, np.abs(x[525:]).max(), (x[:525].reshape(25, 21) ** 2).sum(0).max() / 6)
    x[991] = 1; x[:525] /= np.sqrt(amp); x[525:] /= amp
    return x


def attempt(row, y, q):
    v = np.rint(y * (1 << q)); v[991] = max(v[991], 1)
    if np.abs(v).max() > 32767:
        return None
    xi = np.ascontiguousarray(v * (1 << (24 - q)), dtype=np.int32)
    return v.astype(np.int16) if lib.proof(row.ctypes.data, xi.ctypes.data) > 0 else None


def one(row, y):
    best = None; q = 7
    v = attempt(row, y, q)
    if v is not None:
        while v is not None:
            best = (q, v); q -= 1; v = attempt(row, y, q) if q >= 4 else None
        return best
    for q in (8, 9, 10, 11, 12, 13, 14):
        v = attempt(row, y, q)
        if v is not None:
            return q, v
    xi = np.ascontiguousarray(np.rint(y * (1 << 24)), dtype=np.int32)      # a borderline family: keep the vector of the original program
    return (24, xi) if lib.proof(row.ctypes.data, xi.ctypes.data) > 0 else None


def part(raw):
    _, x = propose(raw, SCHED); out = []
    for r, f in zip(raw, x):
        out.append(one(r, scaled(f)) if np.isfinite(f).all() and np.abs(f).max() < 50 else None)
    return out


def main(kind, count):
    global SCHED
    src, rest = SOURCE[kind]; raw = np.frombuffer(Path(src).read_bytes(), "u1").reshape(-1, 37)
    skip = set(Path(rest).read_bytes().splitlines(keepends=True)); keep = [i for i, r in enumerate(raw) if r.tobytes() not in skip]; assert len(keep) == len(raw) - len(skip); raw = raw[keep]; total = len(raw)
    if count:
        raw = raw[np.linspace(0, total - 1, count).astype(int)]
    done = [None] * len(raw); left = np.arange(len(raw)); w = int(os.getenv("WORKERS", 8))
    for n, sched in PASSES[kind]:
        load(n); SCHED = np.array(sched, "i"); t = time.monotonic()
        with mp.get_context("fork").Pool(w) as pool:
            res = [y for z in pool.map(part, np.array_split(raw[left], max(1, min(len(left), w * 16))), chunksize=1) for y in z]
        for i, y in zip(left, res):
            if y is not None:
                done[i] = (n, *y)
        now = np.array([i for i in left if done[i] is None], int)
        qs = [done[i][1] for i in left if done[i] is not None]
        print(kind, "nodes", n, "schedule", sched, len(left), "->", len(now), "bits", dict(zip(*map(list, np.unique(qs, return_counts=True)))), "wall %.0f s" % (time.monotonic() - t), flush=True)
        left = now
        if not len(left):
            break
    assert not len(left), "%d families without a vector" % len(left)
    keep = [i for i in range(len(raw)) if done[i] is not None]; out = []
    short, wide = [i for i in keep if done[i][2].dtype == np.int16], [i for i in keep if done[i][2].dtype == np.int32]; print(kind, "stored with 32 bits:", len(wide), flush=True)
    for c in [z[a:a + 4096] for z in (short, wide) for a in range(0, len(z), 4096)]:
        out.append(fmt.encode(raw[c], np.array([done[i][0] for i in c]), np.array([done[i][1] for i in c]), np.stack([done[i][2] for i in c])))
    dest = Path(os.getenv("DEST", ".")); jobs = [([b], str(dest / ("%s-%02d.xz" % (kind, a)))) for a, b in enumerate(out)]
    with mp.get_context("fork").Pool(w) as pool:
        pool.starmap(fmt.compress, jobs, chunksize=1)
    size = sum(Path(p).stat().st_size for _, p in jobs)
    print(kind, len(keep), "vectors in", len(jobs), "files, %.1f MB, %.0f bytes per family" % (size / 1e6, size / max(1, len(keep))), flush=True)


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 0)
