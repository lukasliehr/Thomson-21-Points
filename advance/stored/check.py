"""Integer check of the stored vectors for the short comparisons.  No optimizer and no floating-point proposal is involved.

    python3 -u ../stored/check.py [high|low ...]       in advance/middle, after ../stored/build.sh has written the tables and check.so

For every stored family the program evaluates the integer comparison of verify.cpp and requires a positive value: no minimizer has a
completion in this family.  The families that are not stored must be exactly the lists m5.g6 and low3.g6, which advance/certificates.sh treats
with its own stored factors.  If ../degrees/grouped.g6 and low0.g6 are present (made by the enumeration) their bytes are compared too."""
import ctypes as ct, hashlib, multiprocessing as mp, os, sys, time
from pathlib import Path
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
import numpy as np
import format as fmt
if not __debug__ or sys.byteorder != "little":
    raise RuntimeError("assertions and a little-endian machine required")
# input list, its number of records and SHA-256 as in advance/checkstreams.py, and the list left to the stored factors
STREAM = {"high": ("../degrees/grouped.g6", 237444, "6ac382dedd4e0e4697e6b50ac6b145a0a4db5512a802b0408411b4f3a89066e5", "m5.g6", 79),
          "low": ("low0.g6", 19430, "f8930a76dbd5c8732a987771fddbb451bf336dc13ca520ef3d8e3d3e65812016", "low3.g6", 409)}


def library(n):
    """the integer comparison of advance/middle/verify.cpp with the table for n nodes"""
    lib = ct.CDLL("./check.so")
    lib.proof.restype = ct.c_int64; lib.proof.argtypes = [ct.c_void_p, ct.c_void_p]
    for f, name in ((lib.read_table, next(Path(".").glob("tab%d-*.bin" % n))), (lib.read_extra, "extra%d.bin" % n), (lib.read_boundary, "bd%d.bin" % n)):
        f.argtypes = [ct.c_char_p]; f.restype = None; f(str(name).encode())
    return lib


LOADED = {}


def one(job):
    """all stored families of a file that use the table with n nodes; returns their records and the least value"""
    path, n = job; out = []; low = None
    if n not in LOADED:      # the library holds one table at a time
        LOADED.clear(); LOADED[n] = library(n)
    lib = LOADED[n]
    for b, (rows, nodes, bits, x) in enumerate(fmt.blocks(path)):
        for i in np.nonzero(nodes == n)[0]:
            v = lib.proof(rows[i].ctypes.data, x[i].ctypes.data)
            assert v > 0, ("not excluded", path, b, int(i))
            low = v if low is None else min(low, v); out.append((b, int(i), rows[i].tobytes()))
    return path, n, out, low


def main(kinds):
    w = int(os.getenv("WORKERS", 8)); start = time.monotonic()
    for kind in kinds:
        src, total, digest, rest, open_ = STREAM[kind]; files = sorted(here.glob(kind + "-*.xz")); assert files
        with mp.get_context("spawn").Pool(w) as pool:
            res = list(pool.imap_unordered(one, [(str(p), n) for n in (24, 36, 60, 96) for p in files], chunksize=1))
        part = {}
        for path, n, out, low in res:
            part.setdefault(path, []).extend(out)
        done = [r for p in files for _, _, r in sorted(part[str(p)])]
        left = Path(rest).read_bytes().splitlines(keepends=True)
        assert len(left) == open_ and len(set(done)) == len(done) == total - open_ and not set(done) & set(left)
        if Path(src).exists():
            raw = Path(src).read_bytes(); assert hashlib.sha256(raw).hexdigest() == digest and len(raw) == 37 * total
            raw = raw.splitlines(keepends=True); assert len(set(raw)) == len(raw) and set(raw) == set(done) | set(left)
            text = "the input list %s has exactly these families" % src
        else:
            text = "input list not present, only the comparisons were checked"
        count = {n: sum(len(o) for _, m, o, _ in res if m == n) for n in (24, 36, 60, 96)}
        print("PASS %s: %d families excluded by stored integer vectors %s, least value %.2e, %d left to the stored factors; %s; %.0f s"
              % (kind, len(done), count, min(l for *_, l in res if l is not None) / 2 ** 52, open_, text, time.monotonic() - start), flush=True)


if __name__ == "__main__":
    main(sys.argv[1:] or ["high", "low"])
