"""Step 2.4. 256,386 triangulations are excluded by one integer vector each.

    python3 vectors.py [FILE ...]        after kernels/build.sh family; about three minutes with 8 workers

A file in vectors/ holds one block of at most 4096 triangulations. All numbers are little-endian:
    u32 N, u32 w        number of triangulations, bytes of a stored number (2 or 4)
    37 N bytes          graph6 records with the newline
    N bytes             nodes n per edge in the table that the inequality uses: 24, 36, 60 or 96
    N bytes             number q of fractional bits
    1220 w N bytes      the lowest bytes of all numbers, coordinate by coordinate, then the next bytes, and so on
A stored number is a signed integer v, and the vector for kernels/family.cpp is x = v * 2^(24-q). The program requires
a positive value for every triangulation. If build/remaining.g6 exists, it also checks that every triangulation that the
enumeration leaves is excluded here or is one of the 488 records of several.xz. Both together cover step 2.2 to 2.4."""
import ctypes as ct
import json
import lzma
import multiprocessing as mp
import os
import struct
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'kernels'))
from graphs import canonical

if not __debug__ or sys.byteorder != 'little':
    raise RuntimeError('Assertions and a little-endian machine required')
here = Path(__file__).resolve().parent
tables = here.parent / 'kernels/build/family'
LENGTH, NODES = 1220, (24, 36, 60, 96)
loaded = {}


def blocks(path):
    """The records, the nodes and the vectors of a file."""
    with lzma.open(path) as f:
        while head := f.read(8):
            n, w = struct.unpack('<II', head)
            assert 0 < n <= 4096 and w in (2, 4)
            size = n * (37 + 2 + w * LENGTH)
            b = f.read(size)
            assert len(b) == size
            records, nodes = np.frombuffer(b, 'u1', 37 * n).reshape(n, 37), np.frombuffer(b, 'u1', n, 37 * n)
            bits = np.frombuffer(b, 'u1', n, 38 * n).astype(np.int64)
            v = np.ascontiguousarray(np.frombuffer(b, 'u1', w * LENGTH * n, 39 * n).reshape(w, LENGTH, n).transpose(2, 1, 0))
            v = v.view(f'<i{w}')[:, :, 0].astype(np.int64)
            assert np.all(bits <= 24) and np.all((records[:, 0] == 84) & (records[:, 36] == 10))
            x = v * (1 << (24 - bits))[:, None]
            assert np.abs(x).max() < 1 << 31
            yield records, nodes, np.ascontiguousarray(x, dtype=np.int32)


def library(n):
    lib = ct.CDLL(str(here.parent / 'kernels/build/family.so'))
    lib.proof.argtypes, lib.proof.restype = [ct.c_void_p, ct.c_void_p], ct.c_int64
    names = next(tables.glob(f'tab{n}-*.bin')), tables / f'extra{n}.bin', tables / f'bd{n}.bin'
    for f, name in zip((lib.read_table, lib.read_extra, lib.read_boundary), names):
        f.argtypes, f.restype = [ct.c_char_p], None
        f(bytes(name))
    return lib


def check(job):
    """All triangulations of a file that use the table with n nodes: their records and the least value."""
    path, n = job
    if n not in loaded:  # the library holds one table at a time
        loaded.clear()
        loaded[n] = library(n)
    out, least = [], None
    for records, nodes, x in blocks(path):
        for i in np.nonzero(nodes == n)[0]:
            v = loaded[n].proof(records[i].ctypes.data, x[i].ctypes.data)
            assert v > 0, ('not excluded', path, int(i))
            least = v if least is None else min(least, v)
            out.append(records[i].tobytes())
    return out, least


def main():
    begin = time.monotonic()
    files = [Path(a) for a in sys.argv[1:]] or sorted((here / 'vectors').glob('*.xz'))
    with ProcessPoolExecutor(int(os.getenv('WORKERS', 4)), mp.get_context('spawn')) as pool:
        parts = list(pool.map(check, [(str(p), n) for n in NODES for p in files]))
    excluded = [r for out, _ in parts for r in out]
    assert len(set(excluded)) == len(excluded)
    least = min(v for _, v in parts if v is not None) / 2**52
    print(f'PASS {len(excluded)} triangulations excluded by one vector each, least value {least:.2e}, {time.monotonic() - begin:.0f} s')
    remaining = here / 'build/remaining.g6'
    if not sys.argv[1:]:
        assert len(excluded) == 256386
        if remaining.exists():
            several = {r.encode() + b'\n' for r, _, _ in json.loads(lzma.open(here / 'several.xz').read())}
            assert len(several) == 488 and several.isdisjoint(excluded)
            stored, records = set(excluded) | several, remaining.read_bytes().splitlines(keepends=True)
            # Most records agree as strings. The labels of the others depend on how plantri is started.
            a, b = ([canonical(r.decode().strip()) for r in x] for x in (set(records) - stored, stored - set(records)))
            assert len(set(records)) == len(records) and set(a) <= set(b)
            print(f'PASS the {len(records)} triangulations that the enumeration leaves are among these and the 488 of several.xz, '
                  f'{len(a)} of them with other labels')
        else:
            print('build/remaining.g6 does not exist. Run enumeration.py to compare the lists.')


if __name__ == '__main__':
    main()
