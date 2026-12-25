"""Step 2.5. 463 of 488 triangulations are excluded by several vectors each, 25 are left.

    python3 several.py        after kernels/build.sh family; about two minutes with 8 workers

several.xz contains for each triangulation [record, weak, vectors]. A vector is [x, shifts] with 1334 integers x for
kernels/family_faces.cpp and either null or 57 x 96 further integers, free nodal values for the transfer between the
two faces of an edge. For each edge in the list weak the program first shows that it cannot be weak. Every inequality holds
for each choice of weak edges, so the conclusions may be used one after the other. The 25 records without vectors are the
completions of part 3, in the order of cases.json."""
import ctypes as ct
import json
import lzma
import multiprocessing as mp
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

here = Path(__file__).resolve().parent
kernels = here.parent / 'kernels'
sys.path[:0] = [str(here), str(kernels)]
from graphs import triangulation
from price import excluded

if not __debug__ or sys.byteorder != 'little':
    raise RuntimeError('Assertions and a little-endian machine required')
lib = None


def start():
    global lib
    lib = ct.CDLL(str(kernels / 'build/family_faces.so'))
    for f, name in [(lib.read_table, 'tab96-640.bin'), (lib.read_boundary, 'bd96.bin'), (lib.read_extra, 'extra96.bin')]:
        f.argtypes, f.restype = [ct.c_char_p], None
        f(bytes(kernels / 'build/family' / name))
    lib.proof.argtypes, lib.proof.restype = [ct.c_void_p, ct.c_void_p], ct.c_int64
    for f in (lib.assign_shifts, lib.export_table, lib.setforbid):
        f.argtypes, f.restype = [ct.c_void_p], None
    lib.setmark.argtypes, lib.setmark.restype = [ct.c_int], None


def bound(record, x, shifts=None):
    """The value of the inequality and its minima on the faces, by the weak edge."""
    assert len(x) == 1334 and all(type(v) == int for v in x)
    flat = [0] * (57 * 96) if shifts is None else [v for row in shifts for v in row]
    assert len(flat) == 57 * 96
    lib.assign_shifts((ct.c_int32 * (57 * 96))(*flat))
    v = lib.proof(ct.create_string_buffer(record.encode() + b'\n'), (ct.c_int32 * 1334)(*x))
    assert v > -(1 << 63)
    c = (ct.c_int64 * (38 * 8))()
    lib.export_table(c)
    return int(v), [list(c[8 * i:8 * i + 8]) for i in range(38)]


def check(job):
    record, weak, vectors = job
    faces, bounds, fixed = triangulation(record)[2], [bound(record, *v) for v in vectors], [0] * 57
    done = False
    for e in weak:
        done = excluded(faces, bounds, fixed)
        if done:
            break
        if fixed[e] == 1:
            continue
        trial = fixed.copy()
        trial[e] = 2
        assert excluded(faces, bounds, trial), (record, e)
        if fixed[e] == 2:
            done = True
            break
        fixed[e] = 1
    assert done or excluded(faces, bounds, fixed), record
    return len(vectors), len(weak)


def main():
    begin = time.monotonic()
    data = json.loads(lzma.open(here / 'several.xz').read())
    jobs = [row for row in data if row[2]]
    open_ = [record for record, weak, vectors in data if not vectors]
    start()
    with ProcessPoolExecutor(int(os.getenv('WORKERS', 4)), mp.get_context('fork')) as pool:
        counts = list(pool.map(check, sorted(jobs, key=lambda row: -len(row[2]))))
    cases = json.loads((here / 'cases.json').read_text())['cases']
    assert len(data) == len({row[0] for row in data}) == 488 and open_ == [c['record'] for c in cases] and len(open_) == 25
    print(f'PASS {len(jobs)} triangulations excluded by {sum(n for n, _ in counts)} vectors, 25 are left, {time.monotonic() - begin:.0f} s')


if __name__ == '__main__':
    main()
