"""Steps 2.2 and 2.3. All triangulations that can be completions, by plantri 5.8.

    python3 enumeration.py        about one minute with 8 workers, after degrees.py

The program compiles plantri with the filter filter.c, generates the 4-connected triangulations with 21 vertices in 16
parts, and applies agree.cpp to the result. build/remaining.g6 contains the graph6 records that are left. vectors.py checks
that each of them is excluded by a stored certificate or is one of the 488 records of several.xz.
The completeness of the enumeration by plantri is not proved here."""
import hashlib
import os
import re
import subprocess
import tarfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions required')
here = Path(__file__).resolve().parent
build, PARTS = here / 'build', 16
# Triangulations with maximum degree at most 8, by classes: no degree 7 or 8, one 7, two, three or more, a degree 8.
CENSUS = [1174, 18337, 129786, 3001651, 33205663]


def part(j):
    raw, left = build / f'part{j}.g6', build / f'left{j}.g6'
    run = subprocess.run([build / 'plantri', '-c4g', '21', f'{j}/{PARTS}', raw], capture_output=True, text=True, check=True)
    rows = [tuple(map(int, r)) for r in re.findall(r'class (\d) (\d+) (\d+)', run.stderr)]
    assert [r[0] for r in rows] == list(range(5)) and raw.stat().st_size == 37 * sum(r[2] for r in rows)
    out = subprocess.run([build / 'agree', build / 'shared_table.bin', raw, left], capture_output=True, text=True, check=True)
    counts = list(map(int, out.stdout.split()))
    assert counts[0] * 37 == raw.stat().st_size and counts[2] * 37 == left.stat().st_size
    raw.unlink()
    return rows, counts


def main():
    archive = here / 'plantri58.tar.gz'
    assert hashlib.sha256(archive.read_bytes()).hexdigest() == 'e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8'
    with tarfile.open(archive) as f:
        (build / 'plantri.c').write_bytes(f.extractfile('plantri58/plantri.c').read())
    subprocess.run(['gcc', '-O3', '-march=native', '-DMAXN=22', '-DPLUGIN=../filter.c', 'plantri.c', '-o', 'plantri'], cwd=build, check=True)
    subprocess.run(['g++', '-std=c++20', '-O3', '-march=native', '-I', '../kernels', 'agree.cpp', '-o', 'build/agree'], cwd=here, check=True)
    with ThreadPoolExecutor(int(os.getenv('WORKERS', 4))) as pool:  # each part runs two other programs
        parts = list(pool.map(part, range(PARTS)))
    census = [sum(rows[k][1] for rows, _ in parts) for k in range(5)]
    first = sum(r[2] for rows, _ in parts for r in rows)
    pairs, left = (sum(counts[k] for _, counts in parts) for k in (1, 2))
    assert census == CENSUS
    records = b''.join((build / f'left{j}.g6').read_bytes() for j in range(PARTS)).splitlines(keepends=True)
    assert len(records) == left == len(set(records)) and all(len(r) == 37 for r in records)
    (build / 'remaining.g6').write_bytes(b''.join(sorted(records)))
    print(f'PASS enumeration: {sum(census)} triangulations with degrees 4 to 8, {first} left by the degrees, '
          f'{first - pairs} by common neighbours, {left} by equal products')


if __name__ == '__main__':
    main()
