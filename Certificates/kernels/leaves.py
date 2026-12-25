"""Subdivision trees and their leaves.

A tree excludes a box: every node is a list whose first entry is its kind.
    ["B", t, v, left, right]    left: product t < v. Right: t >= v, also for all images of the pair t under
                                the symmetries of the box
    ["C", t, v, left, right]    left: t < v. Right: t >= v
    ["S", [t1, ...], v, {...}]  simultaneous comparison of several edges with v. The keys are the sets of edges
                                below v, one for each orbit under the symmetries of the box
    ["L", cap, x]               leaf inequality with 1391 integers x on tables with 96 nodes, leaf.cpp
    ["H", cap, x]               the same with 156 nodes
    ["Q", depth, tol, x]        leaf inequality in intervals, x has 1391 numbers, or 2417 with the angular form
    ["P", depth, tol, x]        the same with Legendre degrees up to 11, 2294 or 3320 numbers
    ["T", depth, tol, x, par]   the same with multiples of the tangential forces, force.hpp
A leaf L or H can have a further entry, the weight w > 0 of the function that a statement adds to the energy.

Every leaf must give a positive value: then no configuration in the box has energy at most U = 167.6416224.
The inequalities are in AnalyticArguments/part3_contact_graphs.md, "Leaf inequalities"."""
import ctypes as ct
import hashlib
import json
import lzma
import math
import multiprocessing as mp
import os
import sys
import time
from bisect import bisect_left, bisect_right
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import numpy as np
from flint import fmpz_mat

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
import tables
from boxes import Domain, digest, slot  # noqa: F401

if not __debug__ or sys.byteorder != 'little':
    raise RuntimeError('Assertions and a little-endian machine required')
WORKERS = int(os.getenv('WORKERS', 4))
KAPPA = 991  # position of the coefficient of the energy in the vectors of the kinds L, H and Q
# The interval tables are determined by tables.py. Another version of python-flint may round a last digit
# differently. Then the proof has to be run with its own tables, and these hashes have to be replaced.
TABLES = {96: (640, {'tab96-640.bin': '4ee7003aa5b90f2e232b3c50b3ce58dcda7a8385372dba7f378a157199b0672d',
                     'bd96.bin': '15c72013f0e92c6cbe24face9152c97bf962e0d886ede75523014d1d879b6503',
                     'extra96.bin': '4afc74e445df91ad6d3cbd776f36664394e12ce200252572360fa41ae45f1f44'}),
          156: (768, {'tab156-768.bin': 'b52a437a42ca25384d239e3327cad662581341c2cc780f82c01f206ac00b0a17',
                      'bd156.bin': 'd35503d099ed82ee5a901596aba3ecf0920d1cca3f7868db91cede781e83202c',
                      'extra156.bin': 'ca2d185a93609fdd1a0ce85603e8ef2e9bba2d4583a27cbac26f1ab1c01ced9c'})}
integer, interval, axes, domains = {}, {}, {}, {}


def start():
    """Loads the compiled kernels and tables of build/, see build.sh."""
    for n, (m, files) in TABLES.items():
        lib = integer[n] = ct.CDLL(str(here / f'build/leaf{n}.so'))
        for f, (name, h) in zip((lib.read_table, lib.read_boundary, lib.read_extra), files.items(), strict=True):
            path = here / f'build/{n}' / name
            assert hashlib.sha256(path.read_bytes()).hexdigest() == h, name
            f.argtypes, f.restype = [ct.c_char_p], None
            f(bytes(path))
        lib.proof.argtypes, lib.proof.restype = [ct.c_void_p] * 3 + [ct.c_int, ct.c_void_p], ct.c_int64
        axes[n] = []
        for c in range(19):
            nodes = [t * 10**6 for t, _, _ in tables.intervals(n if c == 18 else m, c)]
            axes[n].append(([-(-t.numerator // t.denominator) for t in nodes], [t.numerator // t.denominator for t in nodes]))
    for kind, name in [('Q', 'interval6'), ('P', 'interval11'), ('T', 'force11')]:
        lib = interval[kind] = ct.CDLL(str(here / f'build/{name}.so'))
        lib.check.argtypes, lib.check.restype = [ct.c_void_p] * 3 + [ct.c_int, ct.c_int, ct.c_double, ct.c_void_p], ct.c_double
    interval['T'].price.argtypes, interval['T'].price.restype = [ct.c_void_p], None


def domain(j):
    if j not in domains:
        domains[j] = Domain(j)
    return domains[j]


# ---- leaves in integers: L and H ---------------------------------------------------------------
def ranges(d, b, n):
    """For each pair the nodes that enclose its interval. An end point .44 belongs to one side only."""
    r = []
    for (l, h), c in zip(b, d.types, strict=True):
        u, v = axes[n][c]
        i, j = bisect_right(u, l) - 1, bisect_left(v, h)
        assert 0 <= i <= j < len(v) and u[i] <= l < h <= v[j]
        r.append((i, j))
    return np.array(r, 'i4')


def value_integer(d, b, node, price):
    """Lower bound for E - U, or for the priced function if price is given."""
    n = {'L': 96, 'H': 156}[node[0]]
    cap, x = node[1:3]
    assert type(cap) == int and 0 <= cap <= 4000
    assert len(x) == 1391 and all(type(z) == int and abs(z) <= 2**24 for z in x) and x[KAPPA] > 0
    x, r = np.array(x, '<i4'), ranges(d, b, n)
    if price is None:
        assert len(node) == 3
        p, unit = None, int(x[KAPPA])
    else:
        w = node[3]
        assert type(w) == int and w > 0 and len(price) == 421
        p = np.array([w * v for v in price], 'i8')
        assert np.abs(p).max() <= 2**24
        p, unit = p.astype('<i4'), w
    z = integer[n].proof(ct.create_string_buffer(d.record.encode() + b'\n'), x.ctypes.data, r.ctypes.data, cap,
                         None if p is None else p.ctypes.data)
    assert z > -(1 << 63)
    return Fraction(int(z), unit * 2**28)


# ---- leaves in intervals: Q, P and T -----------------------------------------------------------
def angular_form(d, z):
    """The matrix of the quadratic forms of all faces in the 57 products and in the 114 angles, restricted to
    the subspace on which the angles at every vertex have the sum zero. The centers must be consistent."""
    position = {p: k for k, p in enumerate(d.edges)}
    H, A = np.zeros((171, 171), dtype=np.int64), np.zeros((171, 150), dtype=np.int64)
    np.fill_diagonal(A[:57, :57], 1)
    centers, angles = [None] * 57, [[] for _ in range(21)]
    for j, f in enumerate(d.faces):
        idx = [position[slot(f[(i + 1) % 3], f[(i + 2) % 3])] for i in range(3)] + [57 + 3 * j + i for i in range(3)]
        for i, k in enumerate(f):
            angles[k].append(idx[i + 3])
            p, val = idx[i], z[27 * j + 3 + i]
            assert centers[p] is None or centers[p] == val
            centers[p] = val
        q = 27 * j + 6
        for i, u in enumerate(idx):
            for w in idx[i:]:
                H[u, w] += z[q]
                if u != w:
                    H[w, u] += z[q]
                q += 1
    n = 57
    for ring in angles:
        for i in ring[:-1]:
            A[i, n], A[ring[-1], n] = 1, -1
            n += 1
    assert n == 150 and None not in centers
    return A.T @ H @ A


def positive_definite(H):
    """Exact test: an integer matrix V, a rounded inverse Cholesky factor, makes V H V^t diagonally dominant."""
    V = np.rint(np.linalg.inv(np.linalg.cholesky(H / 2**34)) * 2**30).astype('i8')
    assert np.abs(V).max() < 2**55
    V = fmpz_mat(V.tolist())
    for i, r in enumerate((V * fmpz_mat(H.tolist()) * V.transpose()).tolist()):
        assert 2 * int(r[i]) > sum(abs(int(x)) for x in r)


def force_code(par):
    """The input of force.hpp."""
    centers, rows = par
    assert len(centers) == 210 and all(type(t) is int and -(2**34) <= t and 5 * t <= 4 * 2**34 for t in centers)
    assert 0 < len(rows) <= 64
    code = centers + [len(rows)]
    for x, y, r, costs in rows:
        assert type(x) == type(y) == type(r) == int and 0 <= x < 21 and 0 <= y < 21 and x != y
        assert abs(r) <= 2**34 and len(costs) == 19
        code = code + [x, y, r]
        for a, b in costs:
            assert type(a) == type(b) == int and 1 <= min(a, b) <= max(a, b) <= 2**36
            code += [a, b]
    assert len(code) == 211 + 41 * len(rows)
    return np.array(code, 'i8')


def value_interval(d, b, node):
    kind, depth, tol, x = node[:4]
    n, kappa = (1391, KAPPA) if kind == 'Q' else (2294, KAPPA + 903)
    assert type(depth) == int and 3 <= depth <= 10 and type(tol) in (float, int) and 0 <= tol <= 0.01
    assert len(x) in (n, n + 27 * 38) and all(type(z) is int and abs(z) <= 2**42 for z in x) and x[kappa] == 2**34
    assert all(l <= a < h <= u for (l, u), (a, h) in zip(d.root, b, strict=True))
    lib = interval[kind]
    if len(x) > n:
        positive_definite(angular_form(d, x[n:]))
    if kind == 'T':
        code = force_code(node[4])  # keep a reference during the call
        lib.price(code.ctypes.data)
    else:
        assert len(node) == 4
    z, v, report = np.array(x, 'i8'), np.array(b, 'i4'), np.zeros(251)
    s = lib.check(ct.create_string_buffer(d.record.encode() + b'\n'), v.ctypes.data, z.ctypes.data, int(len(x) > n), depth, tol,
                  report.ctypes.data)
    assert math.isfinite(s)
    return Fraction.from_float(s)


# ---- trees -------------------------------------------------------------------------------------
def visit(d, b, node, jobs, price=None, close=None, opened=None, path=''):
    """Collects the leaves of a tree as jobs (case, box, node, price). close, if given, is applied to every new
    box and returns a smaller one or None: further inequalities that hold in the statement. opened collects the
    boxes of nodes ["O"], which the tree leaves open. The cuts B and S replace the minimizer by a relabelled one. This
    is not possible if a further assumption about the minimizer is used, that is with price or close."""
    assert b is not None and isinstance(node, list) and node
    kind = node[0]
    assert kind not in ('B', 'S') or price is None and close is None
    if kind in ('B', 'C'):
        _, t, v, left, right = node
        parts = d.children(b, t, v) if kind == 'B' else (d.child(b, t, 1, v), d.child(b, t, 0, v))
        for bit, c, sub in zip('01', parts, (left, right)):
            visit(d, close(c) if close else c, sub, jobs, price, close, opened, path + bit)
    elif kind == 'S':
        _, keys, v, trees = node
        words = simultaneous(d, b, keys, v)
        assert sorted(trees) == sorted(','.join(map(str, s)) for s in words)
        for s in words:
            c = [q.copy() for q in b]
            for t in keys:
                c[t][1 if t in s else 0] = v
            visit(d, c if d.refine(c) else None, trees[','.join(map(str, s))], jobs)
    elif kind == 'O':
        assert opened is not None and path not in opened
        opened[path] = b
    else:
        assert kind in ('L', 'H') or (kind in ('Q', 'P', 'T') and price is None)
        jobs.append((d.j, b, node, price))


def simultaneous(d, b, keys, v):
    """The sets of products below v, one for each orbit under the symmetries that preserve b and the keys."""
    assert len(set(keys)) == len(keys) and all(t in d.edges and b[t][0] < v < b[t][1] for t in keys)
    maps = [p for p in d.perms if sorted(p[t] for t in keys) == sorted(keys) and all(b[p[t]] == b[t] for t in range(210))]
    assert maps
    words = [s for k in range(len(keys) + 1) for s in combinations(keys, k)]
    seeds, covered = [], set()
    for s in words:
        if s not in covered:
            seeds.append(s)
            covered.update(tuple(sorted(p[t] for t in s)) for p in maps)
    assert covered == set(words)
    return seeds


def value(job):
    j, b, node, price = job
    begin = time.process_time()
    d = domains[j]
    v = value_integer(d, b, node, price) if node[0] in ('L', 'H') else value_interval(d, b, node)
    return v, time.process_time() - begin


def check(jobs, text):
    """Evaluates all leaves in parallel and requires positive values. Returns the values."""
    if not integer:
        start()
    for j in {job[0] for job in jobs}:
        domain(j)
    begin = time.monotonic()
    order = sorted(range(len(jobs)), key=lambda k: jobs[k][2][0] in ('L', 'H'))  # the slow kinds first
    with ProcessPoolExecutor(WORKERS, mp.get_context('fork')) as pool:  # reports a crash of a kernel
        out = list(pool.map(value, [jobs[k] for k in order]))
    values = [None] * len(jobs)
    for k, (v, _) in zip(order, out, strict=True):
        values[k] = v
    bad = [(k, jobs[k][0], jobs[k][2][0], float(v)) for k, v in enumerate(values) if v <= 0]
    assert not bad, bad[:10]
    kinds = ' '.join(f'{k}:{n}' for k, n in sorted(Counter(job[2][0] for job in jobs).items()))
    print(f'PASS {text}: {len(jobs)} leaves ({kinds}), smallest value {float(min(values)):.3e}, '
          f'cpu {sum(t for _, t in out):.0f} s, wall {time.monotonic() - begin:.0f} s', flush=True)
    return values


def load(path):
    return json.loads(lzma.decompress(Path(path).read_bytes()))


def stored(path, data):
    """Compares a computed result with its stored form. With --write the file is written."""
    text = json.dumps(data, separators=(',', ':')) + '\n'
    if '--write' in sys.argv:
        Path(path).write_text(text)
    assert Path(path).read_text() == text, f'{path} differs'
