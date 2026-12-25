"""Direct evaluation of the inequality of README.md in floating point.  It documents the formula and is not part of the proof.

    python3 -B ../stored/evaluate.py FILE.xz [COUNT]        in advance/middle, after ../stored/build.sh

For COUNT families of a stored file (default 5) the right side of the theorem is computed from the formula, with all minima taken over fine grids of
feasible points, and compared with the integer value S 2^-52 of verify.cpp.  S must not exceed it, and the gap is the interpolation loss of the tables."""
import sys
from itertools import combinations
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
import format as fmt
U, H2, RANGE = 167.6416224, .806 ** 2, [0, 9, 12, 16, 19, 21, 25]


def graph(row):
    bits = [(int(row[1 + z // 6]) - 63) >> (5 - z % 6) & 1 for z in range(210)]; A = np.zeros((21, 21), int); z = 0
    for i in range(1, 21):
        for j in range(i):
            A[i, j] = A[j, i] = bits[z]; z += 1
    edges = [e for e in combinations(range(21), 2) if A[e]]; faces = [f for f in combinations(range(21), 3) if A[f[0], f[1]] and A[f[0], f[2]] and A[f[1], f[2]]]
    assert len(edges) == 57 and len(faces) == 38
    idx = {e: i for i, e in enumerate(edges)}; third = [[] for _ in edges]; sides = []
    for f in faces:
        s = []
        for a in range(3):
            e = idx[tuple(sorted((f[(a + 1) % 3], f[(a + 2) % 3])))]; s.append((e, 1 - 2 * len(third[e]))); third[e].append(f[a])
        sides.append(s)
    return A, edges, faces, sides, [tuple(sorted(t)) for t in third]


def radial(t, kappa, z):
    P = [np.ones_like(t), t]
    for k in range(1, 6):
        P.append(((2 * k + 1) * t * P[k] - k * P[k - 1]) / (k + 1))
    return kappa / np.sqrt(2 - 2 * t) - 2 * sum(z[l] * P[l + 1] for l in range(6))


def right_side(row, x, fine=2000, grid=(14, 36)):
    x = np.asarray(x, float) / 2 ** 24; A, edges, faces, sides, opp = graph(row); D = A.sum(0)
    F = x[:525].reshape(25, 21); Z = [F[a:b].T @ F[a:b] for a, b in zip(RANGE, RANGE[1:])]
    L, V, uv, p = x[525:546], x[546:603], x[603:945].reshape(57, 6), x[945:966]; a_, b1, b2, z_, kappa = x[987:992]; A1, B1, dl, om = x[992:1049], x[1049:1106], x[1106:1163], x[1163:1220]
    total = -kappa * U - (F ** 2).sum() - 2 * np.pi * L.sum() - 10 * a_ - 7 * b1 - 5 * b2 - 8 * z_ + sum(p[i] * (D[i] - (6 if p[i] >= 0 else 5)) - max(0, abs(p[i]) - z_) for i in range(21))
    norm = np.linalg.norm(uv.reshape(57, 2, 3), axis=2)
    for i, j in combinations(range(21), 2):          # nonedges
        if A[i, j]:
            continue
        com = [k for k in range(21) if A[i, k] and A[j, k]]; c = len(com); on = [e for e in range(57) if opp[e] == (i, j)]; lone = any(not any(A[k, m] for m in com) for k in com)
        if on and not (c >= 3 and lone):
            hi = .546
        else:
            c = 1 if on else c; hi = {0: .02, 1: .398, 2: .351}.get(c, .325)
        lo = 2 * c * .299 ** 2 / (1 + (c - 1) * .792) - 1 if c else -1.
        h, k = norm[on, 0].sum(), norm[on, 1].sum(); price = 2 * a_ + b1 + b2 + p[i] + p[j]; low = np.inf
        for l, u, m in ((lo, min(hi, .44), 0), (.44, hi, 1)):
            if l <= u:
                t = np.linspace(l, u, fine); low = min(low, (radial(t, kappa, [Q[i, j] for Q in Z]) - h * np.sqrt(2 - 2 * t) - k * np.sqrt(2 + 2 * t) + m * price).min())
        total += low
    axis = [np.linspace(.44, .792, grid[1]), np.linspace(.299, .44, grid[0])]
    for f, s in zip(faces, sides):
        low = np.inf
        for w in np.ndindex(2, 2, 2):
            if sum(w) == 3:
                continue
            t = np.meshgrid(*[axis[k] for k in w], indexing="ij"); val = 0.
            G = 1 + 2 * t[0] * t[1] * t[2] - t[0] ** 2 - t[1] ** 2 - t[2] ** 2
            for a in range(3):
                e, sg = s[a]; i, j = edges[e]; ta, tb, tc = t[a], t[(a + 1) % 3], t[(a + 2) % 3]; u, v = uv[e, :3], uv[e, 3:]
                val = val + .5 * (radial(ta, kappa, [Q[i, j] for Q in Z]) + (a_ + b1 - p[i] - p[j]) * w[a]) + sg * V[e] * (ta - .65) + w[a] * sg * (A1[e] + B1[e] * (ta - .44))
                val = val + L[f[a]] * np.arccos((ta - tb * tc) / np.sqrt((1 - tb ** 2) * (1 - tc ** 2)))
                val = val + (sg * u[0] + v[0]) * (tb + tc) / np.sqrt(2 + 2 * ta) + (-1 if a == 1 else 1) * (sg * u[1] + v[1]) * (tc - tb) / np.sqrt(2 - 2 * ta) + (u[2] + sg * v[2]) * np.sqrt(G / (1 - ta ** 2))
                R = tb + tc - 1 - ta; val = val + (dl[e] * R / np.sqrt(G) if w[a] else om[e] * R)
            if sum(w):
                r = 1 - H2; y = [q - H2 for q in t]; val = np.where(r ** 3 + 2 * y[0] * y[1] * y[2] - r * (y[0] ** 2 + y[1] ** 2 + y[2] ** 2) >= 0, val, np.inf)
            low = min(low, val.min())
        total += low
    return total


if __name__ == "__main__":
    import check
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    rows, nodes, bits, x = next(fmt.blocks(sys.argv[1])); pick = np.linspace(0, len(rows) - 1, count).astype(int); gaps = []
    for n in sorted(set(nodes[pick])):
        lib = check.library(n)
        for i in pick[nodes[pick] == n]:
            S = lib.proof(rows[i].ctypes.data, x[i].ctypes.data) / 2 ** 52; T = right_side(rows[i], x[i]); gaps.append(T - S)
            print("family %d, table with %d nodes: integer value %.5f, formula on a grid of feasible points %.5f, difference %.5f" % (i, n, S, T, T - S), flush=True); assert T >= S
    print("the integer value is below the formula in all %d cases, largest difference %.4f" % (len(gaps), max(gaps)))
