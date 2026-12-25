from pathlib import Path
import sys

wd = Path(__file__).resolve().parents[1]
repo = wd.parent
sys.path.insert(0, str(repo))
sys.path.insert(1, str(wd))
sys.path.insert(1, str(repo / "strict/search"))
from highrun import *
from strict import focus as cases
import math

I, J = np.triu_indices(21, 1)


def centerX(j, i):
    Z = np.loadtxt(repo / "bridge/saddle.txt")
    Z = Z / np.linalg.norm(Z, axis=1)[:, None]
    return Z[np.argsort(st.ta.rec[j, i]["to_record"])]


def diagnose(item):
    j, i = item
    d, b, y = get(j, i)
    X, E = ref(j, i, b)
    Z = centerX(j, i)
    s = X @ X.T
    t = s[I, J]
    act = np.where((t < np.array(b)[:, 0] / 1e6 + 1e-5) | (t > np.array(b)[:, 1] / 1e6 - 1e-5))[0]
    p = st.ta.rec[j, i]["to_record"]
    labels = [tuple(sorted([p.index(a), p.index(b)])) for a, b in pairs]
    f = (2 - 2 * t) ** -1.5
    R = np.zeros((21, 21))
    R[I, J] = f
    R = R + R.T
    D = R @ X
    D -= X * np.sum(D * X, axis=1)[:, None]
    u, _, v = np.linalg.svd(X.T @ Z)
    A = X @ u @ v - Z
    d1 = np.linalg.norm(A)
    m = np.linalg.norm(D)

    def row(x):
        return list(map(lambda v: round(float(v), 5), x))

    print(
        j,
        i,
        round(E, 8),
        round(d1, 5),
        round(m, 5),
        row([min(s[p[a], p[k]] for a, k in st.ta.orbits[z]) for z in [7, 5, 8, 6]]),
        [(labels[t0], round(t[t0].item(), 5)) for t0 in act],
        [
            (labels[e], round(t[e].item() - t[o].item(), 5))
            for e, o in zip(d.edges, d.opp)
            if b[o][0] >= 440000
        ],
        flush=True,
    )


if __name__ == "__main__":
    with mp.get_context("fork").Pool(6) as team:
        team.map(diagnose, sorted(cases.live), chunksize=1)
