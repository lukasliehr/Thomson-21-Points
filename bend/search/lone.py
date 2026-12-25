from speed import *
import speed, charge
from switches import graphs

keys = [k for k in sorted(cases.live) if len(graphs(st.ta.rec[k])[3]) == 2]


def choices(j, i):
    a = graphs(st.ta.rec[j, i])[3]
    assert len(a) == 2
    if (7, 16) in a:
        B, C, D, E = 7, 11, 10, 3
        F, G = 19, 20
    else:
        B, C, D, E = 20, 19, 8, 9
        F, G = 11, 7
    return [
        [(B, D, -1), (C, E, -1)],
        [(16, F, -1), (17, 6, -1)],
        [(16, 13, -1), (17, G, -1)],
        [(B, 16, 1), (C, 17, 1)],
        [(16, B, 1), (17, C, 1)],
        [(16, 17, 1), (17, 16, 1)],
    ]


def install(j, i):
    c = choices(j, i)
    charge.direction = lambda n: c[n]
    speed.NAMES = [
        (0, 1.7, 0.7),
        (1, 1.7, 0.7),
        (2, 1.2, 0.7),
        (3, 1, 1),
        (4, 1, 1),
        (5, 1.4, 0.85),
    ]


def names(j, i):
    return wd / "build/lone" / f"{j}.{i}"


def first(key):
    j, i = key
    d, b, y = get(j, i)
    t0 = time.process_time()
    z, a = fit.optimize(j, y, b, [0, 0, 410, 590, 140])
    s = scoreold(d, b, z)
    np.save(names(j, i), z)
    print(
        j,
        i,
        st.ta.rec[j, i]["map_id"],
        round(a[0], 6),
        round(s, 6),
        round(time.process_time() - t0, 2),
        flush=True,
    )


def scoreold(d, b, z):
    return float(scalar.verify(d, b, pack(d.j, None, z), 8, 7e-7)[0])


def higher(key):
    j, i = key
    d, b, _ = get(j, i)
    X, E = ref(j, i, b)
    tau = (X @ X.T)[I, J][d.edges]
    z = np.load(str(names(j, i)) + ".npy")
    y = seed(z, X, 0.075)
    t0 = time.process_time()
    y, v = cost(highfit.hsp, j, b, y, [0, 0, 0, 780, 490])
    y = np.r_[y, models.start(z)[1391:]]
    install(j, i)
    settings = setupcost(j, i, None, b, X, y, tau, True)
    y[dg : dg + 6] = [0.004, 0.003, 0.001, 0.0002, 0.0002, 0.0002]
    obs = []
    for st, n in [(2, 465), (3, 680), (4, 1490), (4, 1720)]:
        y, v, G = quick(j, b, y, st, n)
        obs.append(round(float(v), 6))
    v = float(law.score(d, b, cert(j, y, tau, settings)))
    print(
        j,
        i,
        st0(j, i),
        round(E, 6),
        round(v, 6),
        obs,
        round(time.process_time() - t0, 2),
        flush=True,
    )
    np.savez(str(names(j, i)) + ".npz", y=y, t=tau, G=G, X=X)


def st0(j, i):
    return st.ta.rec[j, i]["map_id"]


if __name__ == "__main__":
    (wd / "build/lone").mkdir(exist_ok=True)
    balance.setup()
    with mp.get_context("fork").Pool(8) as team:
        team.map(first, keys, chunksize=1)
    startlab()
    js = [k for k in keys if st0(*k) in [24, 55, 97, 146]]
    print("High", len(js))
    with mp.get_context("fork").Pool(9) as team:
        team.map(higher, js, chunksize=1)
