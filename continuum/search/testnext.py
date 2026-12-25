from testbranch import *


def next1(j):
    d, b, steps = existing(j)
    T = template(j)
    y, r = fit.optimize(j, np.load(here / f"build/seed{j}.npy"), b, (0, 1200, 900, 570, 150))
    print(j, len(steps), "root", round(r[0], 6), flush=True)
    np.save(here / f"build/baseline{j}", y)
    det = sorted(
        [t for t in range(210) if t == d.orbits[t][0] and t not in d.edges], key=lambda t: T[t]
    )
    for t in det[:4] + det[-4:]:
        med = int(round(T[t] * 100)) * 10000
        for k, v in [(0, med + 290000)] if T[t] < -0.6 else [(1, med - 260000)]:
            if not b[t][0] < v < b[t][1]:
                continue
            u, s = fit.optimize(j, y, d.child(b, t, k, v), (0, 600, 310, 0, 0))
            print(j, t, med, k, v, round(s[0], 5), flush=True)
    for t in d.edges:
        if t != d.orbits[t][0] or b[t][0] >= 440000 or T[t] > 0.61:
            continue
        for k, v in [(1, 350000), (1, 440000), (0, 490000), (0, 550000)]:
            if not b[t][0] < v < b[t][1]:
                continue
            u, s = fit.optimize(j, y, d.child(b, t, k, v), (0, 400, 310, 0, 0))
            print(j, t, int(T[t] * 1e6), k, v, round(s[0], 5), flush=True)
    for mode in range(5):
        c = [x.copy() for x in b]
        for t in d.edges:
            if mode == 0:
                c[t][0] = max(c[t][0], 440000)
            if mode == 1 and T[t] < 0.5:
                c[t] = [350000, 500000]
            if mode == 2 and T[t] < 0.6:
                c[t] = [
                    max(c[t][0], int(T[t] * 1e6) - 60000),
                    min(c[t][1], int(T[t] * 1e6) + 60000),
                ]
            if mode >= 3:
                rad = 95000 if mode == 3 else 60000
                c[t] = [max(c[t][0], int(T[t] * 1e6) - rad), min(c[t][1], int(T[t] * 1e6) + rad)]
        assert d.refine(c)
        u, s = fit.optimize(j, y, c, (0, 500, 700, 400, 0))
        print(j, "central", mode, round(s[0], 6), flush=True)


if __name__ == "__main__":
    fit.setup()
    with mp.get_context("fork").Pool(4) as team:
        team.map(next1, list(map(int, sys.argv[1:])), chunksize=1)
