"""Generate conditional restrictions on edges and nonedges in the central cases."""

from events import *


def stage(j):
    d, b, y = base(j)
    T = template(j)
    entries = []
    path = here / "build" / f"central{j}"
    accepted = []

    def add(t, k, v, x, h, high, a):
        nonlocal b
        accepted.append([t, k, v, ["H" if high else "L", h, x.tolist()]])
        b = d.child(b, t, 1 - k, v, True)
        path.write_text(json.dumps(accepted))
        print(
            j,
            len(accepted),
            t,
            k,
            v,
            round(a / 2**52, 6),
            "forced",
            sum(l >= 440000 for l, _ in b),
            "possible",
            sum(r > 440000 for _, r in b),
            flush=True,
        )

    for line in (here / "events.log").read_text().splitlines():
        p, t, k, v, h0, h1, a = line.split()
        if int(p) != j:
            continue
        entries.append((-float(h1), int(t), int(k), int(v)))
    for _, t, k, v in sorted(entries):
        if not b[t][0] < v < b[t][1]:
            continue
        c = d.child(b, t, k, v)
        z = np.load(here / f"build/events{j}/{t}-{k}-{v}.npy")
        x = fit.vector(z)
        a = d.score(c, x, 97)
        if a > 0:
            add(t, k, v, x, 97, False, a)
    for cost, t, k, v in sorted(entries):
        if not b[t][0] < v < b[t][1]:
            continue
        c = d.child(b, t, k, v)
        z = np.load(here / f"build/events{j}/{t}-{k}-{v}.npy")
        z, s = fit.optimize(j, z, c, (0, 0, 1100, 1150, 480))
        if s[0] < -0.001:
            continue
        z, s = fit.optimize(j, z, c, (0, 0, 0, 1250, 950))
        x = fit.vector(z)
        a = d.score(c, x, 100, True)
        if a > 0:
            add(t, k, v, x, 100, True, a)
    for k in [1, 0]:
        for t in sorted(d.edges, key=lambda p: (-1 if k else 1) * T[p]):
            if t != d.orbits[t][0] or b[t][k] == 440000:
                continue
            v = 350000 if k else 775000
            if (k and T[t] < 0.55) or not b[t][0] < v < b[t][1]:
                continue
            c = d.child(b, t, k, v)
            if c is None:
                continue
            z, s = fit.optimize(j, y, c, (0, 790, 880, 230, 0))
            if s[0] < -0.006:
                continue
            z, s = fit.optimize(j, z, c, (0, 0, 1100, 1060, 380))
            if s[0] < -0.0004:
                continue
            x = fit.vector(z)
            hi = s[0] < 0.0038
            a = d.score(c, x, 115, hi)
            if a > 0:
                add(t, k, v, x, 115, hi, a)
    print(j, "done", len(accepted), flush=True)


if __name__ == "__main__":
    kernel.init()
    kernel.init_fine()
    fit.setup()
    with mp.get_context("fork").Pool(3) as team:
        team.map(stage, [3, 7, 8])
