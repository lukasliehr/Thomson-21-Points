"""Estimate and test sides of one product cut before choosing a subdivision."""

from treefit import *


def event(arg):
    j, t, k, v = arg
    d, b, y = base(j)
    c = d.child(b, t, k, v)
    u, r = fit.optimize(j, y, c, (0, 690, 780, 360, 0))
    score = r[0]
    value = None
    if r[0] > -0.004:
        u, r = fit.optimize(j, u, c, (0, 0, 800, 860, 290))
        x = fit.vector(u)
        value = d.score(c, x, 97) / 2**52
    dest = here / "build" / ("events" + str(j))
    dest.mkdir(exist_ok=True)
    np.save(dest / f"{t}-{k}-{v}", u)
    print(j, t, k, v, round(score, 6), round(r[0], 6), value, flush=True)


def targets(j):
    d, b, y = base(j)
    T = template(j)
    for t in sorted(d.edges, key=lambda t: T[t], reverse=True):
        if t != d.orbits[t][0]:
            continue
        if b[t][0] < 440000 and T[t] > 0.54:
            yield j, t, 1, 440000
        q = d.opp[d.edges.index(t)]
        if b[q][1] > 440000 and T[t] > 0.54:
            yield j, q, 0, 440000


if __name__ == "__main__":
    kernel.init()
    fit.setup()
    jobs = sum([list(targets(j)) for j in (8, 7, 3)], [])
    with mp.get_context("fork").Pool(3) as team:
        team.map(event, jobs, chunksize=1)
