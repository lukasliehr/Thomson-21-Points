from floorfit import *

energy = json.load(open(tree / "continuum/energy.json"))


def openleaves():
    for k, items in base.items():
        j = int(k)
        for i, (S, t) in enumerate(items):
            if (here / f"build/tree{j}-{i}/closed").exists():
                continue
            if len(S) > 3:
                continue
            if sum(s not in data[j][0].edges for s in S) >= 2:
                continue
            lo = float(energy[k][i]) - 167.6416224
            if lo > -0.0116:
                continue
            d, b, _ = problem(j, i)

            def walk(box, v, path):
                if v[0] != "B":
                    yield j, i, path, lo, box, v
                else:
                    for m, c in enumerate(split(d, box, v[1], v[2])):
                        yield from walk(c, v[3 + m], path + str(m))

            yield from walk(b, t, "")


def qrow(arg):
    j, i, key, old, c, parent = arg
    d = data[j][0]
    f = dest / f"{j}.{i}" / ("p" + key)
    if f.exists():
        r = json.loads(f.read_text())
        if len(r) > 1:
            return r[1]
    if parent[0] == "E":
        return 1
    _, cap, v = parent
    return d.score(c, np.array(v, "i4"), cap, parent[0] == "H") / (v[991] * 2**28)


if __name__ == "__main__":
    kernel.init()
    kernel.init_fine()
    jobs = list(openleaves())
    with mp.get_context("fork").Pool(4) as team:
        rep = team.map(qrow, jobs, chunksize=1)
    g = [(*x[:3], s) for x, s in zip(jobs, rep)]
    print(Counter(int((s + 0.000001) * 1000) for *_, s in g))
    print(sorted(g, key=lambda p: p[-1])[:20])
    Path("openleaves.json").write_text(json.dumps(sorted(g, key=lambda p: p[-1])))
