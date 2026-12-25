from multiple import *
from contacts import patterns, exact, digest

folder = here / "build" / "completeG"


def work(item):
    j, S = item
    d, b, keys = data[j]
    fn = folder / str(j) / ("c" + "-".join(map(str, S)) + ".json")
    if fn.exists():
        return True
    c = exact(d, b, S)
    if c is None:
        fn.write_text('["E"]')
        return True
    y = seeds[j]
    for num, it in enumerate([(0, 630, 550, 220, 0), (0, 0, 800, 860, 420), (0, 0, 0, 1180, 890)]):
        y, r = fit.optimize(j, y, c, it)
        if r[0] < -0.002:
            break
        if r[0] < 0.0001:
            continue
        x = fit.vector(y)
        cap = 95 if r[0] < 0.007 else 0
        score = d.score(c, x, cap)
        high = False
        if score <= 0 and score > -0.002 * 2**52 and num:
            score = d.score(c, x, cap, True)
            high = True
        if score > 0:
            fn.write_text(json.dumps(["H" if high else "L", cap, x.tolist()]))
            print("PASS", j, S, score / 2**52, flush=True)
            return True
    print("open", j, S, r[0], flush=True)
    np.save(fn.with_suffix(".npy"), y)
    return False


def pack():
    witnesses = {}
    for j, (d, b, keys) in data.items():
        vec = []
        for fn in sorted((folder / str(j)).glob("c*.json")):
            S = [int(i) for i in fn.stem[1:].split("-") if i]
            vec.append([S, json.loads(fn.read_text())])
        witnesses[j] = [d.row[:-1].decode(), digest(b), vec]
    (here / "contacts.xz").write_bytes(
        lzma.compress(json.dumps(witnesses, separators=(",", ":")).encode(), preset=5)
    )


if __name__ == "__main__":
    data = inputs()
    sets = patterns()
    if "--pack" in sys.argv:
        pack()
        raise SystemExit
    seeds = {}
    fit.setup()
    kernel.init()
    kernel.init_fine()
    jobs = []
    for j, (d, b, keys) in data.items():
        (folder / str(j)).mkdir(exist_ok=True, parents=True)
        y = np.load(here / f"build/top{j}.npy")
        seeds[j] = fit.optimize(j, y, b, (0, 1200, 1200, 600, 0))[0]
        rep = sorted({min(images(d, b, S)) for S in sets[j]})
        print(j, len(sets[j]), "patterns", len(rep), "representatives", flush=True)
        jobs.extend((j, r) for r in rep)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 10))) as team:
        report = team.map(work, jobs, chunksize=1)
    print(len(jobs), "compared", sum(report), "closed", flush=True)
    pack()
