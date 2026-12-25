"""Generate positive or negative integer lower estimates on every unresolved domain."""

from contactfit import *
from treefit import split
from fractions import Fraction

outdir = here / "build" / "enclosure"


def startpoints():
    items = json.loads((here / "open_patterns.json").read_text())
    return [
        (int(j), i, tuple(S)) for j, item in items.items() for i, S in enumerate(item["changes"])
    ]


def initial(job):
    j, i, S = job
    d, b, kk = data[j]
    c = exact(d, b, S)
    y = np.load(folder / str(j) / ("c" + "-".join(map(str, S)) + ".npy"))
    out = outdir / f"{j}.{i}"

    def test(y, h=75, fine=False):
        x = fit.vector(y)
        r = d.score(c, x, h, fine) / (2**28 * int(x[991]))
        return r, ["H" if fine else "L", h, x.tolist()], y

    z = test(y)
    if z[0] < -0.0165:
        u, r = fit.optimize(j, y, c, (0, 0, 830, 660, 240))
        z = max(z, test(u), key=lambda p: p[0])
    out.write_text(json.dumps(z[1], separators=(",", ":")))
    np.save(str(out) + ".npy", z[2])
    print(j, i, z[0], flush=True)


def pack():
    obj = {j: [] for j in data}
    for j, i, S in startpoints():
        obj[j].append([list(S), json.loads((outdir / f"{j}.{i}").read_text())])
    (here / "lower.xz").write_bytes(
        lzma.compress(json.dumps(obj, separators=(",", ":")).encode(), preset=3)
    )


if __name__ == "__main__":
    data = inputs()
    outdir.mkdir(exist_ok=True)
    if "--pack" in sys.argv:
        pack()
        raise SystemExit
    fit.setup()
    kernel.init()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 8))) as team:
        team.map(initial, startpoints(), chunksize=1)
    pack()
