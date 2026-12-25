from central import *
import tile
from itertools import combinations

tree = Path.cwd().parents[2]
E = json.loads((tree / "joint/events.json").read_text())
group = E["permutations"]
C = set(map(tuple, E["graph"]))
orbits = []
for e in pairs:
    O = sorted(set(move(e, p) for p in group))
    if e == O[0]:
        orbits.append(dict(entries=O, size=len(O), pair=e))
orbits.sort(key=lambda r: -(Z @ Z.T)[r["pair"]])


def buildx(name, D, L, price, fl):
    low = {}
    for pair in fl.split(",") if fl != "-" else []:
        k, v = map(int, pair.split(":"))
        for e in orbits[k]["entries"]:
            low[e] = Q(v, 1000)
    cf.centers = [Q(int(round(t * 1.0e10)), 10**10) for t in (Z @ Z.T)[I, J]]
    high = {}
    if os.getenv("RIMS"):
        for k, r in [(9, 741), (10, 730), (11, 728)]:
            for e in orbits[k]["entries"]:
                low[e] = Q(0)
                high[e] = Q(r, 1000)
    cfg = cf.config(
        name,
        [
            (max(Q(l, 10**6), low.get(e, -1)), min(Q(h, 10**6), high.get(e, 1)))
            for e, (l, h) in zip(pairs, E["envelope"])
        ],
        price,
        L,
        D,
    )
    cfg["box_products"] = True
    Path(name + ".json").write_text(json.dumps(cfg))
    compact_classes()
    _, m = make("case", D, cfg)
    f = Reduced(m, group)
    h = NT(f)
    print("Shapes", f.n, h.ng, len(f.b), len(f.local), flush=True)
    return cfg, m, f, h


def solve(args):
    name, D, L, price, fl = args
    start = time.monotonic()
    cfg, m, f, h = buildx(name, int(D), int(L), price, fl)
    best = -1e30
    for i in range(73):
        if Path(name + ".stop").exists():
            break
        try:
            h.iter()
        except (ValueError, np.linalg.LinAlgError) as e:
            print("stop", str(e))
            break
        pp, dd, gap, r1, r2 = h.cost()
        a = pp - cfg["reference"]
        b = dd - cfg["reference"]
        print(
            "%d %.2f pp %.12f dd %.12f gap %.3g %.3g %.3g"
            % (i + 1, time.monotonic() - start, a, b, gap, r1, r2),
            flush=True,
        )
        if r2 < 1e-4 and dd > best:
            best = dd
            np.save(name + ".npy", h.z)
            np.save(name + "x.npy", h.x)
        if (
            r2 < 1e-6
            and r1 < 1e-5
            and (pp - dd < 2e-8 or (a < -0.0002 and pp - dd < abs(a) * 0.0004))
        ):
            break
    print(name, "best", best, dict(h.tm), flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for i, r in enumerate(orbits):
            print(
                i,
                r["pair"],
                r["size"],
                round((Z @ Z.T)[r["pair"]], 6),
                E["envelope"][pairs.index(r["pair"])],
            )
    else:
        solve(sys.argv[1:])
