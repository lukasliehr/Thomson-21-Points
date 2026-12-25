from upgrade import *
from models import config, start, warm, template
from anchor import center
import functools, hashlib


@functools.lru_cache(None)
def nominal(j):
    return template(j)[proof.data[j][0].edges]


def improve(job):
    j, i, key, c, t, r = job
    dst = place / f"{j}.{i}.{key}.json"
    if dst.exists():
        return
    old = scores[j, i, key]
    if old >= goal:
        return
    d = proof.data[j][0]
    b = tighten(d, c, r)
    if not b:
        return
    x = np.array(t[-1][:1391]) / 2**34 if t[0] == "Q" else restore(t[-1])
    t0 = time.process_time()
    z = nominal(j)
    if os.getenv("PHYSICAL"):
        z = center(j, i, b)[0]
    config(j, z, [16, 9, 3, 7], True)
    y = start(x)
    best = old
    node = None
    for it in [(0, 0, 410, 460, 180), (0, 0, 0, 650, 590)]:
        y, a = warm(j, y, b, it)
        v = pack(j, z, y)
        s = scalar.verify(d, b, v, 7, 1.0e-6)[0]
        if s > best:
            best = s
            node = ["Q", 7, 1.0e-6, v]
        if best > goal or os.getenv("SHORT"):
            break
    dst.write_text(json.dumps([best, node], separators=(",", ":")))
    print(
        j,
        i,
        key or "-",
        round(old, 7),
        round(best, 7),
        round(time.process_time() - t0, 3),
        flush=True,
    )


if __name__ == "__main__":
    proof.begin()
    place.mkdir(exist_ok=True, parents=True)
    scores = {(j, i, k): v for j, i, k, v in json.loads((here / "build/values.json").read_text())}
    for path in (here / "build/gain").glob("*.json"):
        a, b, key = path.stem.split(".")
        scores[int(a), int(b), key] = json.loads(path.read_text())[0]
    jobs = sorted([job for job in leaves() if scores[job[:3]] < goal], key=lambda j: scores[j[:3]])
    print("jobs", len(jobs), flush=True)
    models.init()
    scalar.init()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 10))) as team:
        team.map(improve, jobs[: int(os.getenv("COUNT", 24))], chunksize=1)
