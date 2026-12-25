from lab import *
import law


def calc(item):
    j, i, path = item
    p = wd / "build" / os.getenv("NAME", "charge") / f"{j}.{i}.{path}"
    if not p.exists():
        return
    d, b, _ = get(j, i, path)
    n = json.loads(p.read_text())
    v = law.score(d, b, n)
    print(j, i, path, round(float(v), 9), flush=True)


if __name__ == "__main__":
    law.init()
    jobs = [(8, i, k) for i in [71, 72] for k in need(8, i)]
    with mp.get_context("fork").Pool(8) as team:
        team.map(calc, jobs, chunksize=1)
