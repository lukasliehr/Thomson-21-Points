"""Further refine the uniform estimate, working first on the weakest signed leaves."""

from balance import *
from assemble import items


def todo():
    energy = json.load(open(tree / "continuum/energy.json"))
    precalc = {(j, i, k): v for j, i, k, v in json.load(open(here / "openleaves.json"))}
    for j, i, *rest in items(here / os.getenv("INPUT", "preview.xz")):
        if (here / f"build/tree{j}-{i}/closed").exists():
            continue

        def scan(k, t):
            if t[0] == "B":
                for r in range(2):
                    yield from scan(k + str(r), t[3 + r])
                return
            if t[0] == "E":
                return
            best = precalc.get((j, i, k), float(energy[str(j)][i]) - 167.6416224)
            for name in ["floors", "progress", "balance", "more", "finish"]:
                f = here / "build" / name / f"{j}.{i}" / ("p" + k)
                if f.exists():
                    best = max(best, json.loads(f.read_text())[1])
            if best < target:
                yield j, i, k, best

        yield from scan("", base[str(j)][i][1])


if __name__ == "__main__":
    setup()
    jobs = sorted(todo(), key=lambda x: x[3])
    print(len(jobs), "jobs", flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(solve, jobs, chunksize=1)
