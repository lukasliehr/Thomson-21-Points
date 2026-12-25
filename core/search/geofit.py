from cover import *
from core import diagonals as dx


def solve(item):
    j, t, k, qs, pref = item
    fold = f"{pref}-{k}"
    os.environ["DIR"] = fold
    path = core / "build" / fold
    path.mkdir(exist_ok=True, parents=True)
    b = ta.hull(data[j][0], qs)
    if b is None:
        print("empty", j, t, k, flush=True)
    execute((j, t, qs))


if __name__ == "__main__":
    nu = int(sys.argv[1])
    tasks = dx.moves(dx.limited(dx.read()), nu)
    jobs = [(j, t, k, qs, f"geo{nu}") for (j, t, k), qs in tasks.items()]
    balance.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(solve, jobs, chunksize=1)
