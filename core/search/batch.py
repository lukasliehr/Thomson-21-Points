from cover import *
import group


def solve(item):
    j, t, sg, qs, base = item
    fold = base + str(sg)
    os.environ["DIR"] = fold
    path = core / "build" / fold
    path.mkdir(exist_ok=True, parents=True)
    b = ta.hull(data[j][0], qs)
    if b is None:
        print("empty", j, t, sg, flush=True)
    else:
        print("begin", j, t, sg, b[t], len(qs), flush=True)
    execute((j, t, qs))


def launch(caps, prefix, allp=False):
    a = group.read()
    tasks = group.sets(a, caps, allp)
    jobs = [(j, t, sg, qs, prefix) for (j, t, sg), qs in tasks.items()]
    balance.setup()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
        team.map(solve, jobs, chunksize=1)


if __name__ == "__main__":
    launch(json.loads(sys.argv[2]), sys.argv[1])
