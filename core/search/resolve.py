from cover import *


def attempt(arg):
    j, t, p, q, qs = arg
    root = core / "build" / f"finish{p}{q}"
    root.mkdir(exist_ok=True)
    os.environ["DIR"] = root.name
    execute((j, t, qs))


if __name__ == "__main__":
    jobs = []
    for j, t, p, lst in [
        (3, 97, 1, [495000, 501000, 505000]),
        (8, 45, 0, [525000, 537000]),
        (8, 62, 0, [516000]),
        (8, 45, 1, [455000]),
        (8, 62, 1, [450000]),
    ]:
        for q in lst:
            jobs.append((j, t, p, q, ta.targets([q] * 5, p)[j, t]))
    balance.setup()
    with mp.get_context("fork").Pool(7) as pool:
        pool.map(attempt, jobs, chunksize=1)
