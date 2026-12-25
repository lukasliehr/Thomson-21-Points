from anchor import *


def one(job):
    j, i = job
    d, b, old = problem(j, i)
    x, e = center(j, i, b)
    np.save(f"build/physical{j}.{i}", x)
    print(j, i, round(e, 8), int(np.sum(x < 0.55)), int(np.sum(x < 0.6)), flush=True)


jobs = [(j, i) for j, i in menu() if len(patterns[str(j)]["changes"][i]) <= 3 and holes(j, i)]
with mp.get_context("fork").Pool(3) as team:
    team.map(one, jobs, chunksize=1)
