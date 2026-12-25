from base import *

sys.path.insert(0, str(home))
from strict import focus


def one(job):
    key, c = job
    j, i, k, h = key
    d = data[j][0]
    z = problem(j, i)[-1]
    dest = home / "build/gate" / (".".join(map(str, key)))
    y, a = fit.optimize(j, z, c, [0, 0, 320, 460, 100])
    u = fit.vector(y)
    w = d.score(c, u, 88) / (int(u[991]) * 2**28)
    if w > 0:
        dest.write_text(json.dumps(["L", 88, u.tolist()], separators=(",", ":")))
    elif a[0] > 0:
        v = pack(j, None, y)
        s = scalar.verify(d, c, v, 8, 7e-7)[0]
        if s > 0:
            dest.write_text(json.dumps(["Q", 8, 7e-7, v], separators=(",", ":")))
            w = s
    if w <= 0:
        np.save(str(dest) + ".npy", y)
    print(*key, round(float(a[0]), 6), round(float(w), 6), flush=True)


if __name__ == "__main__":
    balance.setup()
    (home / "build/gate").mkdir(exist_ok=True)
    jobs = list(focus.gated())
    jobs.sort(key=lambda x: st.ta.rec[x[0][:2]]["map_id"] not in [92, 145])
    print("jobs", len(jobs))
    with mp.get_context("fork").Pool(8) as team:
        team.map(one, jobs, chunksize=1)
