from stars import *

if __name__ == "__main__":
    js = []
    for i in [71, 72]:
        k, b = roots(8, i, 14)
        print(i, len(k), flush=True)
        (home / f"build/{i}.deep").write_text(json.dumps(k))
        for t, c in shapes(8, i, b, 501000):
            if (home / "build/shape" / f"8.{i}.{t}.C.501000").exists():
                continue
            for g in k:
                d, x, y = get(8, i, g)
                if x[t][0] < 501000:
                    js.append((8, i, t, g, 501000, d.child(x, t, 1, 501000)))
    balance.setup()
    print("jobs", len(js))
    with mp.get_context("fork").Pool(5) as team:
        team.map(trial, js, chunksize=1)
