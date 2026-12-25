from improve import *
import improve as imp

root = home / "build/improve"


def values():
    a = {(j, i, k): v for j, i, k, v in json.loads((home / "build/values.json").read_text())}
    for path in [root, home / "build/later", home / "build/last"]:
        for f in path.glob("*.json"):
            j, i, k = f.stem.split(".")
            t = (int(j), int(i), k)
            v, _ = json.loads(f.read_text())
            a[t] = max(a[t], v)
    return a


if __name__ == "__main__":
    scores = values()
    q = imp.load()
    js = [z for z in q if scores[z[:3]] < goal and (root / f"{z[0]}.{z[1]}.{z[2]}.json").exists()]
    print("Selected", len(js), flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        team.map(imp.improve, js, chunksize=1)
