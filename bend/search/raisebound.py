from pathlib import Path
import sys

wd = Path(__file__).resolve().parents[1]
repo = wd.parent
sys.path.insert(0, str(repo))
sys.path.insert(1, str(repo / "strict/search"))
from base import *
from strict.search import improve as imp
from bend import lower as lo


def setup():
    imp.goal = float(os.getenv("GOAL", "-.008999"))
    imp.stage = wd / "build" / os.getenv("SET", "raise")
    imp.stage.mkdir(exist_ok=True)
    lo.old.init()
    balance.setup()


def scores():
    vals = {
        (j, i, k): max(v, z)
        for j, i, k, t, v, z in json.loads((wd / "build/values.json").read_text())
    }
    for path in [wd / "build" / n for n in ["raise", "extra", "last", "again"]]:
        for f in path.glob("*.json"):
            j, i, k = f.stem.split(".")
            t = (int(j), int(i), k)
            v, _ = json.loads(f.read_text())
            vals[t] = max(vals[t], v)
    return vals


if __name__ == "__main__":
    setup()
    vals = imp.prior = scores()
    work = [r for r in lo.incoming() if vals[r[:3]] < imp.goal and not imp.idof(*r[:3]).exists()]
    work.sort(key=lambda t: vals[t[:3]])
    print("jobs", len(work), flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 14))) as team:
        team.map(imp.improve, work[: int(os.getenv("COUNT", 5000))], chunksize=1)
