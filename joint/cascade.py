"""Continue only unexplored nodes. Work in a search scratch directory on Worldstream."""

from pathlib import Path
import sys

joint = Path(__file__).resolve().parent
sys.path.insert(0, str(joint.parent / "coupled/search"))
from positive import *
import heapq


def process(args):
    j, i, key = args
    job(args)
    out = here / "build" / f"tree{j}-{i}"

    def missing(p):
        f = out / ("r" + p)
        if not f.exists():
            yield p
            return
        if json.loads(f.read_text())[0] == "B":
            yield from missing(p + "0")
            yield from missing(p + "1")

    return [(j, i, p) for p in missing(key) if p != key]


if __name__ == "__main__":
    setup()
    workers = int(os.getenv("WORKERS", 10))
    ids = [tuple(map(int, x.split("."))) for x in sys.argv[1:]]
    if not ids:
        ids = json.loads((joint / "basis.json").read_text())["excluded"]
    q = []
    now = {}

    def offer(item):
        j, i, p = item
        if item in now:
            return
        heapq.heappush(q, (-len(p), j, i, p))

    for j, i in ids:
        out = here / "build" / f"tree{j}-{i}"
        out.mkdir(exist_ok=True)
        for key in holes(j, i):
            offer((j, i, key))
    with mp.get_context("fork").Pool(workers) as team:
        start = time.monotonic()
        run = int(os.getenv("SECONDS_BUDGET", 540))
        while now or q:
            for a, r in list(now.items()):
                if r.ready():
                    children = r.get()
                    del now[a]
                    for item in children:
                        offer(item)
            if time.monotonic() - start >= run:
                q = []
            while q and len(now) < workers:
                _, j, i, p = heapq.heappop(q)
                now[j, i, p] = team.apply_async(process, ((j, i, p),))
            if now:
                time.sleep(0.12)
    print("Remaining", [(j, i, len(holes(j, i))) for j, i in ids if holes(j, i)])
