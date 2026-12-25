import highrun as h
import sys, os
from pathlib import Path

if __name__ == "__main__":
    h.setup()
    js = [(8, 70, x) for x in h.need(8, 70)] + [(3, 155, x) for x in h.need(3, 155)]
    base = h.home / "build/redo"
    base.mkdir(exist_ok=True)
    h.name = lambda j, i, key: base / f"live{j}.{i}.{key}"
    print("Paths", len(js), flush=True)
    with h.mp.get_context("fork").Pool(5) as team:
        rep = team.map(h.task, js, chunksize=1)
    print("Success", sum(rep), "of", len(js))
