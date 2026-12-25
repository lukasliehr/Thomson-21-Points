"""Pack complete successful search trees. Every leaf requires independent replay."""

from pathlib import Path
import json, lzma, sys

home = Path(__file__).resolve().parent
sys.path.insert(0, str(home.parent / "coupled/search"))
from collect import take
from reach import holes


def save(stage):
    ids = [tuple(q) for q in json.loads((home / "basis.json").read_text())["excluded"]]
    used = set()
    for f in sorted(home.glob("batch*.xz")):
        used.update((j, i) for j, i, *_ in json.loads(lzma.decompress(f.read_bytes())))
    path = home / ("batch" + stage + ".xz")
    assert not path.exists()
    jobs = []
    for j, i in ids:
        if (j, i) in used or holes(j, i):
            continue
        row = take(j, i)
        assert row
        jobs.append(row)
    if not jobs:
        return
    print("Packing", [(j, i) for j, i, *_ in jobs], flush=True)
    data = lzma.compress(json.dumps(jobs, separators=(",", ":")).encode(), preset=2)
    temp = path.with_suffix(".tmp")
    temp.write_bytes(data)
    temp.replace(path)
    print(path, len(data), flush=True)


if __name__ == "__main__":
    save(sys.argv[1])
