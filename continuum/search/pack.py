"""Serialize proposals in the order replayed by branches.py."""

import sys
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
from branches import *


def read(j, path=""):
    p = here / "build" / f"side{j}-{path}"
    if p.exists():
        return json.loads(p.read_bytes())
    node = json.loads((here / "build" / f"tree{j}" / ("r" + path)).read_bytes())
    if node[0] == "B":
        node += [read(j, path + s) for s in ("0", "1")]
    return node


def events(j):
    init = json.loads((here / "build" / f"central{j}").read_bytes())
    batches = [[s] for s in init]
    for i in range(1, 5):
        b = [json.loads(f.read_bytes()) for f in sorted((here / "build").glob(f"wave{i}-{j}-*"))]
        if b:
            batches.append(b)
    return batches


def pack(jobs, dest, kind="cover"):
    result = {}
    boxes = open_boxes()
    for j in jobs:
        tree = read(j) if kind == "cover" else events(j)
        result[j] = [
            rows[j][:-1].decode(),
            hashlib.sha256(np.array(boxes[j], "<i4").tobytes()).hexdigest(),
            tree,
        ]
    dest = Path(dest)
    dest.write_bytes(lzma.compress(json.dumps(result, separators=(",", ":")).encode(), preset=5))
    print(dest, dest.stat().st_size)


if __name__ == "__main__":
    js = list(map(int, sys.argv[3:]))
    pack(js, sys.argv[1], sys.argv[2])
    kernel.init()
    kernel.init_fine()
    verify(sys.argv[1], js, sys.argv[2])
