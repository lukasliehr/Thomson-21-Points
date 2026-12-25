"""Pack only the positive proposed comparisons for simultaneous changes."""

from multiple import *
from conflicts import digest


def pack():
    obj = {}
    for j, (d, b, keys) in inputs().items():
        proofs = []
        for fn in sorted((out / str(j)).glob("*.json")):
            s = list(map(int, fn.stem.split("-")))
            node = json.loads(fn.read_text())
            if node:
                proofs.append([s, node])
        obj[j] = [d.row[:-1].decode(), digest(b), proofs]
        print(j, len(proofs), flush=True)
    (here / "incompatible.xz").write_bytes(
        lzma.compress(json.dumps(obj, separators=(",", ":")).encode(), preset=5)
    )


if __name__ == "__main__":
    pack()
