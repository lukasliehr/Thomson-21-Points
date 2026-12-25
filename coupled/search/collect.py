"""Gather complete proposals. Call verify.py to prove the result."""

from trees import *


def read(j, i, path=""):
    p = here / f"build/tree{j}-{i}" / ("r" + path)
    if not p.exists():
        return None
    r = json.loads(p.read_bytes())
    if r[0] == "B":
        a = read(j, i, path + "0")
        b = read(j, i, path + "1")
        if a is None or b is None:
            return None
        r += [a, b]
    return r


def take(j, i):
    d, b, keys = data[j]
    n = read(j, i)
    return [j, i, patterns[str(j)]["changes"][i], d.row[:-1].decode(), digest(b), n] if n else None


if __name__ == "__main__":
    items = []
    for j, i in menu():
        if len(patterns[str(j)]["changes"][i]) not in set(map(int, sys.argv[2:])):
            continue
        row = take(j, i)
        if row:
            items.append(row)
    path = here / sys.argv[1]
    path.write_bytes(lzma.compress(json.dumps(items, separators=(",", ":")).encode(), preset=3))
    print(len(items), path.stat().st_size, flush=True)
