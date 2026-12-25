"""Assemble signed coverage proposals. Only the replay determines the bound."""

from pathlib import Path
import lzma, json, sys

here = Path(__file__).resolve().parents[1]
tree = here.parent
sys.path.insert(0, str(tree / "continuum"))
from contacts import inputs, digest


def items(path):
    return json.loads(lzma.decompress(path.read_bytes()))


def sources(staging=False):
    for name in ["w4.xz", "exact.xz", "last.xz", "extra.xz"]:
        if (here / name).exists():
            for j, i, *_ in items(here / name):
                yield j, i
    if not staging:
        for j, i, *_ in items(tree / "prune/excluded.xz"):
            yield j, i
    else:
        for f in (tree / "prune/first").glob("*.json"):
            j, i = map(int, f.stem.split("."))
            S = active[str(j)]["changes"][i]
            if j == 3 and i in (17, 212, 213) or set(S) - set(data[j][0].edges):
                yield j, i


def patch(j, i, t, k=""):
    if t[0] == "B":
        return t[:3] + [patch(j, i, t[3 + m], k + str(m)) for m in range(2)]
    best = -1.0e6
    leaf = t
    for name in ["floors", "progress", "balance", "more", "finish"]:
        f = here / "build" / name / f"{j}.{i}" / ("p" + k)
        if f.exists():
            u = json.loads(f.read_text())
            if u[0] == "replace" and u[1] > best:
                leaf = u[2]
                best = u[1]
    return leaf


def tagged(staging=False):
    excluded = set(sources(staging))
    for j in [3, 7, 8]:
        d, b, _ = data[j]
        for i, (S, t) in enumerate(raw[str(j)]):
            if (j, i) in excluded:
                continue
            yield [j, i, S, d.row[:-1].decode(), digest(b), patch(j, i, t)]


def save(src, entries):
    blob = json.dumps(entries, separators=(",", ":")).encode()
    src.write_bytes(lzma.compress(blob, preset=3))
    print(src, len(entries), src.stat().st_size)


if __name__ == "__main__":
    data = inputs()
    raw = items(tree / "continuum/lower.xz")
    active = json.loads((tree / "continuum/open_patterns.json").read_text())
    staging = "stage" in sys.argv
    entries = list(tagged(staging))
    save(here / ("preview.xz" if staging else "signed.xz"), entries)
    if staging:
        sys.path.insert(0, str(tree))
        from prune.profile_after import profile

        seen = set(sources(True))
        result = profile(seen)
        print(result)
        signed = json.loads((tree / "continuum/energy.json").read_text())
        extra = []
        for j, i, S, _, _, _ in entries:
            if float(signed[str(j)][i]) > 167.6253:
                continue

            def scan(k, t):
                if t[0] == "B":
                    for r in range(2):
                        scan(k + str(r), t[3 + r])
                    return
                if t[0] == "E":
                    return
                best = -10
                for name in ["floors", "progress", "balance", "more", "finish"]:
                    f = here / "build" / name / f"{j}.{i}" / ("p" + k)
                    if f.exists():
                        best = max(best, json.loads(f.read_text())[1])
                if best < -0.01650:
                    extra.append((round(best, 8), j, i, k))

            scan("", raw[str(j)][i][1])
        print(len(extra), sorted(extra)[:40])
