"""Replay all new exclusions and bound every remaining original representative."""

from pathlib import Path
import json, sys, time, os
from collections import Counter
import multiprocessing as mp

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from coupled import verify as proof
from coupled import palette, topology
from prune import verify as marked
from prune.profile_after import profile, check_union
from prune.rim import check
from lower import down
from contacts import digest


def report(src, live=None, detail=False):
    begin = time.monotonic()
    jobs = []
    paths = []
    records = {}

    def walk(d, b, node, j, i, key):
        if node[0] == "B":
            assert b is not None
            tag, t, v, l, h = node
            a, u = proof.branches.children(d, b, t, v)
            walk(d, a, l, j, i, key + "0")
            walk(d, u, h, j, i, key + "1")
        else:
            before = len(jobs)
            proof.descend(d, b, node, jobs)
            if len(jobs) > before:
                paths.append((j, i, key))

    for j, i, S, record, h, node in proof.load(src):
        d, s, b = proof.start(j, i)
        assert s == S and record.encode() + b"\n" == d.row
        assert h == digest(proof.data[j][1]) and (j, i) not in records
        pos = len(jobs)
        walk(d, b, node, j, i, "")
        assert len(jobs) > pos
        records[j, i] = (pos, len(jobs))
    if live is not None:
        assert set(records) == live
    print("Evaluating", len(jobs), "signed leaves on", len(records), "domains", flush=True)
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        rep = team.map(proof.one, jobs, chunksize=1)
    if detail:
        tbl = [(j, i, key, float(s)) for (j, i, key), (s, _, _) in zip(paths, rep, strict=True)]
        (here / "build" / (Path(src).stem + ".json")).write_text(
            json.dumps(sorted(tbl, key=lambda r: r[-1]))
        )
    summary = {}
    for j in [3, 7, 8]:
        rows = []
        for (c, i), (l, h) in sorted(records.items()):
            if c == j:
                s, k = min((rep[k][0], k) for k in range(l, h))
                assert paths[k][:2] == (j, i)
                rows.append((proof.U + s, i, paths[k][2], h - l))
        assert rows
        ell, i, key, n = min(rows)
        print(
            "Case",
            j,
            "representatives",
            len(rows),
            "leaves",
            sum(n for *_, n in rows),
            "strict lower",
            down(ell),
            "weakest index",
            i,
            "path",
            key or "-",
        )
        summary[str(j)] = [[i, down(e), key, n] for e, i, key, n in rows]
    print("PASS signed cover", len(jobs), sorted(Counter(k for _, _, k in rep).items()))
    print("PASS minimum strictly above", down(proof.U + min(s for s, _, _ in rep)))
    print(
        "CPU %.2f wall %.2f seconds" % (sum(t for _, t, _ in rep), time.monotonic() - begin),
        flush=True,
    )
    return summary


def save(name, obj):
    data = json.dumps(obj, separators=(",", ":")) + "\n"
    f = here / name
    if "--save" in sys.argv:
        f.write_text(data)
    else:
        assert f.read_text() == data, f


def main():
    proof.begin()
    if "--trial" in sys.argv:
        report(here / sys.argv[-1], detail=True)
        return
    ids = marked.verify()
    base = profile(ids)
    assert base == json.loads((tree / "prune/remaining.json").read_text())
    check()
    for path in ["w4.xz", "exact.xz", "last.xz", "extra.xz"]:
        a = proof.verify(here / path)
        assert not ids.intersection(a)
        ids.update(a)
    out = profile(ids)
    check_union(ids)
    assert max(w + m for w, m, r, g, n in out["counts"]) <= 3
    live = out["surviving_indices"]
    left = {(int(j), i) for j, items in live.items() for i in items}
    assert ids.isdisjoint(left) and len(ids) + len(left) == 390
    assert {(3, 0), (7, 0), (8, 0)} <= left
    print("PASS partition", len(ids), "excluded,", len(left), "live")
    save("live.json", out)
    chart = palette.analyze(live)
    chart["reconstruction"] = palette.reconstruct(chart)
    save("labels.json", chart)
    save("completions.json", topology.analyze(live))
    summary = report(here / "signed.xz", left)
    save("energy.json", summary)


if __name__ == "__main__":
    main()
