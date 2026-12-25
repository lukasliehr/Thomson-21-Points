"""Recheck the retained subdomains and the two additional contact restrictions."""

from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import json
import lzma
import multiprocessing as mp
import os
import sys
import time

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
tree = here.parent
sys.path.insert(0, str(tree))
from core import states as st
from core.states import proof, ta
from coupled.topology import canonical
from contacts import digest
from kernel import slot
from switches import graphs
import branches

cases = {(3, 77), (8, 23)}
special = {(0, 2), (0, 15)}
floor = 501000
cap = 450000
big = 10**6


def status():
    live = json.loads((tree / "flux/live.json").read_text())["surviving_indices"]
    rows = {(int(j), i) for j, ids in live.items() for i in ids}
    assert len(rows) == 58
    assert {k for k in rows if len(graphs(ta.rec[k])[1]) == 59} == cases
    assert all(len(graphs(ta.rec[k])[1]) <= 59 for k in rows)
    t0, g, R, marks = graphs(ta.rec[3, 77])
    assert len(R) == 55 and special <= R
    assert R == set(map(tuple, ta.chart["edges"])) | {(0, 2)}
    assert len(g) == 59 and set(marks) == g - R
    for key in cases:
        t, g1, r1, m1 = graphs(ta.rec[key])
        assert (g1, r1, m1) == (g, R, marks)
        assert ta.rec[key]["map_id"] == 92
    # Assigning each marked quadrilateral one diagonal gives the hull candidates.
    types = {canonical(set(ta.data[j][0].edges)): j for j in [3, 8]}
    choices = ta.chart["choices"][1:]
    assert len(choices) == 2 and all(marks[tuple(a)] == tuple(b) for a, b in choices)
    out = {}
    for bits in product([0, 1], repeat=2):
        X = R | {tuple(z[b]) for z, b in zip(choices, bits, strict=True)}
        out["".join(map(str, bits))] = types[canonical({slot(*e) for e in X})]
    assert set(out.values()) == {3, 8}
    print("PASS 59-contact assignments", sorted(cases), "abstract hull choices", out, flush=True)
    return R


def visit(d, b, node, key, open_rows, checks):
    if node == ["O"]:
        assert b and key not in open_rows
        open_rows[key] = b
    elif node[0] == "B":
        _, t, v, left, right = node
        low, high = branches.children(d, b, t, v)
        visit(d, low, left, key + "0", open_rows, checks)
        visit(d, high, right, key + "1", open_rows, checks)
    else:
        proof.descend(d, b, node, checks)


def events(j, i, rows, R):
    d = ta.data[j][0]
    p = ta.rec[j, i]["to_record"]
    jobs = defaultdict(list)
    for e in sorted(R):
        t = slot(p[e[0]], p[e[1]])
        assert t in d.edges
        v = cap if e in special else floor
        for key, b in sorted(rows.items()):
            if b[t][0] >= v:
                continue
            c = [a.copy() for a in b]
            c[t][1] = min(v, c[t][1])
            if d.refine(c):
                jobs[t, v].append((key, c))
    return jobs


def clip(d, b, t, v):
    if v == floor:
        return b
    # At a genuine omission of this contact, frame/README.md supplies
    # these bounds for this specific T-edge, opposite pair, and sides.
    assert v == cap
    c = [a.copy() for a in b]
    e, q, sides = d.hinges[d.edges.index(t)]
    assert e == t and c[q][1] <= 440000
    c[q][0] = max(c[q][0], 426800)
    c[t][1] = min(c[t][1], 449800)
    for s in sides:
        c[s][0] = max(c[s][0], 523000)
    return c if all(lo < hi for lo, hi in c) and d.refine(c) else None


def verify_events(j, i, rows, R, entries, checks):
    d = ta.data[j][0]
    groups = events(j, i, rows, R)
    pending = dict(groups)
    n = len(checks)
    for t, v, mode, node in entries:
        assert type(t) == type(v) == int and mode in ["pooled", "each"]
        boxes = pending.pop((t, v))
        if mode == "pooled":
            c = ta.hull(d, boxes)
            assert c
            proof.descend(d, c, node, checks)
        else:
            for (key, b), (path, sub) in zip(boxes, node, strict=True):
                assert key == path
                proof.descend(d, clip(d, b, t, v), sub, checks)
    assert not pending
    print("Contact tests", j, i, "groups", len(entries), "instances",
          sum(len(r) for r in groups.values()), "checks", len(checks)-n, flush=True)


def publish(j, i, rows, R):
    d = ta.data[j][0]
    p = ta.rec[j, i]["to_record"]
    slots = [slot(p[x], p[y]) for x, y in ta.pairs]
    out = []
    for key, b in sorted(rows.items()):
        c = [a.copy() for a in b]
        for x, y in R - special:
            t = slot(p[x], p[y])
            c[t][0] = max(floor, c[t][0])
        if all(lo < hi for lo, hi in c) and d.refine(c):
            out.append([key, [c[t] for t in slots]])
    return out


def validate():
    t0 = time.monotonic()
    R = status()
    proof.begin()
    initial = st.original()
    checks, ids = [], []
    result = []
    seen = set()
    for j, i, record, h, top, tests in proof.load(here / "cover.xz"):
        assert type(j) == type(i) == int and (j, i) in cases - seen
        seen.add((j, i))
        d = ta.data[j][0]
        b = initial[j, i]
        assert d.row == record.encode() + b"\n" and digest(b) == h
        n = len(checks)
        rows = {}
        visit(d, b, top, "", rows, checks)
        assert rows
        print("Case", j, i, "positive terminals required", len(checks)-n,
              "retained subdomains", len(rows), flush=True)
        verify_events(j, i, rows, R, tests, checks)
        ids.extend([(j, i)]*(len(checks)-n))
        result.append([j, i, publish(j, i, rows, R)])
    assert seen == cases
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 6))) as team:
        report = team.map(proof.one, checks, chunksize=1)
    for k, (val, _, _) in enumerate(report):
        assert val > 0, (ids[k], k, val)
    for j, i, rows in result:
        vals = [v for tag, (v, _, _) in zip(ids, report, strict=True) if tag == (j, i)]
        print("PASS", j, i, len(vals), "strict comparisons, minimum excess in trillionths",
              min(vals)*10**12//1, "output subdomains", len(rows))
    print("PASS", len(report), "strict comparisons", sorted(Counter(p[-1] for p in report).items()))
    print("CPU %.2f wall %.2f seconds" % (sum(t for _, t, _ in report), time.monotonic()-t0))
    return result


if __name__ == "__main__":
    result = validate()
    path = here / "residual.json"
    text = json.dumps(result, separators=(",", ":")) + "\n"
    if "--save" in sys.argv:
        path.write_text(text)
    else:
        assert path.read_text() == text
