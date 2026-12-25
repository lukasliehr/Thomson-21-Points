"""Verify a single plane subgraph on all surviving domains, independently of discovery."""

from pathlib import Path
import itertools, json, sys
from collections import Counter

home = Path(__file__).resolve().parent
tree = home.parent
sys.path.insert(0, str(tree))
from coupled.residual import (
    maps,
    data,
    rec,
    slot,
    pairs,
    selection,
    chart,
    star,
    C,
    active,
    root,
    label,
)
from coupled.skeleton import adjacency, connectivity, network
from prune.profile_after import graphs
from export import orient
from itertools import combinations


def placement(basis, k, live):
    plan = json.loads((home / basis).read_text())
    prop = {(j, i): P for j, i, P in plan["maps"]}
    assert len(prop) == len(plan["maps"]) and live == set(prop) <= set(selection)
    orig = rec["permutations"]["8"]
    T = {e for e in pairs if slot(*(orig[h] for h in e)) in data[8][0].edges}
    deleted = list(map(tuple, plan["deleted"]))
    H = T - set(deleted)
    assert len(deleted) == 57 - k and len(H) == k
    assert deleted == [(1, 5), (7, 16), (16, 20)]
    assert H == C | {(6, 7), (6, 20)}
    connectivity(H)
    f = [t for t in combinations(range(21), 3) if set(combinations(t, 2)) <= H]
    o = orient(T, f[0])
    assert len(f) == 38 - 2 * len(deleted)
    a = adjacency(T)
    choices = []
    for e in deleted:
        x, y = e
        u, v = sorted(a[x] & a[y])
        assert all((min(i, j), max(i, j)) in H for i in e for j in (u, v))
        choices.append([e, (u, v)])
    assert len(set(itertools.chain(*choices))) == 2 * len(deleted)
    dynamic = set()
    rows = []
    code = Counter()
    rset = set()
    gset = set()
    for j, i in sorted(live):
        P = prop[j, i]
        assert all(type(u) == int for u in P) and sorted(P) == list(range(21))
        d, b, _ = data[j]
        S = tuple(active[str(j)]["changes"][i])
        R, G, (weak, marks, _, _) = graphs(d, S)
        slots = [slot(P[x], P[y]) for x, y in pairs]

        def transform(edges):
            return {e for e, s in zip(pairs, slots, strict=True) if s in edges}

        A, B, D = map(transform, [R, G, set(d.edges)])
        assert H <= A <= B and A <= D
        assert B - H <= set(itertools.chain(*choices))
        rset.add(tuple(sorted(A)))
        gset.add(tuple(sorted(B)))
        assert all(sum(e in D for e in q) == 1 for q in choices)
        word = "".join("0" if q[0] in D else "1" for q in choices)
        assert D == H | {q[int(t)] for q, t in zip(choices, word, strict=True)}
        sig = "".join(str(int(x in B)) + str(int(y in B)) for x, y in choices)
        states = [sig[u : u + 2] for u in range(0, 6, 2)]
        assert states[0] != "11"
        assert states.count("00") == weak and states.count("11") == marks
        for t, q in zip(word, choices, strict=True):
            sides_in_G = [e for e in q if e in B]
            if len(sides_in_G) == 1:
                assert q[int(t)] in A and q[int(t)] in B
            else:
                assert not set(q) & A
        test = orient(D, f[0])
        assert all(test[t] == o[t] for t in f)
        code[word] += 1
        dynamic.update(B - H)
        sel = selection[j, i]
        g = next(
            g
            for g in d.perms
            if tuple(sorted(g[s] for s in S)) == sel and all(b[t] == b[g[t]] for t in range(210))
        )
        a0 = rec["permutations"][str(j)]
        slots0 = {slot(a0[x], a0[y]): t for t, (x, y) in enumerate(pairs)}
        box = root(j, i)["intervals"]
        translated = [box[slots0[g[t]]] for t in slots]
        assert all(
            (l >= 440000 if e in B else h <= 440000)
            for e, (l, h) in zip(pairs, translated, strict=True)
        )
        rows.append(
            dict(
                case=j,
                index=i,
                map_id=label[j, i],
                to_record=P,
                word=word,
                contacts=sig,
                intervals=translated,
            )
        )
    assert tuple(sorted(H)) in gset
    assert len(dynamic) == 6 and len(rset) == 17 and len(gset) == 33
    # Test all abstract subdivisions, including selections never needed by this chart.
    from coupled.topology import canonical

    types = {canonical(set(d.edges)): j for j, (d, b, keys) in data.items()}
    assert set(types.values()) == {3, 7, 8}
    complete = {}
    for bits in itertools.product("01", repeat=3):
        diag = {q[int(z)] for q, z in zip(choices, bits, strict=True)}
        complete["".join(bits)] = types[canonical({slot(*e) for e in H | diag})]
    assert all(complete[r["word"]] == r["case"] for r in rows)
    print("All abstract choices", sorted(complete.items()))
    print(
        "PASS common graph",
        len(H),
        "uncrossed contacts, 4-connected,",
        len(f),
        "triangles,",
        len(choices),
        "quadrilaterals",
    )
    print("Exchange edges in common", len(H & C), "spokes in common", len(H & star))
    print(
        "In this order, plane lists",
        len(rset),
        "contact lists",
        len(gset),
        "variable pairs",
        sorted(dynamic),
    )
    print("Triangulation words", sorted(code.items()))
    chart = network(H, f, o)
    return dict(
        edges=sorted(H),
        extra=sorted(dynamic),
        faces=[o[t] for t in f],
        choices=choices,
        reconstruction=chart,
        domains=rows,
    )


def entry(table):
    from fractions import Fraction
    from stability.verify import codec, check16, level, floors, Z, A

    for name in ["floors", "uniform"]:
        ct = codec.unpack(tree / "stability" / (name + ".xz"))
        raw = {
            e: tuple(check16.as_fraction(ct.pair[e][key]) for key in ("lo", "hi")) for e in pairs
        }
        covered = empty = 0
        bad = set()
        for row in table["domains"]:
            ok = True
            impossible = False
            for e, (l, h) in zip(pairs, row["intervals"], strict=True):
                a, b = raw[e]
                low = Fraction(l, 10**6)
                high = Fraction(h, 10**6)
                if e in star:
                    if name == "uniform":
                        impossible |= bool(
                            A(h) / 10**6 < Z[e] - A(".020") or A(l) / 10**6 > Z[e] + A(".020")
                        )
                        continue
                    low = max(low, Fraction(floors[level(e)], 1000))
                    impossible |= low >= high
                ok &= a <= low and high <= b
            if not (impossible or ok):
                bad.add(row["word"])
                continue
            if impossible:
                empty += 1
            else:
                covered += 1
        print(name, "direct inclusions", covered, "vacuous", empty, "other words", sorted(bad))
        assert not bad


if __name__ == "__main__":
    live = json.loads((home / "live.json").read_text())["surviving_indices"]
    table = placement("basis.json", 54, {(int(j), i) for j, ids in live.items() for i in ids})
    entry(table)
