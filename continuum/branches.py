"""Replay a complete binary interval cover, allowing permutations at a split."""

from domain import *
import kernel, lzma, os, time, multiprocessing as mp


def open_boxes():
    return {int(j): b for j, b in json.loads((here / "open.json").read_text()).items()}


def children(d, b, t, v):
    # If *any* member of this orbit lies below v, its image gives the first child.
    # Otherwise EVERY member satisfies the simultaneous lower cut.
    assert type(t) == type(v) == int and 0 <= t < len(b) and b[t][0] < v < b[t][1]
    lower = d.child(b, t, 1, v)
    upper = [row.copy() for row in b]
    for g in d.perms:
        if all(b[i] == b[g[i]] for i in range(len(b))):
            upper[g[t]][0] = v
    assert upper[t][0] == v
    return lower, upper if d.refine(upper) else None


def descend(d, b, node, jobs):
    assert isinstance(node, list)
    if b is None:
        assert node == ["E"]
        return
    if node[0] == "B":
        tag, t, v, left, right = node
        l, r = children(d, b, t, v)
        descend(d, l, left, jobs)
        descend(d, r, right, jobs)
    else:
        tag, cap, vec = node
        assert tag in ("L", "H") and type(cap) == int and 0 <= cap <= 4000
        assert len(vec) == 1391 and all(type(x) == int and abs(x) <= 2**24 for x in vec)
        jobs.append((d.j, b, cap, np.array(vec, "<i4"), tag == "H"))


def charge(arg):
    j, b, cap, vec, high = arg
    t = time.process_time()
    z = domains[j].score(b, vec, cap, high)
    assert z > 0, (j, cap, z, high, b)
    return z, time.process_time() - t


def verify(src, ids, kind):
    global domains
    domains = {j: Domain(j) for j in ids}
    boxes = open_boxes()
    obj = json.loads(lzma.decompress(Path(src).read_bytes()))
    assert set(obj) == set(map(str, ids))
    total = 0
    elapsed = time.monotonic()
    with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 4))) as team:
        for j in ids:
            d = domains[j]
            jobs = []
            graph, digest, node = obj[str(j)]
            assert graph.encode() + b"\n" == rows[j]
            b = boxes[j]
            assert digest == hashlib.sha256(np.array(b, "<i4").tobytes()).hexdigest()
            if kind == "cover":
                descend(d, b, node, jobs)
                b = None
            else:
                assert kind == "cuts"
                # All events in a batch are proved on the same incoming box.
                # Only after the entire batch has been covered do we intersect
                # their complementary restrictions and all relabelled images.
                for batch in node:
                    updated = [q.copy() for q in b]
                    for t, k, v, subtree in batch:
                        assert type(t) == type(k) == type(v) == int
                        c = d.child(b, t, k, v)
                        descend(d, c, subtree, jobs)
                        for i in d.orbits[t]:
                            updated[i][1 - k] = (max if k else min)(updated[i][1 - k], v)
                    assert d.refine(updated)
                    b = updated
                assert b is not None
            checks = team.map(charge, sorted(jobs, key=lambda p: not p[-1]), chunksize=1)
            total += len(checks)
            print(
                "PASS case",
                j,
                "closed" if b is None else "open",
                "comparisons",
                len(jobs),
                "fine",
                sum(t[-1] for t in jobs),
                "min_numerator",
                min(z for z, s in checks),
                "cpu",
                round(sum(s for z, s in checks), 3),
                flush=True,
            )
            boxes[j] = b
    print("PASS", total, "comparisons, wall %.3f seconds" % (time.monotonic() - elapsed))
    return {j: boxes[j] for j in ids if boxes[j] is not None}


def main():
    kernel.init()
    kernel.init_fine()
    verify(here / "cover.xz", [2, 5], "cover")
    left = verify(here / "center.xz", [3, 7, 8], "cuts")
    from remaining import publish

    publish(left)


if __name__ == "__main__":
    main()
