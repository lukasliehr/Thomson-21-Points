from pathlib import Path
from itertools import accumulate
from fractions import Fraction as Q

here = Path(__file__).resolve().parent
tree = here.parent
ranks = [12, 10, 9, 9, 7, 6, 5, 4, 3, 2, 1]
offsets = list(accumulate([0] + ranks))
extra = 21 * (sum(ranks) - 25)


def graph(s):
    assert s.count("K=6;") == 1 and s.count("0,9,12,16,19,21,25") == 1
    return s.replace("K=6;", "K=11;").replace("0,9,12,16,19,21,25", ",".join(map(str, offsets)))


def generate():
    # Coefficients of P_k'' by the exact three-term recurrence for P_k.
    from math import comb

    out = []
    prev = [Q(1)]
    cur = [Q(0), Q(1)]
    for k in range(1, len(ranks)):
        high = [Q(0)] + [(2 * k + 1) * v / (k + 1) for v in cur]
        for j, u in enumerate(prev):
            high[j] -= k * u / (k + 1)
        prev, cur = cur, high
        if k + 1 <= 6:
            continue
        terms = [i * (i - 1) * cur[i] for i in range(2, len(cur))]
        assert all(
            abs(q) < 2**49 and q.denominator & (q.denominator - 1) == 0 and Q(float(q)) == q
            for q in terms
        )
        assert sum(terms) == 3 * comb(k + 3, 4)
        s = "D(0)"
        for q in terms[::-2]:
            s = "(D(" + str(float(q)) + ")+u*" + s + ")"
        out.append("        v+=c[%d]*%s%s;" % (k + 1, s, "*t" if (k + 1) % 2 else ""))
    return "\n".join(out)


def build():
    dest = here / "build"
    dest.mkdir(exist_ok=True)
    (dest / "graph.hpp").write_text(graph((tree / "push/tail/graph.hpp").read_text()))
    src = (tree / "coupled/adapt.cpp").read_text()
    assert src.count("1391") == 4
    src = src.replace(
        "NV == 1220 && K == 6 && WT + 4 == 991",
        f"NV == {1220 + extra} && K == 11 && WT + 4 == {991 + extra}",
    ).replace("1391", str(1391 + extra))
    n = src.index("        if (curved) {", src.index("D deriv2("))
    src = src[:n] + generate() + "\n" + src[n:]
    (dest / "strict.cpp").write_text(src)


if __name__ == "__main__":
    build()
