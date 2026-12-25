"""Exact test of the base polynomial of a ball: inequality (8) of ../PROOF.md on an explicit list of boxes, in integer arithmetic.

    python3 -B base_boxes.py centre=W1             check tball/base_W1.xz         (centre=T for the second stationary point; about one to three minutes)
    python3 -B base_boxes.py centre=W1 write       make the file

annulus_T.py and annulus_B.py test this polynomial in double precision with a rounding allowance.  Here only the coefficients come from ball arithmetic.
In the variable s = y/R they are rounded to integers C_k in units of 2^-80; the sum of all differences, at most ERR, bounds the change on |s_i| <= 1.
The cube |s_i| <= 1 is divided by a tree, written in depth-first order: 8 = divided into its eight halves, o = outside |s| <= 1,
p = polynomial positive, a..z = every configuration with soft coordinate in this box lies in the certified ball number a, b, ... of the list KNOWN of the ball program.
A box has centre u/2^j and half-width 1/2^j with integers u.  With s = (u + tau)/2^j the polynomial times 2^(80+32j) has integer coefficients N_b in tau, and
N_0 - sum_{b != 0} |N_b| > ERR 2^(80+32j) proves that it is positive on the box."""
import json, lzma, sys, time
from math import comb
from pathlib import Path
here = Path(__file__).resolve().parent
arg = dict(a.split("=") for a in sys.argv[1:] if "=" in a); name = arg["centre"]; write = "write" in sys.argv[1:]
assert set(arg) == {"centre"} and set(sys.argv[1:]) <= {"write", "centre=" + name}
RADIUS = {"T": ".235", "W1": ".225", "W2": ".215", "V1": ".19", "V2": ".212", "V3": ".225", "V4": ".22", "V5": ".22", "V6": ".225"}
# the part of the ball program that defines the polynomial (basis, comparison, certified balls near the centre)
prog = here / ("annulus_T.py" if name == "T" else "annulus_B.py"); src = prog.read_text(); cutat = src.index("shift_test()\ncenter_test()"); assert src.count("shift_test()\ncenter_test()") == 1
sys.argv = [str(prog), "R=" + RADIUS[name]] + ([] if name == "T" else ["centre=" + name]); t0 = time.monotonic()
exec(compile(src[:cutat], str(prog), "exec"))
from flint import fmpz_mat, fmpz
DEG, BITS = 32, 80


def base_polynomial():
    """coefficients of P_0 - |G|^2/(4 alpha) in ball arithmetic, exactly as in center_test of the two programs"""
    if name == "T":
        Gl = G; Jc = {k: v[0, 0] for k, v in Ed.items()}; Jc[0, 0, 0] = Jc.get((0, 0, 0), A(0)) + base_energy - A("1e-11")
    else:
        Gl = dict(G); zero = (0, 0, 0); lin = T(Z) * g0; Gl[zero] = Gl[zero] + lin if zero in Gl else lin; Jc = {k: v[0, 0] for k, v in Ed.items()}
        for k, v in pp.items():
            Jc[k] = Jc.get(k, A(0)) + (T(g0) * v)[0, 0]
        Jc[0, 0, 0] = Jc.get((0, 0, 0), A(0)) + base_energy
    Gm = asmat(Gl); GG = (T(Gm) * Gm).tolist()
    for i, x in enumerate(Gl):
        for j, y in enumerate(Gl):
            k = plus(x, y); Jc[k] = Jc.get(k, A(0)) - GG[i][j] / (4 * alpha)
    return Jc


J_ = base_polynomial(); assert max(map(sum, J_)) == DEG
J_ = {k: v * R ** sum(k) for k, v in J_.items()}      # now a polynomial in s = y/R
path = here / ("base_%s.xz" % name)
if write:
    data = dict(centre=name, radius=RADIUS[name], degree=DEG, bits=BITS, coefficients=[[*k, int((v.mid() * A(2) ** BITS).floor().unique_fmpz())] for k, v in sorted(J_.items())])
else:
    data = json.loads(lzma.open(path).read()); assert (data["centre"], data["radius"], data["degree"], data["bits"]) == (name, RADIUS[name], DEG, BITS)
C = {tuple(r[:3]): r[3] for r in data["coefficients"]}; assert set(C) == set(J_) and all(type(v) is int for v in C.values())
err = sum(abs(J_[k] - A(C[k]) / A(2) ** BITS) for k in C); ERR = int((err * A(2) ** BITS).upper().ceil().unique_fmpz()) + 1
print("%s: %d coefficients, total rounding %.1e, prepared in %.0f s" % (name, len(C), float(err), time.monotonic() - t0), flush=True)
n1 = DEG + 1


def least(j, u):
    """N_0 - sum |N_b| - ERR 2^(80+32j-80), in units of 2^-(80+32j)"""
    M = [0] * n1 ** 3
    for (a, b, c), v in C.items():
        M[(a * n1 + b) * n1 + c] = v << (j * (DEG - a - b - c))
    for x in u:
        P = [1]
        for _ in range(DEG):
            P.append(P[-1] * x)
        S = fmpz_mat([[comb(k, b) * P[k - b] if k >= b else 0 for k in range(n1)] for b in range(n1)])
        E = (S * fmpz_mat(n1, n1 * n1, M)).entries()
        M = [E[(i * n1 + a) * n1 + b] for a in range(n1) for b in range(n1) for i in range(n1)]      # rotate the axes
    return 2 * M[0] - sum(abs(v) for v in M) - (ERR << (j * DEG)) if M[0] > 0 else -1


def state(j, u):
    q = 1 << j; h = 1
    if sum(max(0, abs(x) - h) ** 2 for x in u) > q * q:
        return "o"
    lo, hi = [R * A(x - h) / q for x in u], [R * A(x + h) / q for x in u]
    return "?" if not covered(lo, hi, None) else "k"


def which(j, u):
    """index of a certified ball that contains everything over the box, by the estimate (7) of ../PROOF.md"""
    q = 1 << j; ny = [(R * A(x - 1) / q).union(R * A(x + 1) / q) for x in u]; y2 = sum(v * v for v in ny); lo2 = y2.lower() if y2.lower() > 0 else A(0); x2 = (R * R - lo2).upper()
    xm = A(x2).sqrt() if x2 > 0 else A(0); rad = Zr if name != "T" else [zball] * len(Zc)
    return [i for i, (zs, zh, z2, r) in enumerate(zip(zsoft, zhard, znorm, rad)) if R * R * A("1.000001") - 2 * sum(a * b for a, b in zip(ny, zs.entries())) + 2 * xm * zh + z2 + A("1e-12") < r ** 2]


out = []; stat = dict(o=0, p=0, k=0); worst = None
tree = iter(data["tree"]) if not write else None


def walk(j, u):
    global worst
    if write:
        s = state(j, u); w = which(j, u) if s != "o" else []
        if s == "o":
            c = "o"
        elif w:
            c = chr(97 + w[0])
        else:
            c = "p" if j >= 3 and least(j, u) > 0 else "8"; assert c == "p" or j < 12
        out.append(c)
    else:
        c = next(tree)
        if c == "o":
            assert sum(max(0, abs(x) - 1) ** 2 for x in u) > 1 << (2 * j)
        elif c not in "p8":
            assert ord(c) - 97 in which(j, u), ("not in the certified ball", j, u)
    if c == "8":
        for a in (-1, 1):
            for b in (-1, 1):
                for d in (-1, 1):
                    walk(j + 1, (2 * u[0] + a, 2 * u[1] + b, 2 * u[2] + d))
        return
    stat["k" if c not in "op" else c] += 1
    if c == "p" and not write:
        v = least(j, u); assert v > 0, ("not positive", j, u); v = float(A(int(v)) / A(2) ** (BITS + DEG * j)); worst = v if worst is None else min(worst, v)


walk(0, (0, 0, 0))
if write:
    data["tree"] = "".join(out); assert max((ord(c) for c in out if c not in "op8"), default=97) < ord("o")
    path.write_bytes(lzma.compress(json.dumps(data, separators=(",", ":")).encode(), preset=9 | lzma.PRESET_EXTREME)); print("written", path.name, path.stat().st_size, "bytes", stat, "%.0f s" % (time.monotonic() - t0))
else:
    assert next(tree, None) is None
    print("PASS %s: the base polynomial is positive on %d boxes (least value %.2e), %d boxes lie in certified balls, %d outside; %.0f s" % (name, stat["p"], worst, stat["k"], stat["o"], time.monotonic() - t0))
