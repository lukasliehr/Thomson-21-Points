"""One solve of the enumeration: the typed bound (tby.py: degree D, two-point terms up to degree `zonal`) on the cell of a
pattern given by its canonical key (enum16.py).  Used by enum16run.py in worker processes; also from the command line:

    python enum16solve.py KEY [D=4] [zonal=12] [tol=1e-9] [RULE]

Floating point; the result is a number, not a proof.

First tries (campaign for 15 points, PLAN-FAST.md 2.2; this is the only change against the file of src-a).  A task may
carry a seventh entry, a rule of mixdeg.py.  Then the program restricted by that rule is solved first: "inc:v" (degree 6
only on the triples of classes that contain the labelled point v, degree 4 elsewhere) before a solve of degree 6, "none"
(degree 2 on every triple, the two-point terms unchanged) before a solve of degree 4.  The restricted program is the
program of degree D with some variables of its certificate set to zero, so its corrected bound is a valid bound of degree
D for the same cell.  If it excludes the pattern (corrected bound above the margin; a status "primal infeasible" of the
restricted program is not taken), its record is returned in place of the record of the whole program, with the field
`mix` (the rule) and with the padded solution kept like any other: a solution of the program of degree D with zero
rows.  If it does not exclude, the whole program is solved as before and the record gets the fields `first` (rule,
status, bound, time of the try) and `first_s`.  A record that says "not excluded" (st "A") is therefore always a record
of the whole program.

Solutions of the excluding solves (environment variable ENUM16_SOLDIR=<folder>).  An exact certificate of an exclusion
is made from the solver's solution of this very program (N16/exact: mkcert.py --sol).  If the variable is set, the
solution (the free variables and the PSD variables, as tby.run returns them) of every solve that excludes its pattern
is written to <folder>/theta-<a>_<b>/D<D>-z<zonal>/<n>/<key>.npz, and the record gets the fields `sol` (the path below
<folder>) and `sol_bytes`.  A failure to write is recorded (`sol_error`) and changes nothing else.  Not set: as before.
"""
import os
import sys
import time

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

N = 15
ESTAR = 80.670244114293908
THETA, TOP = os.environ.get("ENUM16_THETA", "2/5"), "4/5"     # contact threshold (a fraction, as text) and upper end of all intervals
MARGIN = 1e-4          # a pattern is excluded when the corrected bound exceeds E* by more than this
TIME_LIMIT = 3 * 3600.0
SOLDIR = os.environ.get("ENUM16_SOLDIR", "")                    # keep the solutions of the excluding solves there (see the head)


def sol_path(key, D, zonal, theta=None):
    """Path, below the folder of the solutions, of the solution of a solve."""
    th = (theta or THETA).replace("/", "_")
    return os.path.join(f"theta-{th}", f"D{D}-z{zonal}", key.split(".")[0], key + ".npz")


def make_cfg(key, D=4, zonal=12):
    import enum16 as e
    n, adj, closed = e.pat_of_key(key)
    pb = {}
    for a in range(n):
        for b in range(a + 1, n):
            pb[f"{a},{b}"] = [THETA, TOP] if (adj[a] >> b) & 1 else ["-1", THETA]
    if n < N:
        for a in range(n):
            pb[f"{a},{n}"] = ["-1", THETA if (closed >> a) & 1 else TOP]
        if N - n >= 2:
            pb[f"{n},{n}"] = ["-1", TOP]
    sizes = [1] * n + ([N - n] if n < N else [])
    return dict(N=N, name=key, D=D, class_sizes=sizes, pair_bounds=pb, box_products=False, reference=ESTAR, zonal=zonal,
                minor_deg=max(zonal, D), meta=dict(Estar=ESTAR, key=key, theta=THETA, top=TOP))


def classify(status, safe, primal=None, margin=MARGIN):
    """('X' excluded | 'A' not excluded, note).  The corrected bound decides; an unbounded value (the relaxation of the cell
    is infeasible) is an exclusion.  Notes: ok, inf (status primal infeasible), num (the solver stopped early)."""
    if "PrimalInfeasible" in status:
        return "X", "inf"
    if status.startswith("Solved"):
        return ("X" if safe > margin else "A"), "ok"
    if status.startswith("ERROR"):
        return "A", "err"
    if safe > margin:
        return "X", "num"
    return "A", "num"


def _one(cfg, nthr, tol, rule=None):
    """One solve of the typed bound on the cell cfg: the whole program (rule None) or the program restricted by `rule`
    (mixdeg.py; the solution is padded with zeros to the size of the whole program).  Returns (record, solution, sizes of
    the restricted program)."""
    import tb2
    import tbx
    import tby
    info = {}
    if rule is None:
        def _solve_clarabel(m, threads=1, tol_=1e-9, max_iter=200, verbose=False):
            return tb2.solve(m, nthr, tol_, max_iter, "auto", verbose, (f"time_limit={TIME_LIMIT}",))
    else:
        import mixdeg
        _solve_clarabel = mixdeg.make_solver(rule, info, nthr, (f"time_limit={TIME_LIMIT}",))
    tbx.solve_clarabel = _solve_clarabel
    rec, m, sol = tby.run(cfg, "clarabel", 1, tol, 200)
    del m
    return rec, sol, info


def solve(task):
    """task = (key, D, zonal, tol, tag[, threads[, rule]]) -> compact record (dict).  threads: threads of the linear algebra
    of the solver (the environment variable RAYON_NUM_THREADS of the process must not be smaller).  rule: a rule of
    mixdeg.py for a first try with the restricted program (see the head), or None."""
    key, D, zonal, tol, tag = task[:5]
    nthr = task[5] if len(task) > 5 else 1
    rule = task[6] if len(task) > 6 else None
    t0 = time.time()
    out = dict(key=key, D=D, zonal=zonal, tol=tol, tag=tag, n=int(key.split(".")[0]), theta=THETA)
    if nthr > 1:
        out["threads"] = nthr
    sol = None
    try:
        cfg = make_cfg(key, D, zonal)
        rec = None
        if rule:
            t1 = time.time()
            try:
                rec1, sol1, info = _one(cfg, nthr, tol, rule)
                st1, note1 = classify(rec1["status"], rec1["safe_minus_ref"], rec1["primal_minus_ref"])
                if st1 == "X" and note1 != "inf":
                    rec, sol = rec1, sol1
                    out["mix"] = rule
                    out["mix_eqs"] = info.get("equations_kept")
                else:
                    out["first"] = dict(rule=rule, status=rec1["status"], b=rec1["minus_ref"], safe=rec1["safe_minus_ref"],
                                        s=round(time.time() - t1, 2), eqs=info.get("equations_kept"), rss_mb=rec1["maxrss_mb"])
                del rec1, sol1
            except Exception as ex:                                     # noqa
                out["first"] = dict(rule=rule, status="ERROR:" + repr(ex)[:200], s=round(time.time() - t1, 2))
            if "first" in out:
                out["first_s"] = out["first"]["s"]
                import gc
                gc.collect()
        if rec is None:
            rec, sol, _ = _one(cfg, nthr, tol)
        out.update(status=rec["status"], it=rec["iterations"], b=rec["minus_ref"], safe=rec["safe_minus_ref"],
                   primal=rec["primal_minus_ref"], build_s=rec["build_s"], solve_s=rec["solve_s"], eqs=rec["equations"],
                   psd=rec["psd_scalar"], rss_mb=rec["maxrss_mb"], loss_id=rec["loss_identity"])
    except Exception as ex:                                             # noqa
        out.update(status="ERROR:" + repr(ex)[:300], it=-1, b=float("nan"), safe=float("-inf"), primal=float("nan"),
                   build_s=0.0, solve_s=0.0, eqs=0, psd=0, rss_mb=0.0, loss_id=float("nan"))
    out["st"], out["note"] = classify(out["status"], out["safe"], out["primal"])
    if SOLDIR and sol is not None and out["st"] == "X":
        try:
            import numpy as np
            rel = sol_path(key, D, zonal)
            f = os.path.join(SOLDIR, rel)
            os.makedirs(os.path.dirname(f), exist_ok=True)
            tmp = f[:-4] + f".tmp{os.getpid()}.npz"
            np.savez_compressed(tmp, vfree=sol["vfree"], vpsd=sol["vpsd"])
            os.replace(tmp, f)
            out["sol"], out["sol_bytes"] = rel, os.path.getsize(f)
        except Exception as ex:                                         # noqa
            out["sol_error"] = repr(ex)[:200]
    out["wall_s"] = round(time.time() - t0, 2)
    out["pid"] = os.getpid()
    out["date"] = time.strftime("%Y-%m-%dT%H:%M:%S")
    return out


def init_worker():
    try:
        os.nice(0)
    except Exception:                                                   # noqa
        pass
    import numpy            # noqa: F401  (warm up the imports once per worker)
    import scipy.sparse     # noqa: F401
    import clarabel         # noqa: F401
    import tby              # noqa: F401
    import mixdeg           # noqa: F401


if __name__ == "__main__":
    import json
    key = sys.argv[1]
    D = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    zonal = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    tol = float(sys.argv[4]) if len(sys.argv) > 4 else 1e-9
    rule = sys.argv[5] if len(sys.argv) > 5 else None
    print(json.dumps(solve((key, D, zonal, tol, "cli", 1, rule))))
