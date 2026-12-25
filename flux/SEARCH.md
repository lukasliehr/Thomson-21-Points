# Reproducing the numerical searches

The [replay](replay.sh) checks the released witnesses without numerical optimization. For exploratory work use a separate Worldstream scratch copy. The following commands assume the previous tables have already been built there, for example by `WORKERS=11 bash flux/replay.sh rebuild`.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
bash continuum/build.sh search
bash prune/build.sh
bash coupled/search/build.sh
bash coupled/search/fine.sh
bash coupled/search/spread.sh
bash flux/search/psearch.sh
~~~

## Weighted comparisons

[prsearch.py](search/prsearch.py) adapts the numerical six-degree proposal engine. With the discrete budget terms inactive, one spare coordinate represents the square root of the nonnegative weight on an affine inequality. The derivative includes the constant and all the linear prices. The exact [integer check](priced.py) instead adds the given dyadic coefficients directly to the scalar lower bound.

~~~bash
python3 -B flux/search/fit_sum.py 1650
python3 -B flux/sums.py --pack
WORKERS=6 python3 -B flux/search/fan.py 2
python3 -B flux/wheels.py --pack
~~~

These commands rewrite the witnesses in the disposable copy. The second model first tries pooled omission events, then separates their rows as needed. The verification plan used here separates case 8, slot 204. If a different numerical search succeeds on that entire group, generate the six row witnesses as well before packing or supply a new coverage proof. Failed proposals are never verified as exclusions.

For the three-point recovery we tested which missing sets allow the retained points to be reconstructed from their common contact faces. We then selected anchors whose six cross products have useful upper bounds. The row permutations are deliberately chosen before the energy tests. The secant argument and the one-dimensional Bernstein calculation in [the proof](RECOVERY.md) remove the need for a subdivision of the three diagonal products. A preliminary search with four omitted points did not give a new universal theorem.

## Assignment trees

The [branch search](search/solve.py) starts at the individual necessary intervals of the wheels checkpoint. A numerical lower estimate guides the choice of a splitting edge with widely separated competing face minima. Leaf acceptance uses the earlier integer grid or adaptive interval checker. The `care` mode adds a denser proposal pass. The `lift` mode can also try the angular quadratic from [the previous search](../coupled/SEARCH.md) on difficult descendants. Proposals are saved under `flux/build/$JOB/case.index/` and a repeated command resumes missing paths. The time budget in seconds limits dispatch, allowing queued jobs to finish.

~~~bash
JOB=return SOLVER=lift BUDGET=600 WORKERS=10 BATCH=1 DEPTH=30 \
    python3 -B -u flux/search/solve.py 8.70
~~~

For this release, a first pass used `JOB=direct` with moderate numerical schedules. Further work used `care` and `lift`. For 7/57 we kept complete branches and resumed incomplete branches at a shallower depth in `JOB=return`. The five successful trees can be collected in a scratch directory with

~~~bash
python3 -B flux/exclude.py --pack 3.40 3.123 7.17 7.57 8.22
~~~

This creates `flux/build/complete.xz`. To consider a different set, keep the old witnesses, add the complete new trees, verify the union in a disposable directory and regenerate the profile and projections. If the set changes, revisit assertions about specific remaining assignments and all analytic conclusions using those assignments.

The original exploratory scratch directory on Worldstream was `/home/lukas/thomson21-flux.iScM212F`. Its `flux/build/return` contains partial searches for the remaining double crossings. The last 8/70 trial left 194 unclosed paths. The alternative proposals in that scratch directory, including attempts at higher Legendre orders, are unverified research data. The distributed proofs require none of those files. In particular a terminated or inconclusive run makes no claim about the points inside an unfinished path.

## Next mathematical targets

Try the two 59-contact assignments first if the objective is a smaller upper bound on the number of contacts. Both have graph 92, with different diagonal choices. For the other double crossings, in 8/70 the two diagonal inequalities are strict. A shared bound with prices on their signed differences could reduce the number of cases. In a narrower box the new recovery routine can also test force residuals directly. A complete proof still has to cover the unmarked and single-crossing assignments as well as the exterior of 8/0.
