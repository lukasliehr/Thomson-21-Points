# Proposal generation and restart

The accepted objects are the six compressed witnesses in this folder,
the two entry witnesses under [venture](../venture/README.md), and
the three [59-contact packets](../crown59/README.md).
The [replay](replay.sh) also checks the trial matrix in the
[31-variable proof](FORCES.md). None of the logs from numerical
searches are proof inputs.

The exploratory Worldstream copy for this stage was
`/home/lukas/thomson21-strict.EDHdFZqC`. It includes the earlier
interval tables, `flux/build/return` and proposal files in
`strict/build`. It can contain code from experiments that were
superseded. The separate verification copy was
`/home/lukas/thomson21-strict-check.0203bqo4/Thomson21-strict`.
Use the release files as the source for replay. To resume numerical
search only, use the relevant intermediate folders from the
exploratory copy in a separate scratch directory. Keep the published
witnesses and logs intact. Commands with `--pack` or `--save` can
overwrite results.

## Search build

In a Worldstream scratch copy with the balance reduction and its
compiled tables, follow [the earlier setup](../flux/SEARCH.md) and
add the new numerical libraries.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
bash continuum/build.sh search
bash prune/build.sh
bash coupled/search/build.sh
bash coupled/search/fine.sh
bash coupled/search/spread.sh
bash strict/build.sh
bash strict/radial.sh
bash strict/search/budget.sh
bash strict/search/full.sh
bash strict/search/lift.sh
~~~

The proposal libraries allow approximate floating point arithmetic.
They are separate from the integer and directed comparison libraries.

## Degree eleven

[highrun.py](search/highrun.py) traverses earlier partial trees
under `flux/build/return/family.index`. It looks for a certificate
at an ancestor of one or more missing paths. [phys.py](search/phys.py)
minimizes a penalized energy to choose a candidate Gram matrix.
The additional factor rows start in directions of small eigenvalues
of the Legendre Gram matrices, with a penalty for the rows already in
use. [richstart.py](search/richstart.py) lets the numerical search
escape the stationary initialization with all additional factors
zero. The runs used initial widths including .06 and .08.

The [adaptive mesh](search/remesh.py) estimates the cost of fixing
each edge at a sample point on the two incident faces. It chooses
one-dimensional spacings using a density proportional to
\((.000035+\mathrm{gap})^{-1/2}\) with an added uniform component.
The [angular proposal](search/lens.py) returns dyadic coefficients
to the independent checker. [finish.py](search/finish.py) takes
further steps from saved ancestors. [repair.py](search/repair.py)
and [bisectx.py](search/bisectx.py) split unresolved domains using
the face costs. The latter can produce many new children when the
numerical bounds stabilize below zero.

For example, with the old partial trees available, use

~~~bash
WIDTH=.08 WORKERS=8 python3 -Bu strict/search/highrun.py 8.71.18
WORKERS=8 python3 -Bu strict/search/finish.py 8.72 20 24 32
~~~

For the two successes [check.py](check.py) collects the old paths,
direct high-degree leaves, alternate proposals in `build/redo` and
complete replacement subtrees in `build/finish`. To rebuild the
published coverage from the original discovery files use
`python3 -Bu strict/check.py --pack 3.155 8.70`. Retain the original
roots for those two indices. Any new complete exclusion requires
updating the proved index set and rechecking the subsequent counts.

For 8/71 the last exploratory continuation of 52 nodes increased the
queue to 3,473 in 900 seconds. For 8/72 a separate pass left 57
missing paths. These queues are not the release domains. The
verified [maps cover](maps.xz) stops at depth 14 and adds the .501
floors. It is reproducible with [stars.py](search/stars.py),
[deep.py](search/deep.py) and [choir.py](search/choir.py) given the
same discovery state and retained paths. Changing the paths can
require new floor certificates.

## Quadratic prices and signed bounds

[budget.py in the search](search/budget.py) adds linear and quadratic
prices with a squared nonnegative multiplier. The common rate of the
other terms can be changed when converting a fit to fixed point.
Use [the exact polynomial code](four.py) to verify the anchor prices,
and [the directed rounding rule](radial.py) for the radial estimates.
The four-point proof uses a simultaneous penalty on incoming and
outgoing pairs. A simple test with outgoing pairs alone gave weak
bounds. An exploratory five-point version failed to certify the
corresponding margins. It has no role in the result.

~~~bash
WORKERS=10 MARGIN=100 NAME=q100 python3 -Bu strict/search/qtree.py
python3 -Bu strict/four.py --pack
python3 -Bu strict/width.py --save
WORKERS=8 python3 -Bu strict/search/rad.py 6480
WORKERS=16 R=3300 BUDGET=550 python3 -Bu strict/search/multi.py
~~~

The last command resumes incomplete trees. Repeat as needed and
check that every required file exists before packing with
`python3 -Bu strict/radial.py --pack 3300`. The 6480 run only
initializes weights. The exact conclusion uses the final 3300 trees.

~~~bash
WORKERS=12 python3 -Bu strict/lower.py --initial
WORKERS=16 NODES=22 python3 -Bu strict/search/improve.py
SET=later WORKERS=8 NODES=70 DEPTH=22 python3 -Bu strict/search/finishlower.py
WORKERS=16 python3 -Bu strict/lower.py --pack
~~~

For the signed estimates, a floating-point score chooses which
replacement to try. The verifier then recomputes all 7,100 bounds.
The previous signed trees remain part of the proof.

## Low-spoke exclusions

[study.py](search/study.py) fits the 338 initial conditions.
[band.py in the search](search/band.py) resumes saved paths. It
recognizes a complete root by a tree of strict comparisons with no
missing child, with indices in the order of [focus.py](focus.py).
The default run addresses double crossings, and `REST=1` addresses
the other assignments. Use the same retained regions and subdomain
order throughout a continuation.

~~~bash
python3 -Bu strict/search/study.py
WORKERS=8 python3 -Bu strict/search/band.py
REST=1 WORKERS=12 DEPTH=22 BUDGET=640 python3 -Bu strict/search/band.py
~~~

Discovery used several passes with subsets, depth limits up to 35
and different priorities based on the number of pending children.
To focus on one of the [remaining choices](spokes.json), the
following call in the scratch project restricts dispatch to the
indicated key. It uses the same fixed-label splits throughout.

~~~bash
PYTHONPATH=strict/search REST=1 WORKERS=8 DEPTH=26 BUDGET=300 python3 -Bu - <<'PY'
from strict.search import band
items = band.both()
band.both = lambda: [(k, b) for k, b in items if k == (8, 0, 0, 0)]
band.run()
PY
~~~

This is an example of a branch to probe. Broad brute-force runs
have produced expanding queues on several of these assignments.
Only `python3 -Bu strict/band.py --pack` followed by the exporter,
the updated symmetry list and a replay on the new files can justify
any reduction in the published open list. The checker ignores
incomplete subtrees for the non-double assignments. A time limit and
the number of terminal nodes never count as a proof of coverage.
