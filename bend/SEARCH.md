# Numerical discovery and the two 58-contact searches

None of the search programs are used by [replay.sh](replay.sh).
The two workspaces on Worldstream for proposal generation and checking
were `/home/lukas/thomson21-bend.VPPKppNF` and
`/home/lukas/thomson21-bend-check.VVGg6nCz/Thomson21-bend`.
The former contains older versions of some programs and experiments
which were inconclusive. Use the release code for verification.

## Resume in a separate scratch copy

The optional `Thomson21-bend-search.tar.xz` extracts in the project
root of a disposable copy. It contains only the two partial search
trees in `flux/build/return` and the higher-order attempts under
`bend/build/lenses`. The strict result, compiled tables, and the
release source are required separately. For a full rebuild from the
previously checked strict reduction, run `bash bend/replay.sh rebuild`
in the scratch copy. The following commands build the proposal libraries.

~~~bash
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
bash continuum/build.sh search
bash prune/build.sh
bash coupled/search/build.sh
bash coupled/search/fine.sh
bash coupled/search/spread.sh
bash strict/search/budget.sh
bash strict/search/full.sh
bash strict/search/lift.sh
bash bend/search/buildfit.sh
bash bend/search/engine.sh
bash bend/search/dense.sh
~~~

After extracting the search archive, the following lists the remaining
paths in the discovery trees. The number of paths is a diagnostic
of that particular subdivision. It is not a bound for the cost of
a complete proof.

~~~bash
PYTHONPATH=bend/search python3 -B - <<'PY'
from collections import Counter
from lens1 import finds

for j, i in [(3, 10), (8, 2)]:
    paths = list(finds(j, i))
    print(j, i, len(paths), Counter(map(len, paths)))
PY
~~~

| Original assignment | Unfinished paths | Depth |
|---|---:|---|
| 3/10 | 251 | 21 |
| 8/2 | 475 | 249 at depth 15 and 226 at depth 16 |

[The optional verifier](resume58.py) checked all 3,004 completed
comparisons in the saved trees. [Its log](resume58.log) records the
result. Before any further search changes that archive, run
`WORKERS=18 python3 -Bu bend/resume58.py` with the compiled proof
kernels. It reconstructs the missing paths as retained boxes and
checks the [compressed output](open58.xz) byte for byte after
decompression. The top-level list stores family, index and a list
of pairs of path and box. Each box contains the 210 product
intervals in the main labels. To produce these boxes, the verifier
uses the original split rule above every open node, then applies
the new crossed-product sum and interval propagation at that node.
Any relabelled minimizer satisfies the same necessary root conditions
for its assignment. The partial verification is separate from the
proof that all other assignments with 58 or more contacts are
excluded. Both listed assignments still require exclusion.

The archive was tested in a separate Worldstream copy with the above
builds. To try the first unresolved 3/10 leaf and then a longer run,
use

~~~bash
ENGINE=dense.so COUNT=1 WORKERS=1 python3 -Bu bend/search/lens1.py 3.10.21
ENGINE=dense.so WORKERS=8 python3 -Bu bend/search/lens1.py 3.10.21
MODES=02 WORKERS=8 python3 -Bu bend/search/lift1.py 3.10.21
BATCH=1 DEPTH=22 BUDGET=300 MAXOPEN=5000 WORKERS=8 python3 -Bu bend/search/deepen.py 8.2
~~~

The last job considers unresolved scalar paths only. Subsequent
high-order trials can test their ancestors as well. A further split
of an unresolved path is an alternative to repeating the same
unsuccessful fit. No form of successful return from a search job
can replace the verifier. For a completely closed tree, use for
example `python3 -Bu bend/single.py --pack 3.10`, which writes
`bend/build/3.10.xz` and independently checks the tree. Before
changing the proved indices update the explicit coverage tests,
counts and all consequences that depend on the open list.
Only 3/4 and 7/2 are used from `single.xz` in this release.

## How the force comparisons were found

The earlier scalar model suggested splits at competing minima of the
two adjacent faces. On difficult branches we fitted a trial shape using
[the old constrained model](../strict/search/phys.py). The positions
and force imbalance of this trial gave directions to test. No bound on
the actual minimizer's distance to the trial is assumed.

* [trial.py](search/trial.py) forms the nine radial coefficients in
  the new [force proof](FORCE.md). Each pair of positive Young
  weights starts at a scale chosen using derivatives at the numerical
  centers. [charge.py](search/charge.py) rounds all centers, multipliers
  and positive weights to dyadics. The directed evaluator builds its
  coefficients anew.
* On two crossings, the most useful directions included the
  projections of the forces at 16 and 17 on 13 and 6 respectively,
  together with directions from 11, 7, 19, 20 toward 3, 10, 9, 8.
  [warm.py](search/warm.py) lists the tests, with negative signs for
  these six projections. For a single crossing the chosen directions
  depend on the marked quadrilateral, see [lone.py](search/lone.py).
* [buildfit.py](search/buildfit.py) applies fixed prices to the earlier
  degree-eleven optimizer. [engine.py](search/engine.py) combines
  up to six fitted nonnegative weights on signed sums using spare
  coordinates of the proposal model. It uses nested grids from the
  [59-contact solver](../crown59/search/adaptive.py). To reduce
  cancellation, the smoothed minimum is evaluated on differences
  from the smallest sampled value. The actual proof checks the full
  continuous intervals, never a sample grid alone.
* [traverse.py](traverse.py) binds the 40 retained paths of the
  previous 58-contact double crossings. The discovery runs started
  from the previous degree-eleven states. [refine.py](search/refine.py)
  and [seal.py](search/seal.py) varied the weights where a first test
  failed. For 59 contacts [hub.py](search/hub.py) began with the
  verified subdomains and [zoom.py](search/zoom.py) generated
  polar-aware splits. The denser passes tried to certify entire
  ancestors. This allowed many later splits to be dropped. Several
  historical drivers refer to intermediate arrays in the exploratory
  workspace. These are not required for the two restart examples.

## Other searches

The [diagonal search](search/sumfit.py) uses the linear penalty on
the sum of the two diagonals. In an exploratory copy, [lone.py](search/lone.py)
generates row seeds and [diagfit.py](search/diagfit.py) an initial
fit at threshold .955. The .940 proof used successive passes at
increasing depth. Use `DEPTH=26 WORKERS=8 python3 -Bu bend/search/sumfit.py 940`
and check coverage with `python3 -Bu bend/diagonals.py --pack 940`
only after all required trees are complete. The [hull discovery
notes](../whole/README.md) give the additional affine fitter build
`bash flux/search/psearch.sh`. After that build,
`NAME=helix WORKERS=6 BUDGET=300 python3 -Bu bend/search/extra.py`
tries individual omissions in 3/10 and 8/2. Only the two complete
polar events were used. The four remaining endpoint searches are
inconclusive.

For the optional signed energy improvement the preliminary run
`python3 -Bu bend/lower.py --initial` measures each earlier leaf.
The search `WORKERS=18 NODES=24 DEPTH=12 GOAL=-.008999 python3 -Bu bend/search/raisebound.py`
fits the weak leaves. Run `python3 -Bu bend/lower.py --pack -.008999`
only in a disposable copy. It replaces the output files and rechecks
all final bounds including unchanged incoming leaves.
