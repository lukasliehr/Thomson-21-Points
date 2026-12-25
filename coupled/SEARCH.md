# Numerical discovery and restarting the search

The [verifier](README.md) and the [plane graph checks](SKELETON.md) run independently of this code. The optional programs here use floating-point searches to suggest bounds and branching coordinates. A positive estimate from the optimizer is insufficient for exclusion.

## Restart from a signed leaf

In a Worldstream scratch copy first run `bash coupled/replay.sh new`. The following extra commands compile the optional numerical models and try two local improvements. They use the project environment with OpenBLAS and AVX-512.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
bash continuum/build.sh search
bash prune/build.sh
bash coupled/search/build.sh
bash coupled/search/fine.sh
bash coupled/search/spread.sh
python3 -B coupled/search/resume.py
MODEL=refined.so python3 -B coupled/search/resume.py 8 0 --angular
~~~

[resume.py](search/resume.py) reads the [energy table](energy.json) and [signed witnesses](signed.xz). With no arguments it chooses the weakest representative and leaf. With a case and index it chooses that representative's weakest leaf. To inspect any other terminal use `--path 1001110` or another path for that tree. It replays every incoming split and evaluates the stored witness again before fitting. It uses the original representative's record labels. No numerical scratch array from an earlier session is required for these two commands.

The ordinary model reports possible split positions in the original 210-slot order. The angular model tests the larger form. The [example output](resume.log) shows improvements on individual leaves. New proposals are saved only in `coupled/build/`. To update the proof, substitute only under the verified path, then repeat the full signed verification across the resulting trees. In particular a better lower bound for one leaf of a 255-leaf tree does not determine its minimum.

## How the models were used

The starting point is [the earlier continuous optimizer](../continuum/search/README.md) with the modifications for [fixed assignments](../prune/search/README.md). [baseline.py](search/baseline.py) and [trees.py](search/trees.py) used those factors with the contact decisions fixed. The two sides of the discontinuity at .44 matter even in the numerical reporting function. We eliminated the separate budget prices when proposing a comparison with fixed statuses.

* [anchor.py](search/anchor.py) fits a trial set of unit vectors with penalties for product violations, the support inequalities across weak links and the order of marked diagonals. [physical.py](search/physical.py) prioritizes cuts at the short diagonal positions observed in this constrained fit. The physical trial supplies no lower bound.
* [spread.py](search/spread.py) uses the actual interval endpoints in the sampling grids and records the two-face costs at each shared product. A large separation between competing near-minima often identifies an effective split. [balance.py](search/balance.py) scores these ranges at several tolerances. [positive.py](search/positive.py) fitted both children, saving enough information to continue from a partial tree. [collect.py](search/collect.py) includes only complete trees.
* [floorfit.py](search/floorfit.py), [uniform.py](search/uniform.py), [repair.py](search/repair.py) and [price.py](search/price.py) repeatedly revisited the lowest signed leaves, initially from `continuum/lower.xz`. A subtree replaces an old leaf only when its weakest child improves that bound. The final verification has no dependency on estimates saved during this procedure.
* [common.cpp](search/common.cpp) and [the embedding search](search/common.py) generated possible vertex permutations. [pick.py](search/pick.py) compared choices of shared edges, remaining pair slots and triangulation words. A short list of permutations suffices for the positive witness. The independent Python obstruction in [skeleton.py](skeleton.py) proves the upper limit on edges common to this list.

The historical batch programs read intermediate arrays, logs and partial trees from the discovery directory. Some of them write proposal archives. Run such experiments in a separate scratch copy. The restart commands above are the direct entry point from the distributed results. The historical scratch data have no role in the proof.

## Proposing angular corrections

The numerical parameterization of a face charge to subtract is
\[
  (z_f-G_f d_f)^TW_f(z_f-G_f d_f)+\tfrac12 d_f^T B_f d_f,
 \qquad W_f=L_f L_f^T+10^{-4} I.
\]
Use the angular differential at the centers plus an arbitrary correction as \(G_f\). The matrix \(B_f\) is symmetric. Write \(S\) for the matrix summing corners into the 21 vertex rows, \(G\) for the stacked predictor on shared edges and \(W\) for the block diagonal weight. Minimizing over all \(Sz=0\) reduces the quadratic test to a matrix of order 57,
\[
 Q=B_{\rm assembled}+2(SG)^T(SW^{-1}S^T)^{-1}(SG).
\]
Subtract half of a smooth lower estimate for its smallest eigenvalue from the diagonal of each local \(B_f\). Each edge occurs twice. [lift.hpp](search/lift.hpp) differentiates that estimate to guide the optimizer. [probe.py](search/probe.py) converts to a direct, dyadic quadratic, with a small positive shift. The separate integer test on 150 variables must pass for the actual rounded form.

For further progress the important difficulty is the gap between the many independent face minima and one consistent tuple of vectors. The simultaneous angle equations and the repeated products provide ways to constrain that gap. The present comparison uses angular deviations quadratically but still prices each opposite chord by the two linear frame inequalities. Another direction is to work directly with the six quadrilaterals and the common 19-face reconstruction. In either approach the case containing \(X_*\) needs an entry argument in addition to strict exclusions.
