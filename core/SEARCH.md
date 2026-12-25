# Numerical discovery

Only the [replay](replay.sh) determines the conclusions. These programs are search tools. Use a disposable Worldstream copy with the project environment and a single BLAS thread for Python. The search directories are deliberately outside the checkers' inputs.

## Two 16-spoke certificates

The main design question was whether two whole orbits of spokes could be left free. Start with the [invariant envelope](../joint/events.json) in exchange-table labels. Use 21 singleton classes, the eight verified permutations, degree eight in the three-point blocks and a common negative price on the squared Gram deviations. For the stronger version also use the five proved outer-edge floors. The group is used only to express the optimization in orbit coordinates.

The solver builds on [the labelled search for 21](../push/entry/search/README.md), the N15 reference checkout described there, and the optional blocked factorization and accumulation code in `~/thomson-n20-route/Thomson20-CAP/engine` on Worldstream. The exact proof imports no conclusion from either of those sizes. Run the following in a fresh copy from the project root for numerical proposals.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export LD_LIBRARY_PATH="$HOME/N16/env/py/lib"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export NTHREAD=6 BLOCK=640
bash core/search/setup.sh
(
    cd core/build/search
    bash run.sh design.py short8 8 12 .008 5:658,7:629
    bash run.sh design.py final8 8 16 .0068 0:545,1:537,2:540,3:521,4:501,5:648,7:619
)
bash core/search/export.sh short8
bash core/search/export.sh final8
python3 -B core/search/compact.py
~~~

The five arguments to [design.py](search/design.py) specify a name, triple degree, Legendre order, price and orbit floors in thousandths. With no arguments the solver prints the orbit IDs. The two searches kept earlier iterates when a later factorization lost definiteness. [emit.py](search/emit.py) applied three corrections to the positive factors. The exact original bounds are recorded in [the short export](search/fshort.log) and [the stronger export](search/final8export.log) before compact rounding. Numerical iterates can differ across runs.

[compact.py](search/compact.py) removes sufficiently small columns, rounds factor entries, slightly enlarges the domains and recomputes the full rational bound. The selected files use drop thresholds \(19\cdot10^{-6}\) and \(25\cdot10^{-6}\), with 29 and 32 fractional bits respectively in the reduced factors. The default exporter writes higher-precision candidates under `core/build`. The distribution contains the selected compact files at `core/short8.xz` and `core/final8.xz`. Any regeneration must pass [entry.py](entry.py), which also checks the intended domains and penalty. A bound reported by the optimizer alone is insufficient.

## Geometry

The [earlier signed-leaf tools](../coupled/SEARCH.md) supply the compiled fitters. [trial.py](search/trial.py), [cover.py](search/cover.py) and [resolve.py](search/resolve.py) fitted each comparison on a pooled event domain covering multiple assignments. Conditional permutations were applied to the entire interval box. The search selected one threshold per outer orbit with a few individual exceptions. For the ten diagonal slots [batch.py](search/batch.py) used the same approach on both tails. The stronger angle contradiction in [reflex.py](reflex.py) came from first reducing a hypothetical reflex angle to four side bounds and a diagonal bound. [rfit.py](search/rfit.py) then supplied short trees. The archive builders are research utilities, intended for the scratch directories containing the intermediate fits.

## Quantitative comparison

[states.py](states.py) can regenerate the ordering of weak leaves on the refined domains. [upgrade.py](search/upgrade.py) refitted the original labelled comparisons. [better.py](search/better.py) used the earlier coupled angular quadratics with the refined sampling model. [finishprice.py](search/finishprice.py) repaired the few remaining weak subtrees and selected the substitutions for the target \(E-U\ge-.01161\). This last stage uses intermediate scratch arrays from those runs. [lower.py](lower.py) verifies the archived substitutions without running any optimizer.

A new comparison should prioritize the whole two-event cover in [exterior.json](exterior.json). Improvements to individual signed leaves are useful for a better energy interval. To settle global uniqueness, the missing argument must cover every exterior case, including the exterior portion of 8/0.
