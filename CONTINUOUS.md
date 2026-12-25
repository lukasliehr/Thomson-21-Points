# Three completion families for the Thomson problem at 21

**16 December 2026. Global optimality remains open.** Conditional on the previous geometric arguments and plantri 5.8 census, any global minimizer has a selected completion in **case 3, 7 or 8** of [the original 25](advance/compact/open.g6). The [continuous comparisons](continuum/PROOF.md) exclude the other 22 with every allowed contact assignment. The new stage also gives a short reconstruction, necessary restrictions on the contact graph, and larger sufficient regions in which a competitor is settled.

For unit vectors \(x_i\) let \(t_{ij}=x_i\cdot x_j\) and \(E=\sum_{i<j}(2-2t_{ij})^{-1/2}\). The [local proof](local/PROOF.md) isolates a stationary point \(X_*\) with symmetry \(C_{2v}\) whose energy begins
\[
 167.64162239927044100739158934228963\ldots
\]
The separately normalized [integer trial \(P\)](local/reference.txt) is within aligned distance \(10^{-99}\) of \(X_*\). We retain the ceiling \(U=167.6416224\). The unresolved claim is that a global minimizer must be an orthogonal image of \(X_*\) up to permutation.

## Global energy interval

Under the stated premises the minimum satisfies
\[
 \boxed{167.6201313368 < E_{\min} < 167.641622399270442.}
\]
The upper endpoint is rounded up from the [trial evaluation](advance/competitor.log). The [lower-bound calculation](continuum/PROOF.md#5-retaining-a-quantitative-global-lower-bound) keeps signed comparisons on every remaining domain. The 537 leaves of [the energy archive](continuum/lower.xz) give the following bounds, with the original 25-case numbering. They are conditional on being a possible global minimizer in the specified case.

| Case | Representatives | Leaves | Strict lower endpoint | Index giving the weakest bound |
|---|---:|---:|---:|---:|
| 3 | 214 | 285 | 167.6201313368 | 0 |
| 7 | 83 | 95 | 167.6201394928 | 24 |
| 8 | 93 | 157 | 167.6201359191 | 1 |

A global minimizer exists and is covered, so the smallest of the three bounds applies globally. The interval width is less than .021492. The per-representative [energy bounds](continuum/energy.json) and [replay](continuum/lower.log) quantify what remains. The weakest bound is on the unchanged case 3. The lower endpoints do not estimate the energies of realized stationary configurations.

## What the proof now forces

Use \(G\) for the actual contact graph at \(t\ge.44\), \(R\) for its plane map after removing both diagonals of every crossing, and \(T\) for the [selected triangulation](cover/COMPLETION.md). A weak edge of \(T\) is absent from \(G\). A mark restores an omitted crossing diagonal in \(G\). Let \(W,M\) be their respective counts.

* Of 36,356,611 initial triangulations, 36,356,608 have been excluded. Each of the remaining three has maximum degree six. There is one common labelling with **55 shared edges and 34 shared triangular faces**. The first 25-family reduction had 49 and 22 respectively.
* **\(R\) is 4-connected.** Both \(R\) and \(G\) have degrees four through six and at most three vertices of degree four. Since \(R\subseteq G\), the same connectivity bound holds for \(G\).
* **\(W+2M\le5\)** and **\(M\le2\)**. In particular \(52\le |E(G)|=57-W+M\le59\). At most five quadrilaterals occur in \(R\). If there are five, all are unmarked and only two assignments up to relabelling remain, both on case 3. See [the final degree table](continuum/profile.log).
* [The exact contact list](continuum/open_patterns.json) has 887 labelled possibilities and **390 representatives** under verified automorphisms of \(T\). If the choice of diagonal in \(T\) is forgotten, [full adjacency comparisons](continuum/maps.json) yield at most 110 plane graphs \(R\), or 171 pairs \((R,G)\). Different completions of the same pair can still involve different continuous constraints.

Each count is a bound on possibilities. No geometric realization follows from surviving a test.

| Case | Word | First diagonal | Second diagonal | Forced contacts | Undecided pairs | Labelled assignments left | Representatives |
|---|---|---|---|---:|---:|---:|---:|
| 3 | `10` | 11,17 | 16,20 | 41 | 24 | 422 | 214 |
| 7 | `11` | 11,17 | 17,19 | 49 | 11 | 151 | 83 |
| 8 | `00` | 7,16 | 16,20 | 46 | 18 | 314 | 93 |

Indices in this table are **reference indices**, starting at zero. In [remaining.json](continuum/remaining.json) the map `permutations[str(j)][i]` is the position of reference point \(i\) in graph record \(j\). Case 8 is the candidate. A check on all 210 pairs gives 39 contacts forced in common and 66 possible contacts in the union. The shared 55 edges belong to \(T\), so 55 is not a lower bound on the number of contacts. The switch from two bits to a particular triangulation places no symmetry assumption on the unknown points.

## How the reduction works

1. **Every triangular face has plane height above .806.** A right or obtuse all-contact triangle reduces to a simplex of products and four positive-definiteness checks. In an acute triangle an exterior charge cannot cover its circumcenter through a contact rim. The supporting construction already treats weak faces. This permits the determinant inequality on all 38 faces, bounds products at graph distance four by \(-.30\), and improves lower bounds across edges. [Geometry and interval proof](continuum/PROOF.md)
2. **Make the two-face weights depend on the shared product.** A weak edge admits a variable affine weight on the support inequality. A strong edge with a unique opposite incidence uses a truncated quadratic weight on the diagonal order inequality. Independent shifts at radial nodes balance the two copies of each shared edge. All numerical proposals are checked with directed tables and integers. The test removes half-intervals and then branches where necessary. [Prefix proof and binary covers](continuum/PROOF.md) · [Additional trees](dual21/README.md)
3. **Use simultaneous changes.** A comparison excluding a specified subset of weak and marked events excludes every superset too. There are 1,324 such forbidden sets after transporting the witnesses. Direct enumeration and the face matching recursion agree on the same 2,449 possibilities. Comparisons with all contact decisions fixed reduce these to 887. [Contact proof](continuum/CONTACTS.md)
4. **Reduce local entry to 39 intervals.** A tree of 19 oriented faces starts with a single edge and adds one point per face, giving \(1+2\cdot19=39\) input products. The angular velocity of each moving frame gives a derivative bound on the whole path between a reference and the unknown tuple. The [path-length proof](continuum/CURVE.md) and [larger local theorem](extend21/README.md) settle three explicit boxes. The second reconstruction order reaches all points in just four layers.

Beyond the 537 signed bounds, the reduction checks 7,005 individual energy comparisons, counting the fitted prefix, the two types of whole-family trees, conditional interval tests, forbidden subsets and exact-assignment trees. These comparisons cover overlapping hypotheses. The number of cases eliminated follows from the covering logic, not the number of successful inequalities.

## Where the local theorem applies

Let \(Z\) denote the normalized [exchange table](bridge/saddle.txt), and \(g\) the 210 unordered products. The [annulus argument](extend21/README.md) excludes aligned distances .162 through .20999 about \(Z\) at the trial ceiling. It extends the sufficient Gram radius about \(Z\) from .43035 to **.5542**. The same proof package raises the affine projector test limit from .008479 to **.03629** at this energy. It also checks sufficient conditions on 44, 52 and 57 products.

For the three remaining completions, after the indicated relabelling, each of the following simultaneous bounds on just the primary 39 inputs suffices.

| Center | Half-width | Consequence at a global minimum |
|---|---:|---|
| \(P\) | .0039 | Congruent to \(X_*\) |
| \(Z\) | .0045 | Congruent to \(X_*\) |
| [Second table](push/stationary/second.txt) | .0034 | Strict exclusion |

These statements apply to all configurations satisfying their hypotheses. The [box checker](continuum/screen.py) also checks reconstruction, interval intersections and mandatory changes. The full starting envelope retains all three words.

The local solution itself has exactly the candidate's 57 contacts with no crossings by the [classification](classification/check.py). Its contact graph is a triangulation, so no change is required. Any other global minimizer must remain outside the sufficient entry regions in every applicable labelling. The current proof gives no global bound on that exterior.

## Replay

The wrapper [check21.sh](check21.sh) runs the new stages and the local prerequisites. Use `bash check21.sh all` to include the earlier reduction from the census, `bash check21.sh new` to start at its verified output, or `bash check21.sh cached` to reuse both interval tables after a previous run. It checks [the manifest](CONTINUOUS.sha256). The individual commands below expose the dependencies.

On the machine configured for Worldstream, transmit the project to a fresh directory as in [the handoff](HANDOFF.md). The following commands run from the project root on Worldstream with assertions enabled.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
bash handoff/smoke.sh
WORKERS=16 bash advance/replay.sh
bash replay.sh local
python3 -B push/stationary/check.py candidate
python3 -B push/stationary/check.py second
python3 -B push/stationary/targets.py
bash extend21/replay.sh
WORKERS=8 bash continuum/replay.sh
python3 -B continuum/regression.py
python3 -B continuum/regions.py
WORKERS=8 python3 -B continuum/lower.py
~~~

The [previous census](advance/README.md) provides the start at 25. For the incremental result, `continuum/replay.sh` rebuilds both table resolutions and runs the graph, interval, pattern, map and coordinate checks. `cached` after the script name reuses both checked table files, verifies their digests and recompiles the two scalar kernels. The [local replay](continuum/local.log), [table construction and first comparisons](continuum/geometry-replay.log) and [combined interval replay](continuum/replay.log) are separate measurements. The [additional controls](continuum/controls.log) check all 390 root domains, and [negative tests](continuum/regression.log) exercise interval boundaries and malformed witness rejection. On the shared host the combined interval replay took 10 min 5 s with precomputed tables and twelve workers. The two table builds took 20.8 and 86.6 seconds in a separate run. The independent enumeration audit, supplementary controls and the numerical lower bound are timed separately. The original 32 min 27 s measurement covers the previous reduction only. No timing here estimates the missing global proof.

## Provenance

The [earlier study](SOURCES.md) identifies the mathematical sources and previous code. The additional distance and product-cut ideas were informed by the 20-point proof package on Worldstream, particularly `~/thomson-n20-route/Thomson20-CAP/polar`, `rankend`, `faces` and `move`. The 21-point triangulation is constructed differently. The face-height argument and the conditions for both diagonal multipliers are proved for this particular completion. No result from another value of \(N\) is assumed as a theorem about these configurations.

This is a computer-assisted research reduction, subject to the geometric proofs, checker arithmetic and earlier enumeration. Independent review remains necessary.
