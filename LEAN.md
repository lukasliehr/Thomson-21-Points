# What a Lean verification can take from this repository

[PROOF.md](PROOF.md) states the whole proof step by step. This file goes through the same steps with one question: which data does the repository contain, and what does a checker still have to compute? It also lists what is **not** needed, the places where rounded machine numbers decide something, and shortcuts that became
possible with the last step.

## 1. The target

[theorem/minimizer.json](theorem/minimizer.json) contains everything for a statement in the form of the theorems for 15, 16 and 18 points: coordinates of $X_\ast$ with 95 decimals in a frame where the four symmetries are changes of signs, the permutations, the orbits, the 57 edges and 38 faces, and 100 decimals of the energy.
[theorem/minimizer.py](theorem/minimizer.py) checks the file. In this frame the point 17 is $(0,0,1)$, six orbits lie in the mirror planes (one free parameter each) and two are generic (two parameters each), so the configuration has ten free parameters.

## 2. Which data are stored

"Complete" means: the files determine a finite computation with integers, rationals or intervals whose success proves the step, without any search by a floating-point program.

| Steps of PROOF.md | Stored | What the checker computes from it | Size |
|---|---|---|---|
| 1.1 – 1.5, 1.7, 1.8 | Positive semidefinite forms and multipliers as integers or decimals, complete | Positivity of explicit polynomials in two or three variables on boxes with a Gram determinant condition, by Bernstein subdivision. The boxes are not stored | 1.2: 7,466 rectangles. 1.3: 801. 1.5: 31,276 + 118,408 boxes. 1.7: 197,831. 1.8: 44,180 |
| 1.4 | constants only | Positive definiteness of 3 matrices of order 4 and 3,072 of order 10 | small |
| 1.6, 1.9, 1.11 | nothing | Written arguments about plane graphs and convexity | |
| 1.10 | as 1.2 | as 1.2, polynomials of degree 59 in three chord variables | about 28 million boxes for the five anchor tests |
| 2.1 | 17 coefficients, complete | 35 minima in three variables with arccosines and square roots, one-variable minima | table with $96^3$ nodes |
| 2.2 | plantri 5.8 source, counts and hashes | **The completeness of the enumeration is trusted.** plantri generates all 136,610,879 4-connected triangulations with 21 vertices before the restriction of the degrees | |
| 2.3 | the integer algorithm | For about 536,000 triangulations: minima of integer tables with $20^3$ entries per face, after at most three price updates. The prices are recomputed by the algorithm | |
| 2.4 | **one integer vector for each of 256,386 triangulations**, complete | The family inequality of [advance/stored/README.md](advance/stored/README.md): 38 minima in three variables and 153 in one variable per triangulation | 121 MB |
| 2.5, 2.6 | 966 + 1,377 vectors, complete | The same with $96^3$ nodes, then implications between the contact decisions | |
| 3.3 – 3.7 | trees with 22,610 leaf vectors, complete | Interval propagation at the nodes, one leaf inequality per leaf | |
| 4.1 – 4.3 | trees with 262 leaves, complete | same | |
| 4.5 – 4.9 | trees with 8,384 leaves, complete | same | |
| 4.10 | trees with 1,022 leaves, complete | same | |
| 5.1 – 5.5, 5.7 | bases and auxiliary arrays, complete | Polynomial matrices of order 57 in three variables, positive definiteness at the nodes of a grid (7,443 for 5.5 and about 45,000 for the nine balls of 5.7), norm bounds | |
| 6.1, 6.2 | 17 certificates, complete | Polynomial identities with rational coefficients: 1,330 polynomials in three variables and up to 1,368 clusters in six variables each | 342 MB |
| 6.3 | boxes, complete | Comparisons of rational numbers | small |

## 3. What is recomputed and not stored

1. **Tables of nodal values** for the family inequality and the leaf inequalities (24 to 96 nodes per axis in Part 2, 96 and 156 in Parts 3 and 4). `push/tail/tables.py`, `boundary.py`, `extra.py` and `continuum/boundary.py` compute them with ball and integer arithmetic. The hashes of the two tables of Part 3 are fixed in
   `continuum/kernel.py`, so these programs expect python-flint 0.8.0.
2. **Minimizers and subdivisions.** The checkers visit all nodes or subdivide adaptively. No list of boxes or active nodes is stored, except for the balls (`fourpoint/tball/base_*.xz`).
3. **Prices at the nodes.** For leaves of kind L and H with a positive entry `cap`, the integer program `continuum/balance.hpp` moves costs between the two faces of an edge in 40 rounds and keeps only the best bound. The program is deterministic, so the prices can be exported from it.
4. **Boxes at the nodes of the trees.** They follow from the root box by the integer rules of `continuum/domain.py`.
5. **Finite enumerations**: automorphisms of the triangulations, the possible contact changes in 3.4, the pairs of weak edges in 2.6.

None of this depends on the processor. Until December 2026 the vectors of step 2.4 did, because a floating-point optimizer produced them anew in every replay. They are now stored.

## 4. Rounded machine numbers

| Where | What | How it is controlled |
|---|---|---|
| Leaves of kind Q in Parts 3 and 4, and all leaves of kind P and T | `coupled/adapt.cpp`, `coupled/interval.hpp` and the kernels derived from them compute with IEEE double precision intervals | Every operation is widened by $(1+\lvert x\rvert)2^{-50}$. Concerns 1,386 leaves up to step 4.3 and 3,743 of the later ones. The smallest margins above $U$ are about $10^{-7}$. A formal proof needs a rational replacement |
| Balls of 5.7, base polynomial | `center_test` in `fourpoint/tball/annulus_*.py` | Rounding allowance, and an independent proof with integers in `fourpoint/tball/base_boxes.py` |
| Square roots in C++ kernels | first guess by `std::sqrt` | corrected by integer comparison |

Everything else is integer, rational or ball arithmetic.

## 5. Formulas

* Family inequality: [advance/stored/README.md](advance/stored/README.md). The program is `advance/middle/verify.cpp`.
* Leaf inequalities: the same formula with boxes and prescribed contact changes in place of the budgets, [continuum/PROOF.md](continuum/PROOF.md) §3. Kind Q has a quadratic form in products and corner angles in addition, [coupled/README.md](coupled/README.md). Kind P uses Legendre degrees up to 11, kind T the balance of forces,
  [bend/FORCE.md](bend/FORCE.md). The C++ sources of these kernels are produced from each other by small patch programs (`continuum/patch.py`, `advance/difficult/patch.py`, `flux/priced.py`, `strict/layout.py`, `bend/build.py`), which the build scripts run.
* Three- and four-point certificates: [push/entry/STATEMENT.md](push/entry/STATEMENT.md) and [fourpoint/PROOF.md](fourpoint/PROOF.md).
* Structural inequalities of Part 1: [prior/README.md](prior/README.md) connects the text with the lines of the programs.

The Lean code for 18 points treats steps of the same kind: a marked pair, crossings and degrees, plane maps, generation of triangulations, Legendre bounds for graphs, subdivision trees, labelled polynomial comparisons, a local comparison, symmetry group and hull. New here are the completion 1.9 with weak edges, the inequality with one
minimum per face (angles, opposite vertices, supporting planes), the four-point clusters, and local balls around configurations that are not stationary.

**Certificates of another shape.** A formal proof may prefer other certificates than the stored ones. The programs that produced them are in the repository: `advance/middle/` and `push/tail/` (vectors of Part 2), the `search` folders of `continuum`, `prune`, `coupled`, `core`, `flux`, `crown59`, `strict` and `bend` (leaf vectors), `extend21/` and `gate/` (arrays for the balls)
and [fourpoint/search/](fourpoint/search/README.md) (four-point certificates, with a setup script). A few of the older ones (`core`, `gate`, `stability`, `spectral`, `push/entry`) start from checkouts of the 15- to 20-point projects, their scripts name the paths.

## 6. Shortcuts

* **The 50 boxes are not needed individually.** Let $\mathcal D$ be the common box of [fourpoint/certificates/envelope.json](fourpoint/certificates/envelope.json). For the last step it is enough to know that a minimizer has a labelling with all products in $\mathcal D$, with the 54 common pairs as contacts and the 150 other fixed pairs as
  noncontacts, with one of the 28 contact words that occur, and with both products at most $.5$ at a crossing. [fourpoint/verify_words.py](fourpoint/verify_words.py) checks this. It even holds for 45 of the 64 conceivable words.
* **Steps 4.5 – 4.9 would become superfluous with a little more of step 4.10.** All 63 refined boxes of step 4.4 lie in $\mathcal D$, and their 33 contact words are among the 45. What is missing is the bound $.5$ at the crossings of eight of the thirteen excluded rows: 3/40, 3/77, 3/123, 3/155, 7/2, 7/17, 7/57, 8/71. The repository proves it only
  for the 50 remaining rows (1,022 leaves).
* Even without this, **five of the thirteen exclusions 4.5 – 4.9 are not needed**: 3/4, 8/22, 8/23, 8/70 and 8/72. Their refined boxes are covered by the cells of 6.2, also without the bound $.5$ at crossings (`python3 -B fourpoint/verify_rows.py others`). They account for 3,824 of the 8,384 leaves.
* The bound 4.10 is used only through "both products are below $.5$".
* 4.3 is used for the lower bounds of the eight contacts and for the start boxes of later trees.
* The cells of 6.2 are statements about all configurations in a box. They need neither the completion nor stationarity.

## 7. Not needed

These parts are correct as far as the replays show, but no step of PROOF.md uses them.

| Folder | Not needed |
|---|---|
| `changes/`, `spectral/` (except `README.md`, `tri.c`), `census/` (except the plantri archive), `hinges/` (except `PROOF.md`, `after.g6`) | earlier stage with 36 graphs |
| `push/` | `batch`, `six`, `speed`, `order`, `diagonal`, `general`, `ten`, most of `one`, `hard`, `core`, `projector`. **Needed** are `tail` (README, `graph.hpp`, tables), `fast` and `force` (README, `verify.cpp`, `price.py`), `structure`, `stationary`, `entry` |
| `continuum/` | `lower.py`, `lower.xz`, `curve.py`, `screen.py`, `regions.py`, `regression.py`, `audit.py` (a second enumeration) |
| `coupled/` | `signed.xz`, `energy.json`, `topology.py`, `skeleton.py`, `entry.py`, `controls.py` |
| `stability/`, `radii/`, `frame/`, `venture/`, `whole/` | everything: entry tests, omission bounds, pivots, the hull theorem for all minimizers |
| `core/` | `forces.py`, `turns.py`, `winding.py`, `entry.py`, `chords.py`, `reflex.py`, `exterior.py`, `controls.py`, `lower.py` with their data |
| `necessary/` | `score.py`, the groups `double`, `four`, `q`, `allq` in `bands.xz` |
| `flux/` | everything except `exclude.py`, `excluded.xz`, `priced.py` |
| `strict/` | force chart, bands, pivots, distance and energy bounds. Needed are `strict.xz`, `maps.xz`, `check.py`, `maps.py`, `layout.py`, `high.py`, `budget.py`, `radial.py` (kernel of 4.10) |
| `crown59/` | `six.*` and the tests at the cutoff 450000 |
| `bend/` | `pole.*`, `labels.py`, `lower.py`, `energy.*`, `resume58.py`, `open58.xz` |
| `gate/`, `extend21/` | everything except `gate/annulus.py`, `gate/transverse.xz`, `extend21/algebra.py`, `anchor.xz` and Sections 1 and 2 of its README, which define the polynomials |
| `bridge/`, `classification/` | the comparison about $Z$ with three measurements, the exchange point and its index. **Needed** are `bridge/saddle.txt`, the distances $.05357$ and $.00251$ between $Z$ and the two copies of $P$ that `bridge/check.py` verifies (step 5.4), and the graph and hull part of `classification/check.py` |
| `fourpoint/search/`, `fourpoint/landscape/` | programs that found the certificates |

Some needed programs load data of these folders when they start. The complete checkout avoids missing files.

## 8. Small corrections to older notes

* structure/PROOF.md calls the inequality $m-3q\ge47$ optional. It is needed: it gives $W+2M\le10$. The replay checks it (`structure/check.sh --aux`).
* push/fast/README.md describes an earlier stage with the bounds $.05$ and $.40$ for nonedges. The programs use the sharper values of step 1.10 ($.02$, $.398$, $.351$, $.325$, $.546$).
* push/structure/PROOF.md §6 uses $\arccos(.546)+\arccos(.7915)>\pi/2$. This is $.546^2+.7915^2=.92458825<1$.
* The checkpoint notes and the notes of the folders were written while the problem was open. Sentences like "global optimality remains open" refer to that time.
