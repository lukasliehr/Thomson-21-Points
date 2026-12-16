# A one-day target for the 21-point Thomson problem

**Status, 16 December 2026.** The new comparisons make a sub-day search on Worldstream plausible for the bulk of the graph census. The full certificate is still open. In particular, there is no verified bound on the time needed to exclude the exterior of the candidate neighborhood. The two complete low-degree groups give a list of 145 families on which to solve that problem first.

For 21 unit vectors let \(t_{ij}=x_i\cdot x_j\) and \(E=\sum_{i<j}(2-2t_{ij})^{-1/2}\). The [isolated candidate](local/PROOF.md) has energy beginning with **167.64162239927044100739158934228963** and symmetry \(C_{2v}\). Throughout the discrete comparisons a strict lower bound above \(U=167.6416224\) excludes a configuration. The [original study](ROUTE.md) explains the 15-, 16- and 18-point methods, the N21 geometry, the generator and the local obstruction. This note supersedes its counts and time estimates where there is new evidence. [Run instructions](push/README.md) include all new checkers.

## What has been eliminated

There are two separate counting problems. Write \(G\) for the actual threshold graph \(t_{ij}\ge .44\). Write \(T\) for a [completed triangulation](cover/COMPLETION.md). A family fixes only \(T\), so an exclusion has to cover every permitted assignment of weak edges and omitted crossing diagonals. The completion is the one chosen by the proof. Other ways to fill the holes need not satisfy its properties.

| Calculation | Initial | Still open | Meaning |
|---|---:|---:|---|
| [Crossing-free exact triangulations](push/hard/README.md) | 819,829 | **9** | Only the case \(G=T\) |
| [All completions of maximum degree six](push/force/reduced.g6) | 1,174 | **57** | All decorations |
| [All completions with one seven and no eight](push/one/README.md) | 18,337 | **88** | All decorations |
| [Six full generator residues, degrees seven and eight](push/batch/README.md) | 211,452 | **0** | All decorations of these inputs |
| [Separate stress set](push/fast/README.md) | 20,000 | **0** | All decorations of these inputs |

The exact branch is a separate theorem. It cannot be added to family counts. Its remaining indices in [the old list](hinges/after.g6) are 8, 9, 10, 11, 13, 14, 18, 29 and 30. All have maximum degree six and 14 is the candidate. The [27 additional integer witnesses](push/hard/cert.xz) use a cubic redistribution on each common edge and adaptive subdivision of a three-dimensional interpolation grid.

The two complete family groups account for 19,511 completions, with **19,366 excluded**. They overlap the two larger tests on 105 and 66 records respectively, all from the one-seven group. The two larger tests use disjoint plantri residues. Thus 231,281 distinct additional completions have been excluded. Out of the initial 36,356,611 completions, **36,105,819 remain unprocessed** by these family runs, in addition to the 145 open low-degree records. This accounting assumes the plantri 5.8 enumeration and residue partition, as in the earlier [census](census/README.md). See the [stream checks](push/logs/ledger.log), [degree profiles](push/batch/profiles.log) and [full isomorphism checks](push/batch/relabel.log).

## The mathematical changes that mattered

### Treat all decorations together

The completion has 57 edges and 38 faces. Let \(W\) count inserted noncontacts and \(M\) count omitted marked diagonals. Then \(W+M\le7\), \(W+2M\le10\) and \(M\le5\). In place of listing their positions, include the degree changes, these three budgets and the bound on extreme degrees directly in the [labelled harmonic and face comparison](push/fast/README.md). The degree term has an explicit maximum over the four possible contact degrees at each vertex. Arbitrary integer prices give a valid inequality if their signs pass the test. The numerical fit only searches for useful prices.

A new [three-point power bound and angular argument](push/structure/PROOF.md) gives
\[
 \sum_{i<j}\left(\frac{(t_{ij}-.44)_+}{.3515}\right)^{12}\le2.081,
\]
or 1.696 when there is a pentagon. It permits a useful transfer from \(G\) to \(T\). A nonedge of \(T\) with no common triangulation neighbor has product **below .02**, even in the presence of crossings. With one common neighbor the bound is .398, improved to .388 without a pentagon. An omitted marked diagonal is below .5458. The completion has no nonedge with more than four common neighbors. These restrictions apply before any edge choices are fixed.

### Charge the choice of diagonal

For a common edge \(uv\) of two faces with opposite vertices \(x,y\), put
\[
 R_x=(u+v)\cdot x-1-u\cdot v,\qquad
 D_x=\det\operatorname{Gram}(u,v,x).
\]
Two new inequalities are
\[
 \begin{array}{ll}
 R_x/\sqrt{D_x}+R_y/\sqrt{D_y}\le0 & \text{on a weak edge},\\
 R_x+R_y\le0 & \text{on a strong edge with a unique hinge for }xy.
 \end{array}
\]
The first follows from the supporting plane of the hole. The second follows from the larger-product rule in a crossing and Cauchy–Schwarz. Both separate into terms on individual faces. This is why the stronger bound still uses only three-dimensional minimizations. [Derivation, derivative bounds and integer replay](push/tail/README.md) are included.

The practical improvement was large. An earlier longer fit with ten harmonic orders eliminated only [7 of 147](push/general/combined.log) difficult cases. On the 137 still unresolved after a further fit, the weak-diagonal inequality alone eliminated [97](push/diagonal/check137.log). In the final calculation the new fits and a repair to the numerical search eliminate [487 of 559](push/tail/audit.log) difficult inputs. All 487 were replayed with stored integer factors and a scalar implementation.

### Turn a failed bound into forced contacts

At each face retain the seven lower bounds for the possible weak-side patterns. The two copies of a common edge must carry the same bit. Shift an arbitrary integer cost from the weak entries of one face to those of the other. The total on every compatible choice is unchanged. For either state of an edge, add to the current global bound the cost of insisting on that state in **both** incident faces. If the result is positive, that state is impossible.

Iterate these deductions with several vectors of factors, sharing only forced decisions. A graph may be settled even though none of the original unrestricted bounds was positive. The [proof and short certificate](push/force/README.md) eliminate both of the last two shard families. On the harder record, 18 contacts become forced, three separate weak alternatives fail, ten more weak alternatives fail, and a final comparison closes the remaining region. Only 18 vectors, compressed to 49,500 bytes, are needed for both records. The same method removes 13 of the last 70 degree-six cases and 53 of the last 141 one-seven cases.

## How to reach the local theorem

The [new local calculation](push/stationary/README.md) gives two-copy quadratic growth with coefficient .0001 throughout the off-diagonal Gram ball of radius **.4595** about the candidate table \(P\), or within aligned Euclidean distance .17399. The diagonal exchange is serious because there is an [index-one stationary point](bridge/EXCHANGE.md) only about .000006276 higher. A single positive-Hessian neighborhood near the minimum would miss the geometry of this exchange.

Let \(Z\) denote the normalized central exchange table. With the verified global product cap and \(E\le U\), the [uniform labelled certificate](push/entry/README.md) proves
\[
 \|g(Y)-g(Z)\|_\infty\le .12
 \implies \|g(Y)-g(Z)\|_2<.416
 \implies \min_{X=P,\tau P}\|g(Y)-g(X)\|_2<.445878 .
\]
Here \(g\) contains the 210 unordered products. This resolves every admissible change among ten undecided contacts **inside the box**, with no assumed symmetry of \(Y\). Two further anisotropic boxes allow many more undecided pairs. Up to width .13448 one can still prove a combinatorial restriction to 52 compulsory edges and one diagonal per quadrilateral in five quadrilaterals. The 32 choices reduce to [six graph types](push/core/README.md). The larger width alone has no local energy conclusion.

### A small set of common labels for the outstanding 145

All 145 are now identified by full permutations. [The five-template cover](push/core/both.json) uses only records 9, 11, 13, 14 and 30. It assigns 35, 48, 20, 9 and 33 families respectively. Every assignment takes at most **two diagonal flips**. A separate [single-template cover](push/core/single.json) reaches all 145 from record 14 in at most four flips. These are statements about graphs. Metric entry to the local domains remains to be proved.

A useful corollary for sharing comparisons is the following. On a template \(A\) at flip distance at most \(k\), write \(u=|A\setminus G|\), \(v=|G\setminus A|\) for differences of edge sets. Since one flip removes one edge and inserts one edge,
\[
 u\le k+W,\quad v\le k+M,\quad
 u+v\le2k+7,\quad u+2v\le3k+10 .
\]
Thus each of the five templates permits a relaxation with **at most 11 changed contact decisions** in total. With the candidate alone the corresponding number is 15. One can give these constraints nonnegative prices on the labelled pair intervals. They apply in the indicated transported labels, even if an intermediate flip is geometrically impossible. Use the actual completion for all face-dependent tests.

For the next comparison I would start with the [372 prepermuted affine tests](push/core/cuts.xz). The [projection lemma](push/projector/README.md) converts a rational linear inequality on the products into an alignment estimate. Write each sufficient test as \(L_j(t)\le0\), including its constant. On the exterior of every such test one can lower-bound
\[
 E-U-\sum_j\lambda_j L_j(t),\qquad \lambda_j\ge0 .
\]
A strictly positive bound excludes that exterior. This requires only additional linear terms in the radial costs. For a failed comparison, use the seven face minima to force contacts, then split an undecided state and repeat. For the six central types [outside.json](push/core/outside.json) gives another explicit exterior cover by 69 possible signed maximal deviations, with the template indices and the linear inequalities in the [accompanying proof](push/core/README.md). The supplied files describe targets for these comparisons. They do not prove all their lower bounds.

## Worldstream budget

I count **elapsed time for one search with all rigorous acceptance tests**. A separate complete second execution would have to be budgeted separately. The stored difficult-case certificates permit a much cheaper inequality replay. All builds for these measurements ran on Worldstream. The machine has 32 physical cores and 64 hardware threads. Effective cores here mean the measured ratio of CPU seconds in the two kernels to wall seconds. Other jobs on the machine affect this ratio substantially.

The same 140,381 families were tested with 20 workers. All three trials ended with the same 135 stage-three records. The shorter first fit was only used as an extra opportunity to certify a strict inequality. Failed proposals went to the longer fit.

| Schedule | Measured wall seconds | Fit and check CPU seconds | Projected first three passes |
|---|---:|---:|---:|
| [Original](push/batch/bench20.log) | 248.482 | 2,490.39 | 17.87 h |
| [Short fit first, busy host](push/speed/bench20v2.log) | 285.781 | 1,715.54 | 20.55 h |
| [Same short fit, lighter load](push/speed/retimed_shell.log) | 122.541 | 1,647.97 | 8.81 h |

The first change saves [31.11% of CPU work](push/speed/summary.log) on these inputs. Use the higher of the two short-fit CPU costs for planning. For the other 36,337,100 completions, this estimates 123.35 CPU-hours. A direct adaptive comparison on the remaining stream adds about 8.12 CPU-hours. This uses the measured [0.9053 CPU seconds per attempt](push/order/direct.log) and the separate degree-stratum frequencies of 171/17,517 and 10/193,830 at stage three. Total **about 131.5 CPU-hours**, before the smaller groups, generator audits, exceptional family searches and exterior comparisons. At the two actual measured rates the corresponding bulk projections are **9.42 and 21.90 hours**.

Ten out of 17,517 families in the degree-seven bulk sample survived that single adaptive comparison. Zero out of 193,830 in the degree-eight sample survived. Direct expansion predicts about 1,788 hard cases. This is a planning number. There was extreme clustering, with 97 of 181 third-pass survivors in just one shard. The six shards had 105 one-seven records, none surviving the third pass, whereas the separate complete one-seven calculation left 2,650 of 18,337 at that stage. This is why the latter was actually run. An unobserved degree-eight exception remains possible.

Here is one explicit stress budget from [forecast.py](push/speed/forecast.py). Reserve two wall hours for the structural proofs, the small groups, setup and audits. Allow three times the projected late-case count, at 60 CPU seconds each. Charge the rest to the 145 low-degree families. The 60 seconds is a target, not a measured upper bound. These figures assume parallel scheduling, and would shrink if the late-case or setup costs are higher.

| Sustained effective cores | Bulk hours | CPU seconds available per low-degree family |
|---|---:|---:|
| 6 | 21.91 | Insufficient for the stress budget |
| 10 | 13.15 | Insufficient for the stress budget |
| 13.45 | 9.78 | 1,862 |
| 16 | 8.22 | 3,256 |
| 20 | 6.57 | 5,441 |
| 24 | 5.48 | 7,626 |

I would target **at least 16 effective cores** for this schedule. The [measured low-degree search](push/one/README.md) and [full timing model](push/speed/forecast.log) make that a realistic resource target given sufficient machine availability. The cost of the exterior comparisons is still unknown. No confidence level for a full one-day proof follows from the sample.

## Recommended order to finish

1. **Close the central exterior first.** Start on the 69 signed maxima, keeping the five diagonal choices as a short list of compatible templates. Add the P and Z affine tests simultaneously. Use the nonuniform boxes whenever they apply. In this part a proof of entry is often enough, since a strict energy exclusion on a domain containing the candidate is impossible. Keep the degree-eight central class in this calculation.
2. **Finish the 145-record list with shared labels.** Try the one or two flip groups, transferring the harmonic factors and keeping face-dependent signs correct. Apply the saved price-free cuts. For a numbered center use the signed restrictions in its own local proof as extra conditions. Split where a face bound makes the wrong bit expensive, retain successful vectors, and learn a contact from a closed weak child. Cost this phase independently of the general sample. If a substantial fraction exhausts its time allowance, a stronger local comparison is needed before claiming one-day feasibility.
3. **Stream the higher-degree population.** The [partitioned runner](push/runner.sh) selects exactly the other 36,337,100 records and checks the raw generator totals. Its [later stages](push/stage.sh) can resume and recheck saved factors. They are calibrated on actual survivor files. Each remaining record must enter a local test or have a complete exclusion. If a graph reappears under different labels, check the permutation on every pair.
4. **Final acceptance.** Replay all structural premises, regenerate each covered population, check every strict bound or explicit permutation, and verify that the sole allowed equality outcome is the local theorem at a relabelled orthogonal copy of the isolated minimum. A final audit must reject any unaccounted record. The current programs intentionally expose the remaining records.

The full higher-degree sweep has not been launched. The new data establish the graph reductions and the stated local implications. They leave the global equality theorem and the complete time target unproved.
