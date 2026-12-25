# Two exterior tests for the Thomson problem at 21

**16 December 2026. Global optimality remains open.** Subject to the [63-representative theorem](../joint/README.md), the exterior of the established local uniqueness regions is covered by **two representative product events**. There is a common system of **35 scalar equations in 35 contact products**. All 63 exact contact representatives are still in the list. The reduction concerns their continuous domains.

For a tuple \(Y\) of 21 unit vectors let \(t_{ij}=Y_i\cdot Y_j\),
\(E(Y)=\sum_{i<j}(2-2t_{ij})^{-1/2}\) and \(U=167.6416224\).
Use \(P\) for the normalized [trial](../local/reference.txt) and \(Z\) for the normalized [exchange table](../bridge/saddle.txt). We seek uniqueness of the [isolated stationary solution](../local/PROOF.md) \(X_*\) up to permutation and orthogonal transformations. Let \(s_{ij}=Z_i\cdot Z_j\), \(C=\{ij:s_{ij}>.55\}\), and
\(\delta^2=\sum_{i<j}(t_{ij}-s_{ij})^2\).
Use the labels in [joint/chart.json](../joint/chart.json), starting at zero. The earlier theorem makes the 52 edges of \(C\) simultaneous uncrossed contacts.

[Force balance and 35 inputs](FORCES.md) · [Geometry and hull proof](GEOMETRY.md) · [Two events](exterior.json) · [Signed bounds](energy.json) · [Short replay](tiny-test.log) · [Extended replay](checked.log) · [Handoff](../HANDOFF.md)

## 1. The short proof

Use these two orbits of spokes, each of size eight, under the eight checked permutations of \(C\).

| Orbit | Pairs |
|---|---|
| \(B\) | 8–14, 8–15, 10–12, 10–15, 11–12, 11–13, 13–19, 14–19 |
| \(A\) | 3–12, 3–13, 4–12, 4–15, 9–13, 9–14, 14–18, 15–18 |

For the first test alone, impose \(t_f\ge .629\) on \(B\) and \(t_f\ge .658\) on \(A\). All other product intervals are the [previous invariant envelope](../joint/events.json). A [single degree-eight certificate](short8.xz) proves
\[
  E-.008\sum_{i<j}(t_{ij}-c_{ij})^2
       >167.640167347942787504,\qquad
       |c_{ij}-s_{ij}|<10^{-9}.
\]
Thus \(E\le U\) implies \(\delta<.427\). This is within the [earlier .43035 test](../push/stationary/README.md). A global minimizer satisfying these floors is congruent to \(X_*\).

By contraposition a noncongruent global minimizer must violate at least one of the 16 floors. Choose the most negative difference \(t_f-M_f\), with \(M_f=.629\) or .658. Relabel this edge to 8–14 or 3–12. Then \(t_e<M_e\) and \(t_f-t_e\ge M_f-M_e\) for every \(f\) in the two orbits. Relabelling preserves the envelope and both sets of thresholds. There is no assumption of symmetry of the minimizing tuple.

**This short route uses no additional energy subdivision.** It only needs [entry.py](entry.py) in `--short` mode and the earlier inputs. Run `bash core/replay.sh short` from the repository root. The compressed certificate contains 1,209,036 bytes. Checking it took about 9 seconds on Worldstream. The exact feasibility tests on all 210 pairs and 1,330 triples are made after expanding the orbit data. No result from Sections 2–5 below is required for this route.

### Removing four continuous variables

The [analytic reduction](FORCES.md) needs only the earlier 63-row result. Seventeen oriented contact triangles reconstruct 19 points from [35 products](force35.json). At vertices 0 and 6 invert the tangential force due to points 5 and 17 respectively. Each missing point then depends on the other with a Lipschitz constant below .80. The contraction recovers both simultaneously. The other stationarity equations reduce to 35 scalar torque tests by rotational invariance. Both representative products and 12 of the other 14 constrained spokes are read directly from the 35 inputs.

The [angular transport proof](FORCES.md#4-checking-the-other-two-spokes) also shows that if the 35 input products are all within .00046 of the exchange table, the 16 short floors follow. With the stronger theorem below the corresponding width is .00107. The force and transport checkers use no new energy subdivision.

The [six-sector argument](WINDING.md) forces a second change close to the distinguished edge. Put \(h=.075(s_e-t_e)\) on branch 0 and \(h=.057(s_e-t_e)\) on branch 1. Some other spoke at the same center must exceed its reference product by more than \(h\), or some side of that center's six-cycle must fall below its reference product by more than \(h\). This applies on both the short and the stronger routes.

## 2. A smaller exterior

The stronger route combines two independent stopping tests.

* [The outer-edge comparisons](GEOMETRY.md#1-the-28-edges-away-from-the-four-centers) give lower bounds .545, .537, .540, .521 and .501 on the five other edge orbits. They are necessary on all 63 rows. With these bounds it suffices to impose \(M_B=.619\) and \(M_A=.648\) on the same 16 spokes. In fact [a second certificate](final8.xz) gives
\[
 E-.0068\sum_{i<j}(t_{ij}-c_{ij})^2
   >167.638817556063402055,\qquad |c_{ij}-s_{ij}|<10^{-9}.
\]
At the ceiling this yields \(\delta<.643\). The [enlarged annular proof](../gate/README.md) suffices up to .6462.
* The [independent 24-spoke result](../gate/README.md#one-sided-entry-and-exterior) gives simultaneous lower bounds \(L_f\) sufficient for entry. They are .611 on \(B\), .643 on \(A\), .559 on the four images of 0–15 and .624 on the four images of 6–15. The last two sets are denoted by \(D\). The set \(D\) is disjoint from \(A\cup B\).

For a counterexample to global uniqueness, set \(w_f=M_f-L_f\) on \(A\cup B\). Choose \(e\) attaining
\[
   \theta=\max_{f\in A\cup B}\frac{M_f-t_f}{w_f}.
\]
We have \(\theta>0\). Transport the entire tuple by an automorphism of \(C\) to put \(e\) at the representative of its orbit. Every other selected spoke satisfies
\[
      t_f\ \ge\ M_f+\frac{w_f}{w_e}(t_e-M_e).
\]
In particular \(e\) is a smallest product of its own orbit. The two branches and the bounds on the other orbit are as follows.

| Branch | Edge \(e\) | Product range | Simultaneous lower bound on every member of the other orbit |
|---|---|---|---|
| 0 | 8–14 | \([.44,.619)\) | \(.648+\tfrac58(t_e-.619)\) on \(A\) |
| 1 | 3–12 | \([.44,.648)\) | \(.619+\tfrac85(t_e-.648)\) on \(B\) |

In branch 0 the eight \(A\) products are therefore at least **.536125**. In either branch, if \(t_e\ge L_e\), then \(\theta\le1\) and all of \(A\cup B\) meet their weaker floors \(L_f\). Consequently in this near band **some member of \(D\) must violate its floor**. Equality at the lower end of that band belongs to it. Ties in the maximum are harmless.

The [annulus and rigidity estimates](../gate/README.md) impose further simultaneous conditions on a noncongruent global minimizer. Its aligned distance from \(Z\) exceeds .24499, \(\delta>.6462\), the Z projector score exceeds .04720, and \(\sum_{f\in C}(t_f-s_f)^2>.01440\). Each applies with any fixed labelling. The [diagonal estimates](../necessary/README.md) imply that at a crossing the larger product is below .550 and the smaller below .495. In the main labels at most one \(A\) product is below .470, at most one of the four products from 17 to \(8,10,11,19\) is at least .620, and at least one product on the four-cycle \(6,7,16,20\) is below .565. The optional switch score requires its own compatible choice of labels.

### Why the certificates prove these implications

[entry.py](entry.py) checks the coefficient of every rational square and the accuracy of all centers with Arb. It checks the required interval inclusions, group action and agreement of the two eight-element orbits with the earlier labels. The rational [three-point verifier](../push/entry/check16.py) checks the full harmonic, tangent, triple and pair inequalities by the [polynomial argument](../push/entry/README.md). The fitted matrix factors are only witnesses. A decoded bound \(B_0\) with coefficient \(\lambda>0\) gives
\[
 \delta \le \sqrt{(U-B_0)/\lambda}+\sqrt{210}\,10^{-9}.
\]
The verifier reserves \(2\cdot10^{-8}\) in each stated radius for the center errors. The degree-eight inequalities use Legendre orders through 12 on the short route and 16 on the stronger one. The [compression script](search/compact.py) removes small columns and rounds retained factors before the exact replay. The numerical fit and any late stopping of its factorization have no mathematical role.

## 3. Geometry independent of the two branch choices

See [the full geometric proof](GEOMETRY.md). Every corner of the five quadrilaterals of \(C\) has angle below \(\pi-.01\). Both diagonals of each have product in \([0,.741)\). All 32 geometrical diagonal choices are valid, so either branch can be studied in the same fixed reference triangulation. The oriented scalar triple products are above .0037. Only the original selected completion carries the old additional supporting and contact-order hypotheses.

The 28 edges not incident to the four centers are edges of the actual convex hull. They partition the sphere into four triangles, five quadrilaterals and four hexagons with one center in each. In a projected triangulation of the hull a missing spoke has product below .4712. It must be replaced by the unique chord of its two neighboring rim vertices, with product strictly between .3811 and .44. At most two nonconsecutive spokes can be missing at any center.

These results use 106 outer-edge comparisons, 124 diagonal comparisons and 47 angle comparisons. The hull argument uses a separate integer check on three scalar variables. The [crossing, switch and counting tests](../necessary/README.md) use 73 further comparisons, including the sharper caps and conditional multiplicities.

## 4. What is left for a computer-assisted proof

[exterior.py](exterior.py) computes the two boxes and inequalities in [exterior.json](exterior.json). For each branch the 63 original representatives and eight permutations give 504 transported rows. In this fixed order there are 424 different pairs of selected triangulation and contact graph, or 127 different contact strings on the ten diagonals. Equal strings can still carry different intervals and different hypotheses on their original triangulations.

For search at stationary points use the [35-input system](FORCES.md). For comparisons that require freely varying configurations there is a separate common list of **39 input products, all in \(C\)**. A sequence of 18 triangles in \(C\) reaches the 20 points other than 17. The last two products 6–17 and 7–17 give point 17 on the already reconstructed base 6–7. Strict convexity supplies the orientation of this last triangle even when its base is absent from the original \(T\). The [positive-root formula](../joint/README.md#reconstruction-and-intervals) then recovers every unit vector up to a common orthogonal transformation. The checker recovers the 210 products of the three reference tables to within \(10^{-95}\). The older radius tests on other lists of 39 products do not transfer automatically.

The coordinatewise envelopes relax the simultaneous conditions. All 504 projections remain nonempty in both branches, even with separate near and far cuts. [The controls](tests.log) also check the strict boundary convention and the two positive centers. The two remaining exclusions have **not** been proved. A proof on each enlarged event would suffice. Alternatively keep the transported disjunction, or prove local entry by some other condition on each residual region.

## 5. Optional quantitative improvement

The global energy interval is now
\[
       \boxed{167.6300139608<E_{\min}<167.641622399270442.}
\]
The upper endpoint is the [earlier evaluated trial](../advance/competitor.log). The lower endpoint raises [the previous bound](../joint/README.md) by .0019913885 and shortens the gap by about 14.6%. This calculation is independent of the two sufficient 16-spoke tests. It uses only conditions necessary at a global minimum, including the candidate.

[states.py](states.py) starts from the 63 domains with their individual lower and upper improvements, intersects the sharper individual conditions from [bands.py](../necessary/bands.py), and maps all 210 slots into the **original record**. The optional score choice and the simultaneous counts are not used in this step. The [previous signed trees](../coupled/signed.xz) are traversed with their original split rule and boxes. At a terminal intersect the resulting box with the improved necessary conditions for that original assignment. This order matters. When a split uses a permutation preserving the old box, every contact decision is preserved. The relabelled minimizer again satisfies all the universal root conditions for that assignment. Applying them at a leaf therefore loses no admissible tuple.

[lower.py](lower.py) verifies the 3,548 original leaf positions and substitutes [1,047 new witnesses or subtrees](delta.xz). The resulting 3,755 comparisons use 2,710 grid, 52 fine, 148 adaptive and 845 angular leaves. The [signed comparison proof](../coupled/README.md) gives a rational lower bound on \(E-U\) at each leaf, even when negative. Taking the least and rounding strictly downward gives the global claim by existence and coverage of a minimizer.

| Case | Representatives | Comparisons | Strict lower endpoint | Weakest original index |
|---|---:|---:|---:|---:|
| 3 | 27 | 1,745 | 167.6300228747 | 10 |
| 7 | 12 | 345 | 167.6300205632 | 8 |
| 8 | 24 | 1,665 | 167.6300139608 | 27 |

[energy.json](energy.json) gives `[case,index,strict_lower,original_path,comparisons]`. If a replacement is itself a tree, `original_path` leads to its root. The weakest bound is not an estimate of the energy of an actual stationary configuration.

## Replay

From the repository root on Worldstream, `WORKERS=14 bash core/replay.sh extension` assumes the verified 63-row checkpoint with its two compiled kernels, adaptive comparison library, tables and earlier local results. The [full extension replay](checked.log) covers the 35-variable reduction, the local extension, the geometry and the quantitative bound in a fresh copy. The [last replay](final35.log) repeats the stages after the local tests and includes the supplemental winding calculation. The short and stronger routes can be replayed independently. The [handoff](../HANDOFF.md) gives all modes including table reconstruction and the older census. Proof inputs are listed in [CORE.sha256](../CORE.sha256) and [the gate manifest](../gate/checksums.sha256). Independent review of the geometry, enumeration and numerical checkers remains necessary.
