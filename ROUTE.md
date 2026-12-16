# A route to the Thomson problem for 21 charges

## Conclusion

I would use **one geodesic triangulation with a small number of changes to its edges** as the global search variable. I would finish the continuous problem by comparing against **two explicit reference configurations**. The first is a strict local minimum. The second lies near an index-one stationary point where two possible diagonals exchange roles. A global minimizer need not have either symmetry.

There is a rigorous reduction to this search and substantial partial coverage. I have **not** proved that the local minimum is global. The outstanding computation is quite specific. Of 819,829 possible fully triangulated, crossing-free contact graphs, only [36](hinges/after.g6) remain. The cases with missing contacts and with crossings require a further cover. They cannot be inferred from those 36 records.

Here and throughout the sphere is the unit sphere, pairs are unordered,
\[
 t_{ij}=x_i\cdot x_j,\quad f(t)=(2-2t)^{-1/2},\quad
 E(X)=\sum_{i<j}f(t_{ij}),\quad g(X)=(t_{ij})_{i<j}.
\]
Use the Euclidean norm on the 210 entries of \(g\). In particular there is no factor of two from the other half of the Gram matrix. All bounded decimals in the proof denote rational numbers.

## 1. What the previous proofs accomplished

The counts below refer to the independent computer-assisted proofs. Other enumerations in the same repositories have slightly different sizes.

| Feature | [15](https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve) | [16](https://github.com/lukasliehr/Thomson-16-Points/blob/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller/PROOF.md) | [18](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments/PROOF.md) |
|---|---:|---:|---:|
| Product threshold | .20 | .30 | .37 |
| Strict upper bound on distinct products | .701 | .717 | .744 |
| Forbidden band if there is no common contact | [−.36,.555] | [−.15,.50] | [−.18,.60] |
| Contact degrees | 4–6 | 4–6 | 4–6 |
| Crossings | marked four-cliques | excluded | excluded |
| Main graph list | 250,732 | 53,790 | 2,612,771 |
| Candidate graph automorphisms / actual symmetries | 12 / 6 | 24 / 12 | 16 / 16 |

There are four ideas to preserve.

**Only classify low-energy equilibria.** Compactness with an infinite collision cost and one finite trial give a collision-free global minimizer. At it
\[
 G_i=\sum_{j\ne i} f(t_{ij})^3(x_j-t_{ij}x_i)=0.
\]
Consequently one can add configuration-dependent multiples of the forces. For example, take the projections of the forces at a marked pair on the direction of the opposite endpoint. This gives
\[
 (1+t)f(t)+\sum_z\big((v-tu)f'(u)+(u-tv)f'(v)\big)=0,
\]
where \(u,v\) are the two products with the third point. Completing squares in a harmonic expansion on the remaining points turns a forbidden pair or a pair with no common neighbor into a low-dimensional inequality. In this application stationarity is a major source of strength.

**Pay for combinatorics with inequalities that can be reused.** Positive Legendre kernels, sums of squares in the angular harmonics of a tangent plane, and the same forces can be combined with counts of edges, wedges and triangles. The four triple types are determined by the number of contacts. Their multiplicities depend on only three graph statistics. One verified polynomial test can accordingly exclude millions of proposed graphs. The [Cohn–Woo three-point method](https://arxiv.org/abs/1103.0485) explains the source of the positivity. The force, type and incidence corrections in the three repositories are essential for the small gaps here.

**Use labels after the reduction.** With a fixed graph, a positive matrix \(Z_l\) on labels is now useful, because each of 210 pairs can have its own domain. The elementary dual is
\[
 E\ge-\sum_l\mathrm{tr}(Z_l)+
 \sum_{i<j}\min_{t\in I_{ij}}\left(f(t)-2\sum_l (Z_l)_{ij}P_l(t)\right).
\]
Factor the matrices, optimize the factors numerically, round, and check the whole intervals. For the cheaper rank test the key fact is that a Gram matrix is positive semidefinite of rank at most three. After subtracting a quadratic in each product, the cost of a matrix linear functional can be bounded with only its top three positive eigenvalues. The 18-point proof used this to eliminate 2,476,135 records. It did not need millions of independently stored factorizations for that pass.

**Separate localization from identification.** Prove a coarse energy inequality with a quadratic Gram penalty and then a strong local comparison after alignment. Symmetry follows by uniqueness and relabelling. The candidate graph alone does not force the coordinates. For 15 points the [ordinary and ordered candidate trees](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve/TOP.md) account for 6,945,117 leaves, while the [other graphs outside the special list](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve/ENERGY.md) needed 583,051. For 16 the candidate used 96 exterior comparisons. For 18 a single penalized comparison covered the candidate and fourteen deletions. For planning the next proof I would measure the cost of the last difficult neighborhood separately.

## 2. What changes at 21

The [Cambridge data](https://www-wales.ch.cam.ac.uk/~wales/CCD/Thomson/table.html) suggest the symmetry \(C_{2v}\). The proof input here is the independently refined [integer table](data/reference.txt) from the earlier Worldstream study, normalized row by row to give \(P\). The [local proof](local/PROOF.md) constructs a stationary tuple \(X_*\) within aligned distance \(10^{-99}\) of \(P\), and certifies the 100-digit floor of its energy. In particular
\[
 167.64162239927044100739158934228963
 < E(X_*) <
 167.64162239927044100739158934228964 .
\]
The [identification check](classification/README.md) proves the symmetry, with one fixed vertex, six orbits of size two and two of size four. There are 69 pair orbits. The candidate is a simplicial hull with one vertex of degree four, ten of degree five and ten of degree six. It has 57 edges above .4405686564, and all other products are below .3538786142.

The threshold .44 is close to the shortest margin of the candidate. It was chosen for the global structural inequalities. Its position makes the candidate graph particularly vulnerable to changing a single edge. A proof should allow both sides of such a change.

The [exchange calculation](bridge/EXCHANGE.md) proves existence of a distinct stationary tuple with a dihedral group of order eight, at energy between
\(E(P)+.000006275925817213150\) and
\(E(P)+.000006275925817213151\).
The [inertia calculation](classification/README.md) shows that its only negative quotient eigenvalue lies between −.009 and −.008. The local minimum's smallest quotient eigenvalue lies between .0172 and .0174. In particular a proposed argument requiring unique stationarity over the large candidate region would be false. The energy comparison survives this obstacle.

## 3. Global reductions already verified

Use \(U_s=167.64162241\) for structural work and the tighter \(U=167.6416224\) for screening. The integer trial proves \(E(P)<U\). One can restrict all the way to \(E\le E(P)\) at the local step.

**Contact map.** Join pairs at \(t\ge .44\). The [proof and witnesses](structure/PROOF.md) give the following simultaneously.

* Every product is below .7915. A pair with no common contact avoids [.11,.60].
* Every degree is 4 through 7, with \(n_4+n_7\le8\).
* Crossings occur only in empty four-cliques. Delete both diagonals in each and mark the resulting face. The remainder is a simple 3-connected sphere map with all triangles facial.
* For \(q\) marked faces and \(H\) pentagons, the remainder has at least \(\max(50,47+q)\) edges, \(H\le1\), \(H+q\le5\), and all other faces are triangles or quadrilaterals.

One useful extra step here is to charge the four triangles of a crossing to a separate triple class. Their multiplicity is exactly \(4q\). Another is to use the sum of the two smallest eigenvalues on five vertices, evaluated by the additive exterior square, to exclude a five-clique by a small number of rational matrix tests.

**Cap and crowding.** The [two pole calculations](geometry/PROOF.md) give
\[
 \min_{y\in S^2}\max_i y\cdot x_i>.806,\qquad
 \sum_{j\ne i}(t_{ij}-.675)_+<.255\quad(1\le i\le21).
\]
A virtual pole certifies the first, an actual charge the second. These are inequalities on one triple of products, with the angular sum taken over the entire remaining configuration. They are useful independently of the contact count. Nine products of .299 or more in one row are impossible.

**One common cover.** The [completion lemma](cover/COMPLETION.md) is the central geometric step. Each hole is covered by the .806 caps of its own corners. This permits a triangulation with short inserted diagonals even if the hole is nonconvex. The local angle estimates exclude a vertex inside any 3-cycle. Consequently there is a 4-connected geodesic triangulation \(T\) of maximum degree eight. Its edges have products greater than .299272 and its nonedges have products below .583. This construction keeps the contact map. In particular it need not select the convex hull.

In the dual of \(T\) choose at most seven links. They form a matching except for one possible path of length two. An isolated weak link removes the shared edge and creates an ordinary quadrilateral. A marked link keeps the shared contact and adds its opposite pair. A length-two path removes two edges and creates the pentagon. All other contacts are determined. If there are \(d\) chosen links in total, the constraints include \(d+q\le10\) and \(q+H\le5\). In particular every degree-eight vertex needs an incident weak link.

This is why the contact cutoff and the wider triangulation intervals work together. The former gives a sparse list of changes, the latter gives a manageable set of starting graphs with angle identities that survive every change.

## 4. What the computations establish

The [complete exact-contact triangulation census](census/README.md) takes the branch \(d=0\). Subject to the pinned generator, the following are counts of records remaining, without a sampling assumption.

| Step | At most one degree-seven vertex | Two or more |
|---|---:|---:|
| All allowed triangulations | 19,511 | 800,318 |
| Histogram and rank-three tests | 4,030 | 9,978 |
| First labelled comparison | 960 | 191 |
| Refined labelled comparison | 381 | 41 |
| Angular comparisons | 97 | not required separately |
| Adjacent-face comparisons | 36 | 0 |

All 819,793 strict exclusions are checked by integer or interval arithmetic. The two streams differ in their use of pair gaps and in when angle comparisons are attempted. In the final [36 records](hinges/after.g6) the candidate is record 14, zero-based. There are 31 of maximum degree six and five with one seven. No other degree-seven profile can occur in this branch.

The [new face comparison](hinges/PROOF.md) uses two geometric facts. The three angles of every face are explicit functions of three products, and the angles at a vertex sum to \(2\pi\). In the frame of a shared edge the two opposite vertices have opposite normal signs. Linear tests against their sum and difference can be charged to the two faces and a single nonedge chord. This retains three-variable tests, despite using information about four vertices. The method closed 57 of the initial 97 with harmonic orders through six. Four further degree-ten comparisons gave the present list.

All 21,398 records in the separate [sample](spectral/README.md) with missing edges were excluded. The [stress test](changes/README.md) generated much harder cases. Of 1,912 single deletions around the 36 surviving graphs, 1,664 survived the ordinary pair screens. Of 1,891 added diagonals, 898 survived. These tests contain repeated isomorphism types and do not give a population estimate. They explain why I would not expand all changes before testing a triangulation.

## 5. How to finish with a small certificate

### First, develop the last continuous comparisons

The most useful targets are the actual candidate, the 35 other unaltered survivors and the variants immediately next to the candidate. Treat them before committing to a large map run. They test exactly what large-scale screening cannot settle.

The [local comparison](local/PROOF.md) proves that a minimizer entering
\(\|g(Y)-g(P)\|\le.2695\) after labelling must be the candidate. This is over 42 times the earlier .0063 radius. It removes rotations, separates three low-curvature coordinates, uses a quadratic correction in the transverse variables, and bounds the remaining forms by verified matrix contractions. It also compares the two labellings related by the diagonal exchange. A displacement of .10199 suffices independently.

There is a second, wider target. Let \(Z\) be the [central table](bridge/saddle.txt), and define, with zero-based labels,
\[
 A=t_{0,2}-t_{1,5},\quad
 B=t_{7,8}+t_{7,19}-t_{10,20}-t_{11,20},\quad
 C=t_{6,11}+t_{6,19}-t_{8,16}-t_{10,16}.
\]
The explicit involution sends \((A,B,C)\) to \((-A,-C,-B)\). Orient so \(A\le0\), transporting all graph restrictions with the permutation. By the [two-anchor comparison](bridge/README.md), it suffices to force
\[
 |A|\le.135,\quad B^2+C^2\le.0056,\quad
 \begin{cases}
 \|g(Y)-g(Z)\|\le.422&(|A|\le.040),\\
 \|g(Y)-g(P)\|\le.422&(|A|>.040).
 \end{cases}
\]
The central case even has \(E(Y)>E(P)+4\cdot10^{-7}\) under those geometric bounds. This result avoids enumerating dozens of pair-orbit faces in a first attempt. Equations on symmetric orbits must never be imposed on an unknown competitor.

A concrete certificate search is as follows.

1. Choose one or more maps of the labels onto the two tables. In each active domain, bound a first violated measurement, with earlier inequalities kept. A sign of \(A\) or a linear functional of \(B,C\) only changes univariate coefficients in the face comparison. For example an octagon given by \(|B|,|C|\le.068\) and \(|B\pm C|\le.096\) lies inside the required disk, since \(.068^2+.028^2<.0056\). The exterior is covered by finitely many signed linear cuts. Include endpoints in both siblings.
2. On the surviving pieces, subtract \(\lambda\|g-g(X)\|^2\) from the energy for the appropriate reference, with \(\lambda>0\). A verified lower bound of at least \(E(P)-.178\lambda\) forces the distance target since \(.178<.422^2\). For a single separable alternative use the ten special pairs and the weights in [the bridge](bridge/README.md). Penalties and linear cuts can be incorporated before the one-dimensional radial minimizations.
3. For each failure inspect which pair residuals have widely separated near-minimizers. Split at the interior peak between them. Warm-start both children and retain the whole tree. If a node is covered by a reference ball, use the local result in place of further subdivision. If the permutation used for orientation is not a graph automorphism, it moves the domain too.
4. Escalate only the small remaining cells to labelled three-point inequalities with forces. The [degree-six experiment](bridge/pilot/README.md) on a product box of half-width .085 missed by about \(4.49\cdot10^{-5}\). Increasing a single symmetric relaxation is not yet a demonstrated solution. Test cuts along \(A,B,C\) and the two-face inequalities on those cells first.

These are sufficient targets. There is no claim here that every competitor has already been put in them.

### Second, optimize whole families before enumerating changes

The [complete degree tally](geometry/tri.log) gives 1,174, 3,149,774 and 33,205,663 possible completions with maximum degree six, seven and eight. The number of base graphs is far less alarming than the number of placements of seven changes. Avoid taking that product.

For each triangulation use the following order.

1. For a first univariate screen, give the edges \([.299,.792]\). Allow a nonedge to exceed .44 only if it is opposite an edge of two adjacent triangles. Such a nonedge is below .583. Its lower endpoint follows by Cauchy–Schwarz using the number of common **triangulation** neighbors and .299. The .11 gap is a statement about **contacts** and cannot be imposed on an arbitrary triangulation nonedge without further evidence.
2. Use the paired-face dual on the completion, including the 38 angle identities. For each triangle record the minimum when all sides are strong, when one specified side is weak, or when two specified sides are weak. Intersect the boxes for a weak filling with the necessary condition \(G_F-.806^2\mathbf1\mathbf1^T\succeq0\) if using the support construction in the completion lemma. A triangle containing a weak edge is in its hole. This extra condition is not valid for arbitrary contact triangles.
3. Compute costs of making a pair of faces into a hole, marking it as a crossing, or combining a three-face path. The [implemented calculation](cover/matching.py) has 57 weak choices, 57 marked choices and 114 paths. Each uses the indicated faces at most once. The LP accounts for the counts, the exact degree change and the total deviation from degrees five and six. It certifies the resulting lower bound by a vector of integer multipliers. This is a way to verify an entire family without visiting all its members.
4. For a stronger search, optimize these multipliers **together** with the harmonic and angular factors. The pilot optimized the wider domain first. An advantageous formulation adds single uncovered triangles as zero-change choices and requires every face to be used exactly once. Give the opposite nonedges their own ordinary or promoted cost variables, with a promoted state tied to the marked link. The LP dual pays each face once, so the costs are minima of sums of local functions with no repeated subtraction of the base cost. A rational feasible dual and outward lower bounds on those minima suffice. Only mixed boxes with genuinely smaller costs then warrant a split.
5. Where a single family bound fails, branch on a change giving the largest reduction in the worst cost or fixing the most almost-determined degrees. Keep one child for each allowed state. Once enough rows are fixed, return to the much sharper contact inequalities, especially the zero-common gap, the histogram and the rank-three bound. One may discard duplicate complete contact graphs after verifying a permutation on all pairs. A permutation of abstract triangulations alone does not identify a decoration.

There is a useful way to retain some of the zero-neighbor improvement while still working on a whole family. A nonedge with no common triangulation neighbor cannot itself be a promoted pair. To evade the .11 gap it needs a common contact, so at least one incident promoted pair must supply it. For each promotion, at most four such exceptions are possible at each end. The contact degree is at most seven, the opposite end is already one neighbor, and the two corners of the shared edge are two other neighbors already joined to both in the triangulation. Thus there are at most \(8q\) exceptions in total. The [family code](cover/matching.py) includes this linear relaxation. It also checks whether the second edge could occur even after adding every possible opposite pair.

The [family pilot](logs/families.log) closes five of ten selected degree-seven triangulations and fifteen of sixteen in a degree-eight sample, **for every admissible decoration**. These are small tests. In a [complete degree-eight shard](cover/README.md), two cheap pairwise screens closed 24,398 of 32,182 families. The second pass gained 4,917 exclusions simply by restricting which nonedges can be promoted. The unaltered candidate and near-candidate maps are much harder than a random degree-eight triangulation. The evidence supports a full attempt, but cannot yet justify a running-time estimate for the hard tail.

### Third, keep the remaining continuous search low-dimensional

The chord and angle bounds have a direct geometric complement. For every edge \(ij\) and the two opposite vertices \(k,l\), the paired-face frame gives the exact equation
\[
 t_{kl}=AA'+BB'-CC'.
\]
Use this first for interval contraction. It determines 57 possibly repeated opposite-pair entries using only small expressions. Run this in both directions along with the angle sum, crowding and Gram constraints. Branch on a product with incompatible near-minimizers before shrinking all edge intervals at once.

For a complete fallback, a fixed oriented triangulation admits a 39-parameter covering chart. Start with one triangle and place its three vertices from its three products, modulo an orthogonal transformation. Traverse a spanning tree of the face dual. Each time a new vertex is encountered across an edge, use only its two products with the already placed endpoints. The opposite sign of the normal is forced by the embedding. With \(w=x_i\cdot x_j\), \(p=x_j\cdot x_k\), \(q=x_i\cdot x_k\), recover
\[
 x_k=\frac{p+q}{2+2w}(x_i+x_j)+\frac{q-p}{2-2w}(x_i-x_j)
 \ \pm\ \frac{\sqrt{1+2wpq-w^2-p^2-q^2}}{1-w^2}(x_i\times x_j).
\]
There are \(3+2(21-3)=39\) input products. Previously placed vertices never acquire a second free position. The other edges, chords, signs, angles, force equations and nonnegative Hessian tests are constraints. On the full interval cube the determinant is at least .031, by its eight corners, so these reconstruction formulas have no real singularities on the required domains. In interval evaluation use the already computed true edge product when an edge is revisited, intersect its enclosure with the certified domain, and reject inconsistent cycles.

Use a projected force or an interval Newton test to exclude a box whose gradient cannot vanish. At a stationary point a verified negative tangent Hessian direction excludes a global minimum, as at the exchange saddle. Retain the energy lower bounds and the proved local domains as terminal tests. For tighter elimination, select a well-conditioned transverse block of the projected force Jacobian and prove contraction on it for the whole interval of the few remaining coordinates. A numerical inverse is only a preconditioner. The interval residual and derivative tests must hold before eliminating coordinates.

This fallback gives a reason to expect termination if the conjectured uniqueness is true. Away from the open local regions around all labelled copies, compactness below the trial ceiling gives a strictly positive energy separation from the exact candidate. To use that fact for an arbitrarily fine fallback, refine the **upper bound** as well. A fixed rounded ceiling can lie above that separation. Minimize locally to increasing precision with verified rational trials or enclose the isolated critical point by interval Newton. Strict inequalities and the local neighborhoods then cover the compact domain. This is a conditional existence argument for a finite proof. Subdividing 39 unrestricted coordinates globally would be impractical.

## 6. The stopping condition and what I would do next

A completed certificate must establish one implication for every possible minimizer. After a relabelling it enters the .2695 Gram ball, the two-anchor criterion, or another proved local domain. Equivalently, every other branch has an energy lower bound above a verified competitor, violates necessary geometry or stationarity, or has a negative second variation. Then the local result gives the global value and equality case.

I would prioritize three computations in order.

* **Resolve the near-candidate cases first.** Prove the exterior cuts on the candidate and a cover of its nearest single changes. Use both diagonal orientations, with the index-one point as a test the overlap must handle. Work on the other 35 surviving triangulations in the same format. A common inequality that covers altered graphs as well is particularly valuable.
* **Fit the family dual jointly.** Test it on the already identified hard changes, plus complete degree-stratified generator shards. Log the number needing a split, the size of the residual trees, and verification work per surviving family. The coarse test alone is insufficient to predict these costs.
* **Stream the full cover only after these tests.** Store shared tables, integer proof data for exceptional cells, and a short per-case instruction for reproducible cheap proposals. Require replay to reconstruct the whole census and fail on an uncovered record. Replace the dependence on plantri by the independent vertex-split induction of the 18-point proof if a smaller trusted base is needed. A hash can index records, but a permutation on all entries or exact canonical bytes must establish their identity.

The strongest reason for confidence is that the local obstruction and the finite form of the global cover are now explicit and testable. The uncertainty is the cost of the exterior and of difficult families. There is no verified bound on the number of subdivisions yet.
