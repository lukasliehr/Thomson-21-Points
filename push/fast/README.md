# A fast comparison on completed triangulations

Each record here is a **family**. An accepted record excludes every decoration of the corresponding completion. There is no branch on the location of deleted contacts or promoted crossing diagonals.

## Measured coverage

Two stress sets contain 10,000 triangulations each. I used nine of the 1,000 residue classes of plantri 5.8, pooled their 324,912 records, shuffled with NumPy's seed 20261216 and retained the first 10,000 in each maximum-degree stratum. [generate.sh](generate.sh) and [split.py](split.py) reproduce this selection. The [counts](logs/gen.log) are from this run. No extrapolation of counts constitutes coverage.

| Check | Remaining, max degree 7 | CPU ms per attempted record | Remaining, max degree 8 | CPU ms per attempted record |
|---|---:|---:|---:|---:|
| Initial | 10,000 | | 10,000 | |
| [First fit](logs/pass7.log), [24 face nodes per axis](logs/pass8.log) | 1,688 | 16.16 | 181 | 15.32 |
| [Second fit](logs/pass2-7.log), [36 nodes](logs/pass2-8.log) | 123 | 55.02 | 3 | 57.24 |
| [Third fit](logs/pass3-7.log), [66 nodes](logs/pass3-8.log) | 40 | 207.18 | 2 | 200.99 |
| [Further fit on the combined 42](logs/last-b.log), 96 nodes | 29 | 607.99 | 0 | 607.99 |
| [Tighter structural bounds](logs/enhanced/sharp.log), 96 nodes | **28** | 574.11 | 0 | |

**Later result.** The stored [diagonal witnesses](../tail/README.md) now exclude all 42 stage-three survivors in these two stress sets. The figures below document the earlier comparison.
The final [28 graph6 records](final28.g6) still need a comparison. The [sample archive](sample.tar.xz) retains the earlier lists. The first three stages take roughly 28.0 and 16.4 CPU ms per original record respectively. With 3,149,774 and 33,205,663 records and the same mean costs this would be about 176 CPU hours or 8.8 hours on 20 dedicated cores. This omits the generator, the cost of the last cases, unrelated work on the host and a separate independent replay. The 20,000 inputs do not include the 1,174 completions of maximum degree six.

## Assumptions of the first four stages

Use the [completion theorem](../../cover/COMPLETION.md), [structural proof](../../structure/PROOF.md) including the optional third marked witness, and the [additional structural checks](../structure/check.sh). In particular all 38 triangles are the small faces of a geodesic triangulation. We use $U=167.6416224$ for the unordered Coulomb energy and $b=.792$ as a weak upper bound on distinct products.

* Edges of the triangulation have products in $[.299,.792]$. The weak part ends at $.44$. The marked retained diagonal counts as strong.
* With $c$ common triangulation neighbors, a nonedge has lower endpoint $2c(.299)^2/(1+(c-1)b)-1$ by Cauchy–Schwarz. This includes $-1$ for $c=0$. The upper endpoint is $.05$ when $c=0$ and $.40$ when $c=1$. The more recent $.02$ and $.398$ bounds imply these. The ordinary upper endpoint is $.44$ for $c\ge2$. Only the opposite pair of some edge may be promoted, in which case we allow $[.44,.583]$ as well. If a pair is opposite several edges, count its promotion only once.
* Let $W$ count weak edges and $M$ count promoted pairs. Then $W+M\le7$, $W+2M\le10$ and $M\le5$. The true degree $d_i$ is the completed degree $D_i$ minus incident weak edges plus incident promoted pairs. Each $d_i$ is in $[4,7]$, with $\#\{i:d_i\in\{4,7\}\}\le8$.
* A face has at most two weak sides. A face with a weak side is in a hole. Its $3\times3$ Gram matrix minus $.806^2\mathbf1\mathbf1^T$ is positive semidefinite because the three unit vectors have equal product above $.806$ with a supporting direction. The test only uses the nonnegative determinant of this shifted matrix.

The **final optional stage** uses $.02$ for $c=0$ and $.546$ for possibly promoted nonedges. A pair with one, two or at least three isolated common neighbors has respective upper bounds $.398,.351,.325$. When a pair is opposite no edge, all its common neighbors are isolated. Indeed an edge between two common neighbors has exactly those two endpoints of the nonedge as its opposite pair. In case an opposite pair also has an isolated common neighbor, use its weaker single-neighbor lower endpoint and upper bound $.398$. See [enhanced.py](enhanced.py), [the angle test](../structure/angle_bound.py) and [the diagonal test](../structure/marks.py).

## Mathematical comparison

Use the [adjacent-face comparison](../../hinges/PROOF.md) with Legendre degrees one through six and ranks $9,3,4,3,2,4$. The whole comparison may be scaled by an arbitrary positive $\kappa$. Thus the left side is $\kappa(E-U)$, and the potential in each pair term is $\kappa f$. The squared-factor terms and face multipliers are already in the corresponding units. This allows rescaling large proposals without losing their direction.

[graph.hpp](graph.hpp) orders triangles and edges lexicographically, checks two incident triangles per edge, orients sides by increasing endpoint and records the opposite pairs. A triangle receives half the radial term for each edge. It receives each corner angle times a freely signed vertex weight, and the total test subtracts $2\pi$ times every vertex weight. The transverse signs follow the order $+,-,+$ in the three cyclic opposite-corner frames. Charges from different hinges sharing an opposite pair are added. Across the two faces on an edge the first fit redistributes opposite signed multiples of $t-.65$. Later fits also redistribute
$$
 \mathbf1_{\rm weak}(a_e+b_e(t-.44))
$$
for free signed weights. This is affine on each interval and cancels across the edge. The verifier retains distinct copies of the endpoint $.44$ with the two possible charges.

To the resulting lower estimate add the following nonpositive expression with $a,b_1,b_2,z\ge0$ and free $p_i$.
$$
 a(W+2M-10)+b_1(W+M-7)+b_2(M-5)
 +\sum_i p_i d_i -8z-
 \sum_i\max_{4\le d\le7,\ d\in\mathbb Z}
       (p_i d-z\mathbf1_{d=4\text{ or }7}).
$$
The maximum equals $(6\text{ if }p_i\ge0\text{ else }5)p_i+\max(0,|p_i|-z)$. Substitution of the degree update leaves a constant and a single charge per weak edge or promoted pair. From this point on the pair costs and face costs can all be minimized separately. No guessed active set, status assignment or linear programming tolerance enters the bound.

The solver [optimize.cpp](optimize.cpp) periodically finds the low nodes of each sampled face, working between refreshes with a small active set. The expensive late fit uses $u=x\lVert x\rVert$ in each hinge vector so that its norm is just $\lVert x\rVert^2$. Both are proposals only. The [integer acceptance test](verify.cpp) rounds the actual vector and upper bounds its norm by an integer square root.

## Directed interpolation on weak faces

The numerical grid used to fit the weights is irrelevant to acceptance. [tables.py](tables.py) uses fresh 96-bit Arb values of the potentials, Legendre polynomials, angles, frame components and chords. Each nodal value is enclosed within two units of $2^{-28}$. The one-dimensional and tensor interpolation errors follow the [angle proof](../../spectral/README.md) and [hinge derivatives](../../hinges/PROOF.md). For an interval of width $s$ the lower interpolation loss is at most $s^2\max(0,\sup g'')/8$. The second-derivative enclosures for a radial term use the two neighboring intervals, the sign of the coefficient and $|P_j'''|\le P_j'''(1)$. For the geometry terms we use the maximum absolute derivative bound over the incident cells, locally bounded using the cell's smallest corner determinant and its product extremes. The determinant is concave in each separate variable. Both copies of $.44$ are kept, with separate grid spacings. Each trilinear loss is the sum of the three coordinate losses. A weak face with negative upper bound on the shifted determinant, or with all three sides weak, can be skipped.

There is a useful further constraint on the interpolation coefficients. Put $r=1-.806^2$, $x_j=t_j-.806^2$ and
$$
 D(x)=r^3+2x_1x_2x_3-r\sum x_j^2.
$$
Write $I$ for trilinear interpolation on a weak cell with sides $[l_j,u_j]$ and widths $s_j$. The following identity is exact.
$$
 I D(x) = D(x)-r\sum_j(x_j-l_j)(u_j-x_j).
$$
Hence on a feasible point the trilinear weights satisfy $\sum_a w_a d_a\ge0$, with $d_a=D(a)+r\sum_j s_j^2/4$ at corner $a$. The correction is constant across all cells adjoining a node of a given weak/strong assignment.

Minimizing lower corner values over the unit simplex with this one extra inequality requires only nonnegative-$d$ vertices and points on segments joining a negative-$d$ vertex to a positive one. Indeed at an extreme point at most two weights are nonzero. [boundary.py](boundary.py) lists the necessary neighboring pairs using Python integers. At a crossing from $d_i<0$ to $d_j>0$, the fraction is $-d_i/(d_j-d_i)$. A nondecreasing score on this segment is bounded below by rounding that fraction and the scaled difference down. A decreasing score already has its lower endpoint among the retained good vertices. This eliminates the leading error from weak infeasible corners while retaining three-variable tests.

The [C++ comparison](verify.cpp) uses units $2^{-24}$ for coefficients and $2^{-52}$ for the combined node values. Each coefficient of a Legendre polynomial is rounded down by less than $2^{-24}$ and charged that amount using $|P_j|\le1$. Norm penalties use a ceiling and the chord is nonnegative. Before evaluation the sum of absolute radial coefficients is bounded by 24, each table entry by 4, and each edge value by 16. The radial value and its derivative correction use separate dot products. The angle and three frame coefficients for each corner have absolute sum at most 7. Both the nodal and error parts of the face dot product therefore have magnitude at most 84. Each of the three edge terms, including shifts, has magnitude below 13. All face sums and differences fit signed 64 bits. The crossing test shifts the difference right by 16 before multiplying by the fraction's numerator. Overall sums and the trial comparison use signed 128 bits. Positive acceptance requires a strictly positive integer lower bound. If a proposed weight is outside the range it simply fails.

## Reproduction on Worldstream

From a scratch copy of this folder with the same repository layout, use GCC with C++20, NumPy and python-flint. [prepare.sh](prepare.sh) verifies the generator archive digest and builds the generator, two numerical kernels and two integer checkers independently. It creates all tables for stages 1 through 3. Numerical optimization is compiled separately from the acceptance test. First run the sample.

~~~sh
WORKERS=8 bash replay.sh
~~~

This extracts the supplied [sample](sample.tar.xz), checks the intermediate files byte for byte, audits transitions and performs both late fits. To reconstruct the sample inputs directly, run [generate.sh](generate.sh) and then [split.py](split.py) in a second copy, and compare the two `ten*.g6` files. The [production timing log](logs/production-sample.log) records the first three stages in the restartable runner. A different toolchain can propose different factors. All accepted bounds must still pass the integer test. The sample comparison stops on any difference of the open lists.

### Running separate jobs

The following is a production command for **one** plantri residue after preparation, using the environment at `$HOME/N16/env/py`. The current evidence is from the sample. The full 1,000-residue run has not been started here.

~~~sh
export PATH="$HOME/N16/env/py/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B mass.py --output jobs --workers 8 --start 41 --stop 42
python3 -B aggregate.py --output jobs --start 41 --stop 42
~~~

Use half-open `--start`, `--stop` ranges with optional `--stride` to partition jobs. With `--start 0 --stop 1000` this covers all residues. Default `--min-degree 7` is a cutoff on the **maximum** degree, reserving the 1,174 smaller triangulations for separate treatment. The selection can be changed to 6 or 8 using a fresh output directory. The runner processes all stages in sequence, or one can use `--stage 1`, then `--stage 2` and `--stage 3` on completed earlier outputs.

Each job uses a shard lock and atomic JSON checkpoints. Running the same command again trusts completed checkpoints and regenerates missing ones. The key binds the source, generator, tables and chunking. Stage files named `1.g6`, `2.g6`, `3.g6` contain successive survivors. [aggregate.py](aggregate.py) checks generator digests, counts, subsequences, and all transitions. A complete audit requires the three generator totals to match the census. This is bookkeeping. To recompute every comparison, append `--verify` to the original [mass.py](mass.py) command after preparing fresh tables. The verification run requires identical survivor bytes for every chunk. For a saved graph6 list use `--source input.g6` instead of a residue range and a new output directory.

Stage 3 survivors may be passed to the later comparisons in [more_checks.sh](more_checks.sh). That script contains sample-specific comparisons and file names. Its 96-node fit costs more per remaining record and is omitted from the first three production stages.

## Independent generator-path test

The [complete residue 742/1000](logs/shard742.log) used none of the nine sampling shards. Its 36,739 records of maximum degree seven or eight reduced to 1,163, then 95, then [35 survivors](shard742-left.g6). The third pass left 33 of the 3,615 degree-seven records and 2 of the 33,124 degree-eight records. The three stages used 676.36 CPU seconds in total, or 18.41 ms per original record. Wall time with eight workers sharing a busy host was 184.20 seconds for the three stages. These figures exclude the separate audit.

~~~sh
python3 -B mass.py --output shard-test --workers 8 --start 742 --stop 743 --chunk 128
python3 -B aggregate.py --output shard-test --start 742 --stop 743 --chunk 128
cmp shard-test/open-0742-0743.g6 shard742-left.g6
~~~

[A clean build](logs/setup.log) also passed the [cold start, checkpoint reuse and forced verification test](logs/cold.log) on 170 records, including the 42 sample survivors of stage 3. The [later fits](logs/extension.log) reproduced the final 28. The [sample audit](logs/audit.log) checks both 10,000-record streams. No counts from these reproducibility checks are added to the sample or independent residue.
