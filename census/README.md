# The crossing-free triangulation branch

Suppose the exact .44 contact graph of a global minimizer has no crossing
and every face is triangular. The [structural proof](../structure/PROOF.md)
gives degrees 4 through 7, no separating triangle and \(n_4+n_7\le8\).
The link rerouting argument in [the geometry proof](../geometry/PROOF.md)
then gives 4-connectivity. We can retain mirror images as a single case
because the conclusion allows all orthogonal maps.

We exhaust this **graph list** and reduce its energy comparisons to 36 open
records. The coverage depends on the correctness of
[plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) and its residue
partition. The 5.8 archive is included unmodified, with its license. Its
SHA-256 is `e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8`.
No external graph file must be downloaded.

| Number of sevens | 0 | 1 | 2 | 3 | 4 | 5 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| Input graphs | 1,174 | 18,337 | 129,675 | 403,848 | 256,259 | 10,536 | 819,829 |
| Open after all checks | 31 | 5 | 0 | 0 | 0 | 0 | 36 |

The two input streams use different optimization schedules. The degree
identity is \(2n_4+n_5-n_7=12\). With at most one seven the condition
\(n_4+n_7\le8\) is automatic.

1. For zero or one seven, the [first plugin](../spectral/tri.c) makes an
   unsplit census. [summary.py](summary.py) splits it by degree and requires
   complete byte agreement with the two input lists of the
   [spectral replay](../spectral/replay_all.sh).
2. For two or more sevens, [tri21.c](tri21.c) imposes the degree and count
   limits. [batch.sh](batch.sh) runs all twelve residue classes. The
   secondary calculation on all degrees through eight has the same counts
   on summation of its strata. It uses the same generator.
3. The [full replay](../replay.sh) recomputes the histogram and rank tables.
   Graph-specific factors and approximate eigensystems only propose tests.
   Successful energy comparisons against the rational 167.6416224 use the
   checked bounds, including signed rounding. The explicit local trial is
   below this value. The structural premises use a slightly looser ceiling.
4. The stages up to labelled Legendre comparison are in
   [the spectral note](../spectral/README.md). Every record not excluded
   passes to the next list. For the larger stream, the 858 histogram
   exclusions and 789,482 rank exclusions leave 9,978. Two labelled passes
   with the zero-neighbor gap leave 191 and then 41. The second stream
   includes no comparison against an edge-deleted graph.
5. The [paired-face verification](../hinges/PROOF.md) accounts for all
   41 remaining records from the larger stream, with factors in
   [vec.tar.xz](vec.tar.xz). The smaller stream passes through the
   ordinary angular test before the paired-face comparison.

| Stage | At most one seven | Two or more sevens |
|---|---:|---:|
| Initial | 19,511 | 800,318 |
| Histogram and rank | 4,030 | 9,978 |
| First labelled comparison | 960 | 191 |
| Refined labelled comparison | 381 | 41 |
| Angles and signed edge redistribution | 97 | skipped |
| Paired faces at degree 6 | 40 | 0 |
| Degree 10 on four additional cases | 36 | 0 |

[after.g6](../hinges/after.g6) is the authoritative remaining list. Read
one graph6 record per line, 37 bytes including the newline. Entry 14,
counting from zero, is isomorphic to the candidate. See the [identification
check](../classification/README.md) and [input-dependent replay log](../logs/triangles.log).
No inference about realizability, energy or uniqueness follows from a
record remaining on the list.

The pinned input order and intermediate digests make a changed floating
proposal visible. Discovery on different hardware can change the set of
accepted comparisons. The successful integer inequalities still have to
cover all graph records. A mismatch causes the bundled replay to stop.
For publication one could replace the generator dependency by the
octahedron to vertex-split proof of the 18-point paper and verify membership
by exact permutations. This has not been done here.
