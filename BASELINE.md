# The 21-point Thomson problem

**Status on 16 December 2026 — verified reductions and partial exhaustion. Global optimality is open.**

Start with the [mathematical route](ROUTE.md). It compares the independent
15-, 16- and 18-point proofs, explains the geometry behind the new cover,
and gives the remaining verification targets. [Sources and provenance](SOURCES.md)
identify the three pinned repositories and the earlier Worldstream study.

## Results

* [Local minimum](local/PROOF.md). The minimum near the [integer
  reference](data/reference.txt) is unique up to orthogonal maps with
  the stated labels. Its energy starts with
  **167.64162239927044100739158934228963**. The comparison covers
  off-diagonal Gram radius .2695. Its symmetry is exactly \(C_{2v}\).
* [The diagonal exchange](bridge/README.md). A second reference and three
  measured differences give a larger conditional entry region of radius
  .422. There is a [distinct stationary point](bridge/EXCHANGE.md) about
  .00000627592581721315 higher in energy. Its [Hessian index is one](classification/README.md).
* [Structure](structure/PROOF.md). The contact threshold .44 gives
  degrees four through seven. Erasing crossing diagonals gives a
  3-connected map with at least 50 edges, at most seven quadrilaterals
  and at most one pentagon. A pentagon reduces the quadrilateral limit
  to five.
* [Common cover](cover/COMPLETION.md). A new [cap and crowding
  argument](geometry/PROOF.md) permits a 4-connected geodesic completion
  with degree at most eight. Every contact graph is encoded on one of
  36,356,611 initial triangulations by at most seven dual links. The
  possible changes on them can be bounded together by a linear program.
* [Crossing-free contact triangulations](census/README.md). A complete
  run conditional on plantri 5.8 reduces 819,829 to [36 graph6
  records](hinges/after.g6), including the candidate at zero-based
  index 14. The [pair and rank inequalities](spectral/README.md) and
  [two-face comparison](hinges/PROOF.md) include conservative integer
  or interval checks.
* [Family tests](cover/README.md). A complete degree-eight generator
  shard gives 24,398 exclusions from 32,182 initial graphs with cheap
  pair bounds. The [7,784 remaining records](cover/sharp-left.g6) are
  a useful input for further work. Separate experiments test the family
  comparison. [Changes near the 36 survivors](changes/README.md) are
  significantly harder than the general contact sample.

The full contact triangulation branch is only one part of the proof.
An excluded exact contact graph can still have an admissible configuration
after an edge change. The 36 records do not cover the hole or crossing
branches. No solver convergence assumption is used to infer an energy bound.

## Replay

All builds for this work were on Worldstream. The calculation root is
`/home/lukas/thomson-n21-20261215`, with the packaged code in `release`.
The supplied scripts create a private scratch directory and remove it
at exit. The four modes can run independently. The following commands
are for the server.

```bash
cd /home/lukas/thomson-n21-20261215/release
bash replay.sh local
bash replay.sh global
WORKERS=5 bash replay.sh triangles
bash replay.sh families
```

[Local log](logs/local.log) · [global inequalities](logs/global.log) ·
[triangulation run](logs/triangles.log) · [family tests](logs/families.log).

With no mode argument [replay.sh](replay.sh) runs the four stages
sequentially. The separate [shard test](cover/shard.sh) ([log](logs/shard.log)) uses
`WORKERS=7 bash cover/shard.sh`. The [single-change experiment](changes/check.sh)
is optional and needs the prepared spectral libraries. It has no role
in the main reduction. The mode named `global` verifies necessary
inequalities for every minimizer. It does not certify the conjectured
global minimum.

The environment used GCC/G++ 15.3, Python 3.12.16, python-flint 0.8.0,
NumPy 2.5.5, SciPy 1.18.1, and BLAS/LAPACK in
`/home/lukas/N16/env/py`. On other Linux machines set the toolchain
and Python environment on the search path and make the linear algebra
libraries available to the linker. The local and bridge checkers use
python-flint without an optimizer. The graph screens regenerate some
floating-point proposals. Their exact checks and coverage comparisons
must pass on every replay. Different numerical proposals may require
regenerating a remaining list and checking the corresponding cases.

The package includes the unmodified plantri 5.8 archive, witness files,
programs and replay logs. It does not include compiled binaries or a
Lean dependency. The optional discovery scripts are not part of the
trusted comparison. This work has not been independently reviewed.
