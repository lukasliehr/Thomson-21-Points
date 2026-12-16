# Replay of the complete reduction

Start with [the statement and assessment](../ADVANCE.md). The replay covers all 36,356,611 initial completion graphs and checks the narrowing to 25 families. It does not assert global optimality.

## Running on Worldstream

The checked package is in `/home/lukas/thomson-n21-20261215/Thomson21-frontier`. The archive contains only inputs for the reduction, its supporting proof material and logs. Historical research files in the surrounding workspace can be omitted. Some links to optional discovery programs in earlier notes refer to the full workspace.

~~~bash
cd /home/lukas/thomson-n21-20261215/Thomson21-frontier
sha256sum --quiet -c FRONTIER.sha256
time WORKERS=16 bash advance/replay.sh
~~~

[replay.sh](replay.sh) prepares a private scratch copy under the account home and removes only that copy on exit. Use `tables` as its sole argument to assume previously checked structural premises. With no argument it also runs [prereq.sh](prereq.sh). The installed environment on Worldstream is under `$HOME/N16/env/py`. The calculation uses Python 3.12, NumPy, python-flint, C++20 with 128-bit integer support and GCC. The proposal kernel uses AVX-512 on the EPYC 9355P. Use Python assertions and C++ assertions. The scripts reject disabled checks. No external graph database or Lean installation is needed.

The raw graph inputs are regenerated with the unmodified bundled plantri 5.8 archive and a filter. The result relies on the generator's completeness, its residue partition and the geodesic completion theorem. The 16 high-degree jobs all inspect maximum degree no larger than eight, and separately count and defer maximum degree six and exactly one seven. Those groups are regenerated in an unsplit run. The two populations are disjoint by definition. Mirror embeddings represent the same orthogonal equivalence class.

## What is checked

1. [competitor.py](competitor.py) normalizes 21 integer rows. Integer square roots bound each dot product from above, using the lower denominator for a nonnegative numerator and the upper denominator for a negative one. A second integer square root and one additional unit of \(10^{-36}\) give an upper bound on the reciprocal chord. The sum is below 167.6416224.
2. [Global premises](prereq.sh) check the threshold graph restrictions, covering, common-neighbor and crossing inequalities. The supporting mathematical proofs are in [the contact argument](../structure/PROOF.md), [covering argument](../geometry/PROOF.md), [completion](../cover/COMPLETION.md) and [additional interval bounds](../push/structure/PROOF.md).
3. [The common table proof](degrees/PROOF.md) is verified from its 17 integer coefficients, then used inside the generator and in three edge-agreement passes. No graph-specific fit is required up to this point.
4. [The shorter fits](middle/README.md) regenerate the proposed coefficients and check all of them by directed integer inequalities. The two compiler modes are separate. A numerical optimizer may contribute only proposed data. [checkstreams.py](checkstreams.py) checks all transition sizes, bytes and digests. Equality of file digests alone is insufficient to prove any energy comparison.
5. [certificates.sh](certificates.sh) builds a common scalar verifier for the [79](middle/high/cert.xz) and [409](compact/cert.xz) remaining inputs. The [format and proof](difficult/README.md) explain the optional nodal prices and propagation. The proof uses the [two-face inequalities](../push/tail/README.md) and the [shared-bit argument](../push/force/README.md). It checks the [edge, crossing and pentagon implications](change/README.md) on the final 25. The optional helper scripts from earlier studies are unnecessary.
6. [The final domain export](final/README.md) checks all 5,250 pair intervals, label maps, masks and the common 39-coordinate construction. The final message means **25 families still open**.

The recorded run invoked these stages separately on corresponding fresh Worldstream copies, with the worker counts in [times.tsv](logs/times.tsv). The sum of elapsed times is a resource measurement, not an upper bound. Changing the toolchain can change numerical proposals. A mismatch in the recorded survivor streams requires accounting for every changed case. It does not authorize discarding the new cases.

## Optional combinatorial counts

These commands do not remove a single configuration by energy. They compare relaxed assignment counts before and after the mask restrictions. From the package root on Worldstream use

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
cd advance/change
tmp=$(mktemp -d "$HOME/assignment-count.XXXXXXXX")
g++ -std=c++20 -O3 -march=native matching.cpp -o "$tmp/matching"
g++ -std=c++20 -O3 -march=native -fopenmp degreecount.cpp -o "$tmp/degreecount"
python3 -B encode.py | "$tmp/matching" | cmp - count.log
python3 -B encode.py | OMP_NUM_THREADS=5 "$tmp/degreecount" | cmp - degreecount.log
~~~

The [time ledger](logs/times.log) excludes these optional counts, numerical discovery, communication between jobs, packaging and the eventual proof on the open domains.
