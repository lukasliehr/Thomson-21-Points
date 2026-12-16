# Testing the common cover

Read the [completion theorem](COMPLETION.md) before applying these bounds.
Throughout, one record represents a triangulation with a range of possible
underlying contact graphs. A strict comparison on that range excludes
all represented decorations. A contact-graph comparison on its own has
no such implication.

## Cheap pairwise tests

[plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) with
[eight.c](eight.c) in residue class 41 of 1000 outputs 32,182
4-connected triangulations of maximum degree exactly eight. These cannot
be the exact .44 contact graph with no changes, since the latter has
maximum degree seven. They can occur as completions. A complete run on
this one shard gave the following.

| Step | Excluded now | Still open |
|---|---:|---:|
| Initial records | 0 | 32,182 |
| [Wide Legendre test](simple.log) | 19,481 | 12,701 |
| [Use the location of possible crossing diagonals](sharp.log) | 4,917 | 7,784 |

The second row used intervals [.299,.792] on edges and an upper
bound .583 on every nonedge. The third uses .44 for nonedges that
cannot occur as the opposite pair of a triangulation edge. In a
completed map the only contacts outside the triangulation are the
omitted marked diagonals. In both tests the lower endpoint uses the
actual number of common triangulation neighbors. Every table slot is
produced by the same directed rational chord comparison as in the
[ordinary labelled test](../spectral/README.md).

Run `bash cover/shard.sh` from the package root to regenerate the shard,
screen it and compare both [intermediate](simple-left.g6) and
[remaining](sharp-left.g6) graph lists. This is separate from the main
replay. A short preliminary attempt with only eight chord pieces closed
zero cases and is retained for reproducing the timing. I would omit it
in a production run and use the sharper domains from the start. The
measured work on this shard does not imply a bound on the cost of the
other 999 shards. Their graph distributions can differ substantially.

## Face costs and a matching relaxation

The `families` mode of [replay.sh](../replay.sh) also checks the
36,356,611 initial count and two smaller experiments. The
[log](../logs/families.log) includes the following verified margins.

* Ten seeded selections from the one-seven list. Four pass using only
  interval bounds and five pass after allowing the contact restrictions
  of the completion theorem. In row 5 the LP bound exceeds the cutoff
  by over .019.
* Sixteen seeded selections from the degree-eight shard. Fifteen pass
  with the family test. The negative lower estimate for record 12
  is inconclusive.

The smaller experiments and the full shard overlap. Their success counts
must not be added. In the log, `base` is the artificially restricted
all-strong assignment before changes. Only the broad bound or a proved
bound over every admissible change is enough to exclude a family.

The degree-six factors are in the `gap44-*.json` and `hull-*.json` files.
The first filenames are historical. Neither broad calculation assumes
a zero-neighbor gap on the triangulation itself. `pilot_check.py` and
`prices.py` use a table generated for product endpoints .299 and .792.
Do not reuse the .44 table from the strictly triangulated calculation.
The ten-case search used the same frame and angles as [probe.py](../hinges/probe.py)
with an earlier, coarser optimization schedule. The rounded witness and
full box verification are sufficient for replay.
