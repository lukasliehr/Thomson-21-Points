# A deliberately hard test of contact changes

This is a diagnostic about cost near plausible graphs. For each of the
[36 open contact triangulations](../hinges/after.g6) try deleting one
edge, or inserting the other diagonal of its two incident faces while
keeping that edge. In the latter case the proposed new diagonal must have
exactly two common neighbors. Retain the degree range and \(n_4+n_7\le8\).
[edits.py](edits.py) constructs every such edit with its labels intact.
These are records with repeats. Some need not be geometrically feasible.

| Changes | Records | Excluded by two labelled passes | Still open |
|---|---:|---:|---:|
| One deleted edge | 1,912 | 248 | 1,664 |
| One added diagonal | 1,891 | 993 | 898 |

The histogram and rank inequalities alone close none in these two lists.
All 53 permitted single deletions from the candidate and 37 of the 53
additions survive the labelled tests. This contrasts with the broad
21,398-map sample, in which the extra common-neighbor pass closes all
25 initial survivors. The experiment gives a reason to do the hard
continuous localization and the grouped face comparisons early.

The records are **not** a cover of the omitted cases. A graph may have
no completion among the 36. Excluding the exact contact cell of a
triangulation does not exclude any changes to that cell.

Run `bash changes/check.sh` from the package root in a scratch copy after
building the `spectral` libraries with `bash setup_standalone.sh` there.
The [run log](log.txt) and remaining [deletions](hole-z.g6) and
[additions](cross-z.g6) are included for further work.
