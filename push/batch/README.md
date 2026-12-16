# What the six-shard test covers

The six residues of plantri 5.8 are 89, 337, 585, 833, 257 and 742, in that order, modulo 1,000. The separate [20,000-case stress set](../fast/README.md) used nine other residues. The programs use the maximum-degree-seven and maximum-degree-eight inputs. Initial filtering and stage transitions were audited separately. [Profiles](profiles.log) count the number of degree-seven vertices among the first stratum, and label all maximum-degree-eight inputs `max8`.

The six inputs contain 17,622 and 193,830 families in the two strata. Of the 17,622 families, 105 also belong to the separate [complete one-seven census](../one/README.md). Another 66 such families occur in the stress set. Do not count those twice.

| Residue | Input | Left after three stages |
|---|---:|---:|
| 89 | 35,032 | 11 |
| 337 | 35,132 | 14 |
| 585 | 35,608 | 13 |
| 833 | 34,609 | 97 |
| 257 | 34,332 | 11 |
| 742 | 36,739 | 35 |
| Total | **211,452** | **181** |

The [first three comparisons](cost.log) take the full input through 6,100 and 502 to the [181 records](union.g6). The [adaptive diagonal proof](../tail/README.md) reduces these to two and the [shared-edge proof](../force/README.md) excludes both. This covers all 211,452 subject to the geometric and generator premises. The [replay](replay.sh) also reproduces a previous optional 96-node fit leaving [119](remaining.g6). This older continuation and the 21,592-case projection in `cost.log` are historical experiments. The later proof starts directly from the 181. The hypothetical counts in a timing calculation are never coverage claims.

[The updated budget](../speed/forecast.log) separates the one-seven census. The direct fit leaves ten from this batch. The trials have highly nonuniform counts by shard, and only six of 1,000 residues were fully tested in this experiment.

[relabel.py](relabel.py) confirms that the 171 overlapping records really represent distinct members of the complete one-seven census by checking full adjacency isomorphisms. None is among the final 88. See [the result](relabel.log). In particular one should not try to deduplicate across the two generator runs by raw graph6 bytes alone.
