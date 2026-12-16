# The complete group with exactly one vertex of degree seven

These are all 4-connected sphere triangulations on 21 vertices with one vertex of degree seven and no vertex of higher degree. Every permissible decoration is included in each accepted comparison. This group is difficult even though it is small. A shard estimate alone misses that feature.

| Operation | Input | Remaining |
|---|---:|---:|
| Short fit, then a 24-node retry | 18,337 | 13,726 |
| 36-node test | 13,726 | 4,823 |
| 66-node test | 4,823 | 2,650 |
| Weak-diagonal test | 2,650 | 783 |
| Adaptive 96-node fit | 783 | 249 |
| Longer adaptive fit | 249 | 141 |
| Shared-edge implications | 141 | **88** |

The initial job used the [low-degree census](../../census/README.md) with 19,511 records, SHA-256 `2bc9f64fe9278fac699a569b6247b6af0459eb1f28b98f2f639a0e692a98df94`. Its degree-seven subsequence agrees in all bytes with `tri7.g6` in [the spectral data](../../spectral/graphs.tar.xz). The remaining 1,174 inputs were skipped and processed separately. The replay uses that identical 18,337-record subsequence directly. Digest and count metadata of the full unfiltered generator input therefore differ. The score inputs and the required open lists are identical.

[First three passes](day.log) and [audit](audit.log) took 444.405 wall seconds for the main job, with a separate digest audit. The [fourth comparison](4.log) took 346.43 seconds in its inner loop. [The next two fits](capture.log) and [the final implications](force.log) used 158.344 and 97.669 wall seconds including process startup. This adds to about 17.45 minutes of measured search and checking, excluding preparation of shared tables, separate replays and time between jobs. Checkpoint files in `certs` and `bits` store the integer witnesses for the last three passes. They were [rechecked](confirm.log) in [separate runs](confirm_force.log).

[replay.sh](replay.sh) expects the two preparations in the [run instructions](../README.md). It requires exact stream agreement on each initial pass and checks the retained witnesses. The [final 88](bits/open.g6) include all five degree-seven types that survived the earlier exact-contact calculation, even though the [new exact comparison](../hard/README.md) excluded those five on the exact branch. Record 75 is the degree-seven member of the [six exchange classes](../core/README.md).
