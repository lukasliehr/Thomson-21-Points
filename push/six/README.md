# The 1,174 completions of maximum degree six

The selected input is every such 4-connected triangulation on 21 vertices,
in the order of [max6.g6](../../geometry/max6.g6). The [earlier replay](../../logs/families.log)
regenerates this list with plantri. Here **every permissible set of weak
edges and promoted pairs** is allowed. Consequently the 36 or nine
open records in the exact graph calculation do not describe the open
set of this calculation.

Use [the fast dual](../fast/README.md). The zero-common bound is .02,
the one-common bound is relaxed to .40, and potentially promoted
nonedges have upper endpoint .5458, by the [structural proof](../structure/PROOF.md).
All four fits allow weak signed redistributions. The first three use
24, 36 and 48 interpolation nodes per face coordinate. The fourth
uses 78 and a longer proposal schedule.

| Stage | Entered | Strict exclusions | Open |
|---|---:|---:|---:|
| 1 | 1,174 | 143 | 1,031 |
| 2 | 1,031 | 353 | 678 |
| 3 | 678 | 199 | 479 |
| 4 | 479 | 143 | 336 |

[replay.sh](replay.sh) prepares fresh tables, verifies each proposed
inequality, and compares each remaining stream by exact bytes. See
[the integrated rerun](../logs/six.log). [r4.g6](r4.g6) is the
remaining list, including four of the [six central types](../core/README.md).
The other two central types have maximum degree seven and eight.

The later [diagonal comparisons](../tail/README.md) and [shared-edge implications](../force/README.md) reduce the 336 to [57 families](../force/reduced.g6).
