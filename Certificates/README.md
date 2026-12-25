# Certificates and programs

This folder contains the data of all computer-assisted steps of [the proof](../AnalyticArguments/README.md) and the programs that verify them. No program searches for anything. Everything that a numerical optimizer has found is stored, and the programs check it with integers, rational numbers or intervals.

A program prints one or more lines that start with `PASS`. It stops with an error if an assertion fails. The first lines of each program state what it proves and describe its data.

## Running the programs

```sh
pip install -r requirements.txt          # Python 3.12. The C++ programs need g++ with C++20, tested with 15.3
WORKERS=16 bash check.sh                 # everything
```

`bash check.sh build` compares the checksums in [SHA256SUMS](SHA256SUMS), compiles the kernels and computes their tables (about 0.5 GB in `kernels/build`). After that the parts are independent, and `bash check.sh part1`, …, `bash check.sh part6` can run at the same time. The output of each step goes to `build/logs`. The files in [logs](logs) are the output of a complete run in a fresh clone on 25 December 2026. The table gives its times with 8 processes on an AMD EPYC 9355P that was shared with other jobs.

| Command | Steps | Time |
|---|---|---:|
| `bash check.sh build` | | 2 min |
| `bash check.sh part1` | 1.1 – 1.10 | 3 min |
| `bash check.sh part2` | 2.1 – 2.7 | 7 min |
| `bash check.sh part3` | 3.3 – 3.9 | 11 min |
| `bash check.sh part4` | 4.1 – 4.7 | 3 min |
| `bash check.sh part5` | 5.1 – 5.4 | 14 min |
| `bash check.sh part6` | 6.1 – 6.3 | 2 min |
| together | | 40 min |
| `bash check.sh extra` | further tests | 3 min |

The programs need up to 1.7 GB of memory per process. The kernels are compiled with `-march=native`. The integer kernels give the same numbers on every machine. The hashes of the tables with 96 and 156 nodes are stored in [kernels/leaves.py](kernels/leaves.py). They belong to python-flint 0.8.0.

## Contents

| Folder | Steps | Contents |
|---|---|---|
| [minimizer](minimizer) | 5.2 | The trial configuration `reference.txt`, integers with one row per point, and the description of the minimizer `minimizer.json` |
| [kernels](kernels) | 3.1, 3.2 | Shared by Parts 2 to 4: tables, the family inequality, boxes, leaves |
| [part1_minimizers](part1_minimizers) | 1.1 – 1.10 | Properties of minimizers |
| [part2_enumeration](part2_enumeration) | 2.1 – 2.7 | Enumeration and the exclusion of all but 25 triangulations |
| [part3_contact_graphs](part3_contact_graphs) | 3.3 – 3.9 | From 25 triangulations to 63 contact graphs |
| [part4_boxes](part4_boxes) | 4.1 – 4.7 | From 63 contact graphs to 55 boxes |
| [part5_balls](part5_balls) | 5.1, 5.3, 5.4 | The local theorem and the nine balls |
| [part6_cells](part6_cells) | 6.1 – 6.3 | The certificates of the cells and the coverage of the 55 boxes |

### Conventions

* Points are numbered from 0 to 20. The 210 pairs $i\lt j$ and the 57 edges and 38 faces of a triangulation are in lexicographic order. `slot(i, j)` in [kernels/graphs.py](kernels/graphs.py) is the position of a pair.
* A triangulation is stored as a graph6 record, a string of 36 characters.
* Interval end points are integers in units of $10^{-6}$, unless a file says otherwise.
* `*.xz` files are compressed JSON or plain integers. `lzma.open` in Python or `xz -dc` read them.

### Part 1

| Program | Steps | Certificates in [part1_minimizers/certificates](part1_minimizers/certificates) |
|---|---|---|
| [energy_bound.py](part1_minimizers/energy_bound.py) | 1.1 | |
| [separation.py](part1_minimizers/separation.py) | 1.2 | `separation.json`, `gap_60.json` |
| [forbidden_triple.py](part1_minimizers/forbidden_triple.py) | 1.3 | `triple_786.json`, `triple_7915.json` |
| [crossings.py](part1_minimizers/crossings.py) | 1.4 | |
| [counts.py](part1_minimizers/counts.py) | 1.5, 1.7 | `degree_3.json`, `degree_8.json`, `H440.json`, `m440.json`, `v440.json`, `m2q.json`, `Hq.json`, `m3q.json` |
| [caps.py](part1_minimizers/caps.py) | 1.8 | `cap.json`, `crowding.json`, `degree_9.json` |
| [completion.py](part1_minimizers/completion.py) | 1.9, constants | |
| [power_sum.py](part1_minimizers/power_sum.py), [gap.py](part1_minimizers/gap.py), [transfer.py](part1_minimizers/transfer.py), [isolated.py](part1_minimizers/isolated.py), [span.py](part1_minimizers/span.py) | 1.10 | `power_0.json`, `power_1.json`, `gap_020.json`, …, `gap_110.json` |

[marked_pair.py](part1_minimizers/marked_pair.py) (polynomials in two chords and one product), [triple_sums.py](part1_minimizers/triple_sums.py) (sums over triples) and [link_angles.py](part1_minimizers/link_angles.py) (angles at a vertex) are shared modules. [bernstein.cpp](part1_minimizers/bernstein.cpp) and [gap_all.cpp](part1_minimizers/gap_all.cpp) subdivide boxes with integers. The subdivisions are not stored.

### Part 2

| Step | Program | Data |
|---|---|---|
| 2.1 | [degrees.py](part2_enumeration/degrees.py) | `degree_coefficients.json`, `degree_table.json`: the inequality and its values |
| 2.2, 2.3 | [enumeration.py](part2_enumeration/enumeration.py) with [filter.c](part2_enumeration/filter.c), [agree.cpp](part2_enumeration/agree.cpp) | `plantri58.tar.gz`: plantri 5.8 by Brinkmann and McKay |
| 2.4 | [vectors.py](part2_enumeration/vectors.py), which describes the binary format | `vectors/*.xz`: one integer vector for each of 256,386 triangulations |
| 2.5 | [several.py](part2_enumeration/several.py) | `several.xz`: 966 vectors for 463 triangulations, and the records of the last 25 |
| 2.6 | [weak.py](part2_enumeration/weak.py) | `weak.xz`: 1,377 vectors |
| 2.7 | [cases.py](part2_enumeration/cases.py) | `cases.json`, the result: the 25 cases with their triangulation, possible weak edges and crossings, and the 210 intervals |

The meaning of the 1220 numbers of a vector is listed in [Part 2, Section 4](../AnalyticArguments/part2_enumeration.md#4-the-family-inequality) and in [kernels/graph.hpp](kernels/graph.hpp). [evaluate.py](part2_enumeration/evaluate.py) evaluates the inequality directly from the formula in floating point and compares it with the kernel.

### Parts 3 and 4

The certificates are *trees*. A tree divides a box until every part is empty or a leaf inequality excludes it. [kernels/leaves.py](kernels/leaves.py) describes the format, and [kernels/boxes.py](kernels/boxes.py) tightens the intervals after every cut.

| Step | Program | Trees | Leaves | Result |
|---|---|---|---:|---|
| 3.3 | [completions.py](part3_contact_graphs/completions.py) | `completions.xz` | 3,815 | `boxes.json`: the boxes of the completions 3, 7 and 8 |
| 3.4 | [assignments.py](part3_contact_graphs/assignments.py) | `changes.xz`, `assignments.xz` | 3,190 | `assignments.json`: 390 contact graphs |
| 3.5 – 3.7 | [exclusions.py](part3_contact_graphs/exclusions.py) | `excluded3.xz`, `excluded7.xz`, `excluded8.xz` | 15,605 | 63 contact graphs are left |
| 3.8 | [crossings.py](part3_contact_graphs/crossings.py) | | | Bounds for the products at a crossing |
| 3.9 | [labels.py](part3_contact_graphs/labels.py) | | | `labels.json`: common labels. `rows.json`: 63 rows with their intervals |
| 4.1 – 4.4 | [bounds.py](part4_boxes/bounds.py) | `contacts.xz`, `diagonals.xz`, `crossings.xz` | 262 | `refined.json`: 63 rows with sharper intervals |
| 4.5 | [exclusions.py](part4_boxes/exclusions.py) | `exclusions.xz` | 3,758 | Seven rows are impossible |
| 4.6 | [row_3_77.py](part4_boxes/row_3_77.py) | `row_3_77.xz` | 802 | The row 3/77 is impossible |
| 4.7 | [crossing_sums.py](part4_boxes/crossing_sums.py) | `sums.xz` | 1,022 | Bounds for the products at the crossings of 22 rows |

The leaves have five kinds.

| Kind | Leaves | Arithmetic |
|---|---:|---|
| L, H | 25,079 | integers, tables with 96 or 156 nodes for each edge |
| Q | 2,878 | intervals of double precision numbers, Legendre degrees up to 6 |
| P | 298 | the same, degrees up to 11 |
| T | 199 | the same, with the balance of forces |

### Part 5

[local.py](part5_balls/local.py) proves the local theorem and [ball.py](part5_balls/ball.py) the statements about the nine balls. [expansion.py](part5_balls/expansion.py) is shared by both.

For each table $C$ = Z, T, B1, …, B7: `C.txt` contains the points, `C_soft.xz` the coordinates and the soft surface, `C_stiff.xz` a part of the cubic form, and `C_base.xz` the soft polynomial with integer coefficients and a subdivision of the cube. [centers.json](part5_balls/centers.json) lists the radii and parameters. `local.xz` and `local_basis.txt` belong to the local theorem.

### Part 6

[cells.py](part6_cells/cells.py) verifies the 19 cells, [cover.py](part6_cells/cover.py) the coverage, and [rows.py](part6_cells/rows.py) compares `rows.json` with Part 4.

[certificates](part6_cells/certificates) contains 17 pairs of files `NAME.xz` and `NAME.clusters.xz`. [certificate.py](part6_cells/certificate.py) describes the format. `cells.json` lists the 19 cells, `envelope.json` the common box and its eight relabellings, `rows.json` the 55 boxes of Part 4. [independent_check.py](part6_cells/independent_check.py) is a second program for the certificates. [evaluate.py](part6_cells/evaluate.py) tests the formulas in floating point. Both are run by `bash check.sh extra`.
