# Notes of earlier proofs that this proof cites

Unchanged copies from Lukas Liehr's repositories at the pinned revisions. The 21-point notes use their identities and methods with other constants. No numerical result for another number of points is used.

| File | Origin | Used in |
|---|---|---|
| [Thomson18-PROOF.md](Thomson18-PROOF.md) | [Thomson-18-Points, df53ccf](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments/PROOF.md) | §§1–3 and 6–8: [structure/PROOF.md](../structure/PROOF.md). §§3–5: [push/structure/PROOF.md](../push/structure/PROOF.md) §3. §§15, 16: method of [bridge/README.md](../bridge/README.md) |
| [Thomson15-ordered-anchors.md](Thomson15-ordered-anchors.md) | [Thomson-15-Points, dfd99eb](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/angles/README.md) | structure/PROOF.md §2, ordered anchors |
| [Thomson15-separation.md](Thomson15-separation.md) | [Thomson-15-Points, dfd99eb](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/analytic/README.md) | the square completion used by the previous file |

The polynomials that the 21-point programs actually test are written out in the code. This table connects them with the text.

| Step of [../PROOF.md](../PROOF.md) | Text | Parameters for 21 points | Polynomial in the code |
|---|---|---|---|
| 1.2 | Thomson18 §2 | 19 further points, $\binom{19}2=171$ pairs | `structure/separation/kernel.py`, lines 59–115 |
| 1.3 | Thomson15 ordered anchors §1, structure/PROOF.md §2 (formula) | 19 further points | `structure/angles/check.py` |
| 1.5, 1.7, 1.8 | Thomson18 §§1, 7, 8 | 1,330 triples, every pair in 19 of them | `structure/valence/check_degree.py`, lines 83–124; `structure/counts/verify.py`, lines 29–80; `structure/counts/ref/` |
| 1.10 | Thomson18 §§3–5 | 19 further points, 1,330 triples, 15 orders, 16 Legendre degrees | `push/structure/anchor/polynomial.py`, lines 8–46; `marked.py`, lines 80–144 |

Relative links inside the copies point to files of the original repositories.
