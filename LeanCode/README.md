# LeanCode

The Lean code of the verification: the checkers with their soundness theorems, the search over the
triangulations, and the analytic part of the proof. The folder is the source directory of three
Lake libraries; the module `T21.End` is the file `T21/End.lean`.

| Path | Contents |
| --- | --- |
| [T21](T21) | The proof of the theorem for 21 points. The folder holds 495 modules with 70,338 lines: definitions, soundness theorems and the analytic arguments. All modules lie in this one folder, and the name of a module begins with the name of its topic; the table below lists the topics. The 5,283 data modules of the certificates are modules of the same library. They are stored in [Certificates](../Certificates), and [Certificates/unpack.py](../Certificates/unpack.py) writes them into this folder. |
| [CAP](CAP) | Checkers and soundness theorems that are not specific to twenty-one points, from the library Lean4CAP: packed arithmetic (`Core`), interval arithmetic (`Interval`) and positive semidefinite matrices (`PSD`). 12 files with 2,622 lines. |
| [CAPNumeral](CAPNumeral) | Two elaborators: the notation `hex% "…"` for large natural numbers, and `unroll%`, which writes a checker as a fixed program without its loops. The kernel checks every statement about the numbers and the equality of the two programs. |

The proof ends in [Showcase_WithProofs.lean](../Showcase_WithProofs.lean), which derives the
theorem `Thomson21.thomson_21_points` from two theorems of the library: `T21.thomson21` of
[T21/End.lean](T21/End.lean), which contains the critical point, the unique minimizer, its energy
and its symmetry group, and `T21.Shape.polyhedron` of
[T21/ShapePolyhedron.lean](T21/ShapePolyhedron.lean) on the convex hull.

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean
kernel proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. The elaborators `hex%`, `hexb%` (in `HexBig`) and `packed` (in `GenText`,
`GenTextU`, `GenTextUW` and `GenWText`) only write number literals and definitions, which the kernel
checks like every other term. No file uses `native_decide`, `sorry` or an additional axiom.

A few comments name a program or a file in `work/…` that was used to write a part of the module. These
programs are not part of the repository and are not needed, because the kernel checks everything
that the modules state.

## The modules of T21

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). The
second column gives the number of the modules that are stored in this folder.

| Modules | Number | Topic |
| --- | ---: | --- |
| `Model`, `Minimizer`, `Stationary` | 3 | Sections 3 and 4. Configurations, the energy and the family $X(p)$ (`T21.conf`); existence of a minimizer (`T21.exists_minimizer`) and the equations of equilibrium (`T21.stationary_of_minimizes`). |
| `RefCheck…`, `RefGroup`, `RefJet`, `RefKernel`, `RefMain`, `RefPairs`, `RefPoint`, `RefRoot`, `RefStat`, `RefStatement`, `RefSym` | 16 | Sections 4 and 18. The critical point with 100 decimal places (`T21.S06_proof`), the inner products of $X$ (`T21.Ref.pairs`) and its symmetry group (`T21.Critical.symmetries`). |
| `Lift…`, `End…` (without `End`) | 10 | Section 5. A minimizer whose distance from $X$ is at most $1/25$ is congruent to $X$ (`T21.Ref.end_ball`), with the checker for this comparison. |
| `Harmonic`, `Zonal…` | 5 | Section 6. Legendre polynomials, the addition theorem for spherical harmonics, and the lower bounds for sums over all pairs of points (`T21.series_pairs`). |
| `Two…` | 70 | Sections 6 and 7. Bounds with marked points: the least distance (`T21.Two.s07`), contacts are edges of the hull (`T21.Two.s11`), and the distance of the supporting planes from the centre (`T21.Two.s19`), with the checkers for these inequalities. The files `TwoIn…` and `TwoS15` show that every cycle of three edges is a face (`T21.Two.s15`). |
| `Hull…` (without `HullCert…`, `HullAll`, `HullLeft`, `HullPlug`), `Geometry…`, `Global…`, `Physical…`, `Mask` | 53 | Section 7. The convex hull as a triangulation of the sphere: faces, cyclic order of the neighbours, angle sums and Euler's formula. |
| `Fan…` | 16 | Section 7. An edge and the two points opposite to it (`T21.S23_of`, `T21.S24a_of` and `T21.S24c_of`), with an energy bound for long edges (files `FanLong…`). |
| `Face…` | 38 | Section 8. The energy bound for a fixed triangulation (`T21.Face.hull_bound`), and the lower bounds for the function of one face on a grid. |
| `Class…` (without `ClassLam…`, `ClassOpen` and `ClassGlue`), `Eight…` | 21 | Sections 9 and 10. The energy bound for all triangulations with given numbers of vertices of each degree: no vertex has degree eight or more (`T21.C8.seven`), and all classes are excluded except the 15 of the list `T21.srch7` (`T21.certs`, `T21.cover`). |
| `Gen…` | 54 | Section 11. The search over the triangulations of a class with its soundness theorems (`T21.Gen.runs_sound` and, with four budgets at a time, `T21.GenW.runs_sound`). |
| `HullCert…`, `HullAll`, `HullLeft`, `HullPlug`, `ClassOpen`, `ClassGlue` | 33 | Section 12. The bounds for a single triangulation: the test with nine labels (`T21.HC9.nine_none`), prices for the edges (`T21.HC1.no_hulls`), and trees over the sets of long edges (`T21.HC1.tree_sound`). `HullLeft` lists the 130 triangulations that the first test leaves, and `HullPlug` excludes all but three of them (`T21.hulls_rest`). |
| `One…`, `Cov…`, `Near…` | 39 | Sections 12 and 13. Pieces, which are bounds for one triangulation under conditions on its inner products (`T21.One.near_sound`), and the covers that combine them. A minimizer with one of the three last triangulations lies in one of the 20 boxes of the list `T21.Dom.all` (`T21.Near.near`). |
| `Quad…` | 23 | Section 14. The four-point certificates: the theorem without the kernel (`T21.Quad.master`), the checker with its soundness theorem (`T21.Quad.cert_fin`), and the result for all boxes (`T21.Quad.quad`). |
| `Ball…`, `CellEntries`, `CellEntryBase`, `CellStart…` | 13 | Sections 15, 16 and 17. The ten tables (`T21.Glue.T`), the way from a box into a ball (`T21.Glue.entry`), the first comparison with a table (`T21.Start.start_all`), a ball from its cells (`T21.Start.ball_of_leaves`), and the ten balls together (`T21.ball_all`). |
| `RefAlign…`, `RefCert…`, `RefDuel`, `RefForce`, `RefKind`, `RefPoly`, `RefSlot…`, `RefTab…`, `RefXyz`, `TabClose` | 23 | Sections 5 and 16. The comparison of a configuration in equilibrium with a table: alignment by an orthogonal map (`T21.Ref.align`), the formula for the energy from the forces (`T21.Ref.force_alone`), and the certificate with its soundness theorem (`T21.Ref.Cert.TabOk.near`). |
| `Cell…` (without the files above), `Rgn…`, `ClassLam…`, `PackPsd…`, `U…` | 67 | Section 16. The cells of a ball: the quadratic lower bound of the energy in a region (`T21.Ref.Cell.reg_sound`), the inequality for one pair of points (`T21.Ref.Lam.cls_ok`), definite matrices without a stored factor (`T21.Pd.pd_sound`), and the steps that make a cell smaller. The files `U…` prove that the checker without loops is equal to the original one. |
| `ShapeDefs`, `ShapePolyhedron` | 2 | Section 19. The definitions of the statement that concern the polyhedron, and the faces of the convex hull (`T21.Shape.polyhedron`). |
| `Interface`, `Basics`, `KnownAll`, `Rows`, `Main`, `OfBall`, `End`, `HexBig`, `Lib` | 9 | Sections 2 and 17. The statements that connect the parts, and the assembly of the proof (`T21.known`, `T21.thomson21_of`, `T21.thomson21_of_ball`, `T21.thomson21`). `HexBig` reads very long numerals, and `Lib` lists the modules of Mathlib that the library imports. |

## The labels of the points

The statement of [Showcase.lean](../Showcase.lean) numbers the points by layers, and the library uses
other labels. The file [Showcase_WithProofs.lean](../Showcase_WithProofs.lean) contains the translation
(`label` for the points and `param` for the ten parameters):

| Point in `Showcase.lean` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Point in the library | 17 | 6 | 16 | 20 | 7 | 8 | 19 | 10 | 11 | 14 | 12 | 15 | 13 | 18 | 9 | 4 | 3 | 0 | 2 | 1 | 5 |

| Parameter in `Showcase.lean` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Parameter in the library | 4 | 5 | 6 | 7 | 8 | 9 | 2 | 3 | 0 | 1 |

The stored lists of triangulations number the vertices in their own way, and the theorems relabel the
points.

## Names in the comments

The comments of the files use the following names.

| Name | Meaning |
| --- | --- |
| `S06`, `S07`, …, `S24c` | The statements that connect the parts of the proof, defined in [T21/Interface.lean](T21/Interface.lean) and [T21/RefStatement.lean](T21/RefStatement.lean). The text uses the same names. |
| `A02` to `A41`, `C01`, `D03` to `D06` | The numbers of the analytic lemmas, the certificates and the definitions in an earlier version of the text, called the blueprint in the comments. In the names of the search, `C00`, `C10`, … are classes: see below. |
| the reference configuration, the critical configuration, the reference hull | The configuration $X(p)$ of the theorem at the critical point, and the triangulation that is its convex hull. |
| contact, long, short | Two points are in contact if their distance is at most $1.02$. An edge of the convex hull is short if its end points are in contact, and long otherwise. |
| hull, row | A hull is a triangulation of the sphere with 21 vertices, the convex hull of a minimizer whose faces are cut into triangles. A row is a hull that is stored as one number, the adjacency matrix of its edges. |
| class | The set of the triangulations with $n_4$ vertices of degree four and $n_7$ vertices of degree seven. The digits in the name of a module are these two numbers: `GenK42` and `GenC42` treat the class with $n_4=4$ and $n_7=2$. In the files `ClassLam…`, `ClsList…` and `Rgn…` a class is a set of parameters in the inequality for a pair of points. |
| word, star, letter | The letter of a vertex is its degree minus four, and the word of a vertex is the cyclic sequence of the letters of its neighbours. A star is a vertex with its neighbours. |
| token, unit | A token is one step of a stored search, and a unit is a part of a search that is checked in one theorem. |
| piece, frame | A piece is an energy bound for one triangulation under conditions on the inner products. The pieces of a triangulation share a frame, the data that do not depend on the piece. |
| `0NN`, `1rS_b`, `R2P0X`, … | The names of the 20 boxes. |
| table, `Z`, `T`, `W1`, `W2`, `V1`, …, `V6` | The ten explicit configurations, in the order in which their balls are treated. |
| region, cell, leaf | A ball is divided along three directions into cells, which are also called leaves. A region is a set of cells that share one quadratic lower bound of the energy. |
| open, `T21.Open` | Some comments call the hypotheses of an intermediate theorem open. All of them are proved: [T21/End.lean](T21/End.lean) inserts the proofs and has no hypothesis. |
| `Hull27` | The name of a namespace with general lemmas on the triangulation of the hull. Its statements are for 21 points. |
| `work/…` and other programs and files | The programs that computed the certificates and wrote the data modules, and their inputs. They are not part of this repository, and nothing in the verification depends on them. |
