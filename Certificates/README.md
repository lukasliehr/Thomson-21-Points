# Certificates

The computational part of the proof consists of the statements that
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf) calls
certificates. Each of them is established by exact data on which the Lean kernel evaluates a
checker. The checkers and the theorems that derive a mathematical statement from an accepted check
are in [LeanCode](../LeanCode). This folder holds the data: 5,283 Lean modules in 38 compressed
archives.

The modules are modules of the Lake library `T21`. The file `<Name>.lean` in an archive
`Certificates/<folder>/<family>.tar.xz` is the module `T21.<Name>`, and Lean needs it as
`LeanCode/T21/<Name>.lean`; the program [unpack.py](unpack.py) writes these files. The folders and
archives only sort the modules, and the name of a module is unique.

| Folder | Statement | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [Reference](Reference) | The configuration $X$ of the theorem: the centre and the box of the critical point (`RefData`, `RefPosD`; Section 4), and the certificate for the ball of radius $1/25$ around $X$ (files `End…`; Section 5) | 16 | 0.1 | `T21.S06_proof`, `T21.Ref.end_ball` |
| [Distances](Distances) | The bounds for the least distance, for the supporting planes, for contacts and for cycles of three edges (files `Two…`; Sections 6 and 7), and an energy bound for long edges (files `FanLong…`; Section 7) | 62 | 0.1 | `T21.Two.s07`, `T21.Two.s11`, `T21.Two.s15`, `T21.Two.s19`, `T21.S24c_of` |
| [Grid](Grid) | Tables of lower bounds for the angles of a spherical triangle and for the other functions of a face, at the 115,240 nodes of three grids. All energy bounds for triangulations use them (Section 8) | 35 | 2.8 | `T21.Face.tabs`, `T21.Face.cred_sound` |
| [Classes](Classes) | Energy bounds for all triangulations with given numbers of vertices of each degree. They exclude every triangulation with a vertex of degree eight or more (files `Eight…`; Section 9) and all but 15 of the other classes (files `GenK…`), and they give the prices for the search in the classes $(3,2)$ and $(4,2)$ (`GenK32`, `GenK42`; Section 10) | 284 | 0.6 | `T21.C8.seven`, `T21.GenKBB.shut`, `T21.certs`, `T21.GenK42.slk` |
| [Search](Search) | The searches in the 15 remaining classes, which give 29,923 triangulations. The two digits after `GenC` are the class (Section 11). The files `ClassO…` combine the tests for the triangulations of a class | 240 | 3.0 | `T21.Gen.C22.among`, `T21.GenK42.among`, `T21.ClassO22.done` |
| [Hulls](Hulls) | Bounds that exclude triangulations of the list: the test with nine labels (files `HullCert9…`), which leaves 130, and the bounds that are made for one triangulation (files `HullCertP…`; Section 12) | 258 | 15 | `T21.Nine.K42.b0`, `T21.HC1.PX2.all10`, `T21.HC1.PT10_85.no` |
| [NearHulls](NearHulls) | Bounds for one triangulation with positive semidefinite matrices: they exclude 15 triangulations (files `NearX…`; Section 12) and lead from the three last triangulations to the 20 boxes (files `NearH…`, `NearL…`, `NearC…`; Section 13) | 230 | 39 | `T21.Near.X3.no`, `T21.Near.C0.cover`, `T21.Near.near` |
| [FourPoint](FourPoint) | The 20 boxes (`DomT`) and their four-point certificates, one archive for each box: sums of squares which show that a minimizer in the box is close to one of the ten tables (Section 14) | 630 | 185 | `T21.Quad.cNLL.box` and the same theorem for the other boxes, `T21.Quad.quad` |
| [Balls](Balls) | The balls around the ten tables: the first comparison with a table (`Comparison`), the inequalities for pairs of points (`PairClasses`), the quadratic lower bounds in 561 regions (`RegionsZ`, `RegionsTVW`), the 3,804 cells (`Cells`), the statements for each table (`Tables`), and the checker without its loops (`Unrolled`; Section 16) | 3,528 | 58 | `T21.Ref.Cert.CmpZ.ok`, `T21.Start.Z.regs`, `T21.Start.Z.ball` and the same theorems for the other tables |

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). A
*triangulation* is a triangulation of the sphere with 21 vertices, 57 edges and 38 faces; the
convex hull of a global minimizer of the energy gives one. The *class* $(n_4,n_7)$ of a triangulation is
given by its numbers of vertices of degree four and of degree seven. A *box* prescribes an interval
for each of the 210 inner products of the points, and the *tables* are ten explicit configurations,
which are named `Z`, `T`, `W1`, `W2`, `V1`, …, `V6`.

The third column gives the number of modules, the fourth the size of the archives. A large family is
divided into several archives `<family>-1.tar.xz`, `<family>-2.tar.xz` and so on.

## Data modules

A data module contains natural numbers, most of them in hexadecimal notation (`hex% "…"`) or as text
over an alphabet of 64 characters (`packed "…"`), definitions that arrange them, and theorems that
the Lean kernel proves by evaluating a checker on the data: theorems of the form
`check data = true := by decide +kernel`. Some modules contain only data, and the theorems are in
other modules of their family. Almost all of them were written by programs. The header of a module often
names its program; the programs are not part of this repository, and nothing in the verification
depends on them: Lean checks the modules as they are.

The unpacked modules have 0.65 GB, the 38 archives 303 MB. The largest archive is
`NearHulls/Near.tar.xz` with 39 MB.

## Unpacking

Lean needs the data modules as `.lean` files in `LeanCode/T21`. From the root of the repository:

```sh
python3 Certificates/unpack.py
```

This writes the modules of all archives into `LeanCode/T21` and then compares all 5,792 modules of
the three libraries with [MANIFEST.sha256](MANIFEST.sha256), which lists the SHA-256 of every
module, a data module in its unpacked form. It takes less than a minute and needs Python 3 only.

```sh
python3 Certificates/unpack.py --check    # only compare the modules with the manifest
python3 Certificates/unpack.py --clean    # remove the unpacked modules again
```

On Linux the comparison can also be made from the root of the repository by
`sha256sum --quiet -c Certificates/MANIFEST.sha256`. The file
[LeanCode/T21/.gitignore](../LeanCode/T21/.gitignore) keeps the unpacked modules out of the
repository.
