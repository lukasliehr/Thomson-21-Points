# The Thomson problem for 21 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=21$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of one point on an axis and of twenty further points in five layers of four points
each, that its symmetry group is the group $C_{2v}$ of order four, that its convex hull is a
polyhedron with 57 edges and 38 triangular faces, and where it lies: the minimizer is determined by
ten numbers, which are given up to $10^{-100}$, and the minimal energy is given up to $10^{-100}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group
$C_{2v}$, which consists of the identity, the rotation by $\pi$ about the axis, and the reflections
in two perpendicular planes through the axis. These four map the minimizer onto itself, and no other
orthogonal transformation does. The points are nine orbits of the group: the point on the axis,
three pairs of points in each of the two planes, and two sets of four points outside these planes.
The second part is the polyhedron: the points are the vertices of a convex polyhedron with 57 edges
and 38 faces, all of which are triangles, and the theorem lists the edges and the faces. The point
on the axis has four neighbours, ten of the other points have five, and ten have six. The Lean code
proves one more statement, which is not part of the main theorem: the edges join the pairs of points
at a distance of less than $1.0578$, an angular distance of less than 64°, and every other pair has
a distance of more than $1.1367$ and is more than 69° apart.

![The minimizer for 21 points on the unit sphere, rotating about its twofold axis.](Visualization/thomson-21-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_0,\ldots,y_{20})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{0\le i\lt j\le 20}\frac{1}{\lVert y_i-y_j\rVert}.
```

For ten real numbers $p=(p_0,\ldots,p_9)$ let $X(p)=(x_0,\ldots,x_{20})$ be the following
twenty-one points of $S^2$. Each point is given by its direction: the point is the vector of the
table divided by its length.

| Points | Directions |
| --- | --- |
| $x_0$ | $(0,0,1)$ |
| $x_1,x_2$ | $(0,p_0,1)$, $(0,-p_0,1)$ |
| $x_3,x_4$ | $(p_1,0,1)$, $(-p_1,0,1)$ |
| $x_5,x_6,x_7,x_8$ | $(1,p_2,p_3)$, $(1,-p_2,p_3)$, $(-1,p_2,p_3)$, $(-1,-p_2,p_3)$ |
| $x_9,x_{10}$ | $(1,0,p_4)$, $(-1,0,p_4)$ |
| $x_{11},x_{12}$ | $(0,1,p_5)$, $(0,-1,p_5)$ |
| $x_{13},x_{14},x_{15},x_{16}$ | $(1,p_6,p_7)$, $(1,-p_6,p_7)$, $(-1,p_6,p_7)$, $(-1,-p_6,p_7)$ |
| $x_{17},x_{18}$ | $(0,p_8,-1)$, $(0,-p_8,-1)$ |
| $x_{19},x_{20}$ | $(p_9,0,-1)$, $(-p_9,0,-1)$ |

The axis is the third coordinate axis. It contains the point $x_0$. For signs
$s,t\in\lbrace1,-1\rbrace$ let

```math
S_{s,t}(v_0,v_1,v_2)=(s\,v_0,\ t\,v_1,\ v_2).
```

The map $S_{-1,-1}$ is the rotation by $\pi$ about the axis, $S_{-1,1}$ is the reflection in the
plane $v_0=0$, which contains the points $x_0,x_1,x_2,x_{11},x_{12},x_{17},x_{18}$, and $S_{1,-1}$ is
the reflection in the plane $v_1=0$, which contains the points
$x_0,x_3,x_4,x_9,x_{10},x_{19},x_{20}$. Each row of the table is mapped onto itself by the four maps. Let

```math
\begin{aligned}
d_0&=0.97655802008579120549853183982473728392569261966241\\
&\qquad\,\,90548402188087553620147931534390981650951162413412,\\
d_1&=0.98369444443736588875143098023100874786732508273381\\
&\qquad\,\,15695639751858913531046276662771941817283708395476,\\
d_2&=1.00449646615655651804663922038181520266882757599962\\
&\qquad\,\,62797692607121151468536197695286185579161922491825,\\
d_3&=0.52767485221826277759823981697850182406220699277652\\
&\qquad\,\,72872690939716651513698179646053513344488470663694,\\
d_4&=-0.07309376594878240779270598498440195869247018720224\\
&\qquad\,\,\,\,\,\,44352762679257083709215323951244856123408661414217,\\
d_5&=-0.06930838466295668987249224623878704645838675265890\\
&\qquad\,\,\,\,\,\,64031313763853409533070384296783456551622787118718,\\
d_6&=0.97387443663648365285808883714366506538443810003079\\
&\qquad\,\,69676183225535833376702721068385092584971776588470,\\
d_7&=-0.62134019707685367889041700931909597747711155282872\\
&\qquad\,\,\,\,\,\,65551580123385555719789601158600611335961921737535,\\
d_8&=0.69082364510463719461293682793305406149765763800701\\
&\qquad\,\,16179965839367849868178950932163882624821199530607,\\
d_9&=0.62316982644980697843745100756297310181898344413250\\
&\qquad\,\,25678092859232215521000959280662736772912827331259,\\
E_0&=167.64162239927044100739158934228963125246933433104243\\
&\qquad\,\,\,\,\,\,\,14980087730945531568645011905940392227771479956583.
\end{aligned}
```

The two lines of digits of each number are one number with 100 decimal places. The first property of
the theorem uses the following numbers with six decimal places:

```math
\begin{aligned}
(c_0,\ldots,c_4)&=(0.976558,\,0.983694,\,1.004496,\,0.527675,\,-0.073094),\\
(c_5,\ldots,c_9)&=(-0.069308,\,0.973874,\,-0.621340,\,0.690824,\,0.623170).
\end{aligned}
```

## Formalized theorem

**Theorem.** There exist ten real numbers $p=(p_0,\ldots,p_9)$ with

```math
d_k\lt p_k\lt d_k+10^{-100}\qquad(k=0,\ldots,9)
```

such that the configuration $X=X(p)$ has the following properties:

1. The point $p$ is the only critical point of the energy near these numbers: it is the only point
   $q=(q_0,\ldots,q_9)$ of the box $|q_k-c_k|\le10^{-6}$ $(k=0,\ldots,9)$ at which the ten partial
   derivatives of the function $q\mapsto E(X(q))$ vanish.
2. $X$ consists of 21 distinct points of $S^2$. Every configuration $Y$ of 21 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
3. The symmetry group of $X$ is the group $C_{2v}$ of order four: the maps $S_{s,t}$ map the set
   $\lbrace x_0,\ldots,x_{20}\rbrace$ onto itself, and they are the only orthogonal transformations of
   $\mathbb{R}^3$ with this property.
4. The convex hull of $X$ is a polyhedron with 21 vertices, 57 edges and 38 triangular faces. Its
   faces are the triangles with the corners $x_i,x_j,x_k$ for the 38 triples $(i,j,k)$ below, and
   its edges are the 57 sides of these triangles. Precisely: if a plane has all points of $X$ on
   one side and contains at least one of them, then the points of $X$ in the plane are a single
   point, or the two end points of an edge, or the three corners of a face; and every point, every
   edge and every face arises from such a plane.
5. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$.

The 38 triples of the faces are

```math
\begin{gathered}
(0,1,3),\ (0,1,4),\ (0,2,3),\ (0,2,4),\ (1,3,5),\ (1,4,7),\ (1,5,11),\\
(1,7,11),\ (2,3,6),\ (2,4,8),\ (2,6,12),\ (2,8,12),\ (3,5,9),\ (3,6,9),\\
(4,7,10),\ (4,8,10),\ (5,9,13),\ (5,11,13),\ (6,9,14),\ (6,12,14),\ (7,10,15),\\
(7,11,15),\ (8,10,16),\ (8,12,16),\ (9,13,19),\ (9,14,19),\ (10,15,20),\ (10,16,20),\\
(11,13,17),\ (11,15,17),\ (12,14,18),\ (12,16,18),\ (13,17,19),\ (14,18,19),\ (15,17,20),\\
(16,18,20),\ (17,19,20),\ (18,19,20).
\end{gathered}
```

The first property determines $p$. For the positive numbers $p_k$ the digits of $d_k$ are the first
100 decimal places, and $d_4,d_5,d_7$ are the negative numbers $p_4,p_5,p_7$ rounded down to 100
decimal places. By the second property every minimizer arises from $X$ by an orthogonal
transformation $U$ and a relabelling. So its symmetry group consists of the four transformations
$USU^{-1}$, where $S$ runs through the symmetry group of $X$, and its convex hull is a polyhedron with
the same edges and faces after the relabelling. By the fifth property the digits of $E_0$ are the
first 100 decimal places of the minimal energy.

`thomson_21_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib. In it `p₀ k` is the number $d_k$, and in the definitions below `p₁ k` is the number $c_k$.

```lean
theorem thomson_21_points :
    ∃ p : Fin 10 → ℝ,
      (∀ k, p₀ k < p k ∧ p k < p₀ k + 1 / 10 ^ 100) ∧
      (∀ q, IsCriticalPoint q ↔ q = p) ∧
      IsUniqueMinimizer (X p) ∧
      HasSymmetryGroupC2v (X p) ∧
      IsPolyhedron (X p) ∧
      E₀ < E (X p) ∧ E (X p) < E₀ + 1 / 10 ^ 100
```

The configuration and the first property are the following definitions of the same file. Here
`!₂[x, y, z]` is the vector with the coordinates $(x,y,z)$, `![x₀, …, x₂₀]` is the family with these
entries, `Function.update p k t` is the point `p` with its coordinate `p k` replaced by `t`, and
`HasDerivAt f 0 a` says that the function `f` has the derivative $0$ at `a`.

```lean
def direction (x y z : ℝ) : Point :=
  (1 / √(x ^ 2 + y ^ 2 + z ^ 2)) • !₂[x, y, z]

def X (p : Fin 10 → ℝ) : Fin 21 → Point :=
  ![direction 0 0 1,
    direction 0 (p 0) 1, direction 0 (-p 0) 1, direction (p 1) 0 1, direction (-p 1) 0 1,
    direction 1 (p 2) (p 3), direction 1 (-p 2) (p 3),
      direction (-1) (p 2) (p 3), direction (-1) (-p 2) (p 3),
    direction 1 0 (p 4), direction (-1) 0 (p 4), direction 0 1 (p 5), direction 0 (-1) (p 5),
    direction 1 (p 6) (p 7), direction 1 (-p 6) (p 7),
      direction (-1) (p 6) (p 7), direction (-1) (-p 6) (p 7),
    direction 0 (p 8) (-1), direction 0 (-p 8) (-1),
      direction (p 9) 0 (-1), direction (-p 9) 0 (-1)]

def IsCriticalPoint (p : Fin 10 → ℝ) : Prop :=
  (∀ k, |p k - p₁ k| ≤ 1 / 10 ^ 6) ∧
    ∀ k, HasDerivAt (fun t => E (X (Function.update p k t))) 0 (p k)
```

The third and the fourth property are the following definitions. In the first two `signChange s t` is
the map $S_{s,t}$, and `IsSymmetry f Z` says that `f` maps the set of the points of `Z` onto itself.
In the other two `edges` and `triangles` are the lists of the 57 pairs and of the 38 triples, and
`inner ℝ u p` is the inner product. Lean numbers the points from 0 to 20 and the coordinates from 0
to 2, as above.

```lean
def signChange (s t : ℝ) (v : Point) : Point :=
  !₂[s * v 0, t * v 1, v 2]

def HasSymmetryGroupC2v (Z : Fin 21 → Point) : Prop :=
  (∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → IsSymmetry (signChange s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z →
      ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ⇑U = signChange s t

def IsFace (Z : Fin 21 → Point) (S : Set (Fin 21)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

def IsPolyhedron (Z : Fin 21 → Point) : Prop :=
  ∀ S : Set (Fin 21), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_21_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

The energy has a global minimizer $Y$, by compactness, and $Y$ satisfies the equations of
equilibrium. The proof shows first that the convex hull of $Y$ is one of three triangulations, then
that $Y$ lies close to one of ten explicit configurations, and finally that it is $X$ up to an
orthogonal transformation and a relabelling.

The difficulty of the case $N=21$ is that $X$ lies in a shallow valley of the energy. Numerically, a
second copy of $X$ with other labels is only $0.107$ away, measured as the distance of the two
configurations in $\mathbb{R}^{63}$, and the stationary configuration between the two copies has an
energy that is only $6.3\cdot10^{-6}$ above the minimum. So a single comparison with $X$ does not
suffice, and the proof ends with a chain of ten neighbourhoods.

* **Distances.** Lower bounds for sums over all pairs of points, which come from spherical harmonics,
  are combined with the equations of equilibrium. They show that any two points of $Y$ have a
  distance of more than $0.63$, that every supporting plane of the convex hull has a distance of more
  than $0.78$ from the centre, and that two points at a distance of at most $1.02$ are always joined by
  an edge of the convex hull.
* **The convex hull as a triangulation.** The convex hull of $Y$, with its faces cut into triangles
  where necessary, is a triangulation of the sphere with 21 vertices, 57 edges and 38 faces. Its
  edges have a length of less than $1.2516$, every cycle of three edges bounds a face, and every
  vertex has at least four neighbours.
* **An energy bound for a triangulation.** For a fixed triangulation the energy is at least a sum
  over the faces, in which the term of a face depends only on its three sides. The angles at every
  vertex add up to $2\pi$, and multipliers for these equations and for the harmonic sums make the
  bound strong enough. The terms are bounded from below on a grid.
* **Classes and search.** Let $n_4$ and $n_7$ be the numbers of the vertices with four and with seven
  neighbours. The bound excludes every triangulation with a vertex that has eight or more neighbours,
  and all pairs $(n_4,n_7)$ except the fifteen with $n_4\le4$ and $n_7\le2$. A search builds the
  triangulations of these fifteen classes face by face. Lean does not trust the program that found
  the steps: the kernel repeats every step. The result is a list of 29,923 triangulations that
  contains the triangulation of every minimizer.
* **Single triangulations.** The energy bound with data that depend only on one of nine labels of
  each vertex leaves 130 triangulations of the list. Bounds that are made for a single triangulation
  exclude 127 of these; some of them distinguish whether certain edges are longer or shorter than
  $1.02$. Three triangulations remain, one of which is that of $X$.
* **From three triangulations to twenty boxes.** If $Y$ has one of these three triangulations, then
  after a relabelling it lies in one of 20 boxes. A box prescribes an interval for each of the 210
  inner products $\langle y_i,y_j\rangle$.
* **Four-point certificates.** For every box a certificate with sums of squares of polynomials, each
  of which involves at most four of the points, shows that a minimizer in the box is close to one of
  ten explicit configurations, which we call the tables. After a rotation and a relabelling it lies
  in an explicit ball around this table.
* **The ten balls.** The tables have a fixed order, and a minimizer in the ball of one table is
  congruent to $X$ or lies in the ball of an earlier table. To prove this, the ball is divided along the
  three directions in which the energy changes least. This gives 3,804 cells for the ten tables. In
  every cell a quadratic lower bound of the energy, which follows from the equations of equilibrium,
  makes the cell smaller until it lies in the ball of an earlier table or in the ball of radius $1/25$
  around a copy of $X$. A separate comparison shows that every minimizer in the ball of radius $1/25$
  around $X$ is congruent to $X$.
* **The configuration $X$.** On the box of the first property the energy is a strongly convex
  function of the ten parameters. So it has only one critical point there, and interval arithmetic
  with integers gives the 100 decimal places. The symmetry group and the faces of the polyhedron
  follow from finite computations of the same kind.

The finite parts are certificates: exact data on which the Lean kernel evaluates a checker, with a
theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The lemmas before the
  theorem translate the definitions of the statement into those of the library `T21`: `X_eq` and
  `E_eq` for the configuration and the energy, `isCriticalPoint_iff` for the critical point,
  `hasSymmetryGroupC2v` for the symmetry group and `isPolyhedron` for the polyhedron.
- [LeanCode/T21/End.lean](LeanCode/T21/End.lean): the end of the proof. `T21.thomson21` is the
  theorem without the polyhedron, in the notation of the library; its statement `T21.Thm21` is in
  [LeanCode/T21/RefStatement.lean](LeanCode/T21/RefStatement.lean). The file
  [LeanCode/T21/OfBall.lean](LeanCode/T21/OfBall.lean) shows how the parts fit together
  (`T21.thomson21_of_ball`).
- [LeanCode/T21/Interface.lean](LeanCode/T21/Interface.lean) and
  [LeanCode/T21/KnownAll.lean](LeanCode/T21/KnownAll.lean): the statements on the distances and on the
  convex hull of a minimizer, named `T21.S07` to `T21.S24c`, and the theorem `T21.known`, which
  collects them. The least distance is in [LeanCode/T21/TwoS07.lean](LeanCode/T21/TwoS07.lean), the
  distance of the supporting planes in [LeanCode/T21/TwoS19.lean](LeanCode/T21/TwoS19.lean), and the
  cycles of three edges in [LeanCode/T21/TwoS15.lean](LeanCode/T21/TwoS15.lean).
- [LeanCode/T21/FaceHull.lean](LeanCode/T21/FaceHull.lean): the energy bound for a triangulation
  (`T21.Face.hull_bound`).
- [LeanCode/T21/EightAll.lean](LeanCode/T21/EightAll.lean) and
  [LeanCode/T21/ClassCover.lean](LeanCode/T21/ClassCover.lean): no vertex has more than seven
  neighbours (`T21.C8.seven`), and every class is excluded or belongs to the fifteen classes of the
  list `T21.srch7` (`T21.cover`).
- [LeanCode/T21/GenRun.lean](LeanCode/T21/GenRun.lean) and
  [LeanCode/T21/GenWRun.lean](LeanCode/T21/GenWRun.lean): the search is sound (`T21.Gen.runs_sound`,
  `T21.GenW.runs_sound`).
- [LeanCode/T21/HullCertNine.lean](LeanCode/T21/HullCertNine.lean) and
  [LeanCode/T21/HullCertPTree.lean](LeanCode/T21/HullCertPTree.lean): the test with nine labels
  (`T21.HC9.nine_none`) and the distinction of long and short edges (`T21.HC1.tree_sound`).
  [LeanCode/T21/HullPlug.lean](LeanCode/T21/HullPlug.lean) combines the results: only three
  triangulations remain (`T21.hulls_rest`).
- [LeanCode/T21/NearRows.lean](LeanCode/T21/NearRows.lean): a minimizer with one of the three
  triangulations lies in one of the 20 boxes (`T21.Near.near`). The list of the boxes is `T21.Dom.all`.
- [LeanCode/T21/QuadAll.lean](LeanCode/T21/QuadAll.lean): a minimizer in one of the boxes is close to
  one of the ten tables (`T21.Quad.quad`). The tables are in
  [LeanCode/T21/BallTab.lean](LeanCode/T21/BallTab.lean).
- [LeanCode/T21/CellEntries.lean](LeanCode/T21/CellEntries.lean),
  [LeanCode/T21/BallLeaves.lean](LeanCode/T21/BallLeaves.lean) and
  [LeanCode/T21/BallAll.lean](LeanCode/T21/BallAll.lean): the way into the balls (`T21.Glue.entry`), the
  theorem that treats one ball by its cells (`T21.Start.ball_of_leaves`), and the ten balls together
  (`T21.ball_all`).
- [LeanCode/T21/EndBall.lean](LeanCode/T21/EndBall.lean): a minimizer whose distance from $X$ is at
  most $1/25$ is congruent to $X$ (`T21.Ref.end_ball`).
- [LeanCode/T21/RefMain.lean](LeanCode/T21/RefMain.lean) and
  [LeanCode/T21/RefRoot.lean](LeanCode/T21/RefRoot.lean): the critical point with the 100 decimal
  places of $p$ and the energy (`T21.S06_proof`) and its uniqueness (`T21.Ref.critical_unique`).
- [LeanCode/T21/Minimizer.lean](LeanCode/T21/Minimizer.lean) and
  [LeanCode/T21/Stationary.lean](LeanCode/T21/Stationary.lean): existence of a minimizer
  (`T21.exists_minimizer`) and the equations of equilibrium at a minimizer
  (`T21.stationary_of_minimizes`).
- [LeanCode/T21/RefGroup.lean](LeanCode/T21/RefGroup.lean): the symmetry group. The four maps permute
  the points (`T21.Ref.sym_preserves`), and no further orthogonal transformation does
  (`T21.Critical.symmetries`).
- [LeanCode/T21/ShapePolyhedron.lean](LeanCode/T21/ShapePolyhedron.lean): the polyhedron.
  `T21.Shape.polyhedron` proves the statement on the faces for all $p$ with $|p_k-c_k|\le10^{-5}$ for
  $k=0,\ldots,9$. It uses no certificate.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem, with the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: checkers and their soundness theorems (`CAP`), two elaborators for numerals and for checkers without loops (`CAPNumeral`), and the proof for 21 points (`T21`): 509 modules with definitions, soundness theorems and analytic arguments. |
| [Certificates](Certificates) | The data of the certificates: 5,283 further modules of the library `T21`, stored in 38 compressed archives (303 MB), the list of the SHA-256 of all modules, and the program that unpacks them into `LeanCode/T21`. |
| [Visualization](Visualization) | The animation above, an SVG file of 181 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the certificates and to compile both showcase
files with everything that they import, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` writes the 5,283
data modules into `LeanCode/T21` and compares all 5,792 modules of the three libraries with the
SHA-256 values of [Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3
only. The unpacked modules need 0.65 GB of disk space and the `.lake` directory, without Mathlib, 12
GB.

`lake build` compiles 5,792 modules of this repository and the two showcase files on top of Mathlib,
in about 13.5 hours of CPU time. `LEAN_NUM_THREADS` is the number of modules that are compiled at a
time. The largest module, `T21.BallZ`, needs 12.4 GB of memory, and every other module of the
libraries less than 6 GB. So one module at a time needs a machine with 16 GB of memory, and four at
a time need 32 GB. These figures are from a build in stages on a computer cluster. A process also
keeps thousands of files of Mathlib open, so that the limit of the system for open files can bound
the number of modules that can be compiled at a time.

The command `#print axioms` at the end of [Showcase_WithProofs.lean](Showcase_WithProofs.lean) lists
the axioms that the proof uses, and the build fails if they are not the three standard ones. The
program `leanchecker` of Lean has sent the compiled modules of the libraries through the kernel once
more, in about 18.6 hours of CPU time, and accepted all of them.

## The reference proof

An earlier computer-assisted proof of the theorem, with programs that verify its own certificates,
preceded the formalization. It is in the repository
[Thomson-21-Points](https://github.com/lukasliehr/Thomson-21-Points/tree/dde7179dc437aa8aecfa7c821d581a8878a93146) of Lukas Liehr. It starts from a
list of 36,356,611 triangulations, which a program generates, and excludes all but 25 of them. The Lean
proof does not use this list or any of the programs: the search in the kernel of Lean takes its place.
The end of the proof follows the earlier one: it leads from the last triangulations to boxes and then to
small balls. The ten tables, most of the boxes and most of the four-point certificates were converted
from an earlier version of that repository, some of the certificates after a new computation; the
certificates for the ten balls are new.
