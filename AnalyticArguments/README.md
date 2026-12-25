# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof reduces an arbitrary global minimizer in three stages: its convex hull is one of three
triangulations, it lies close to one of ten explicit configurations, and it is the configuration $X$
of the theorem up to an orthogonal transformation and a relabelling. Each stage rests on
certificates and on analytic arguments.

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean). Section
  2 describes the steps of the proof, deduces the theorem from them, and explains what a certificate
  is.
* Section 3 shows that a minimizer exists and is in equilibrium. Section 4 treats the configuration
  of the theorem: the energy, as a function of the ten parameters, has one critical point in a small
  box, and the parameters and the energy have the stated 100 decimal places.
* Section 5 proves that a minimizer whose distance from $X$ is at most $1/25$ is congruent to $X$.
* Section 6 contains lower bounds for the energy from Legendre polynomials, with marked points and
  with the equations of equilibrium as additional identities. They show that all distances of a
  minimizer exceed $0.63$ and that every supporting plane of its convex hull has a distance of more
  than $0.77$ from the centre.
* Section 7 describes the convex hull of a minimizer as a triangulation with 21 vertices, 57 edges
  and 38 faces, and improves the bound $0.77$ to $0.78$. Every pair at a distance of at most $1.02$
  is an edge, every cycle of three edges is a face, every vertex has at least four neighbours, and
  an edge and the two points opposite to it satisfy simple inequalities.
* Section 8 bounds the energy from below by a sum over the faces of the triangulation. The function
  of a face depends on its three sides only and is bounded on a grid.
* Sections 9 and 10 apply this bound to all triangulations with given numbers of vertices of each
  degree. No vertex has a degree of eight or more, and 15 classes remain.
* Section 11 searches the triangulations of the 15 classes. The search builds a triangulation face
  by face; its soundness rests on a topological lemma. It gives 29,923 triangulations.
* Section 12 excludes all but three of them by bounds for single triangulations.
* Section 13 shows that a minimizer with one of the three triangulations lies in one of 20 boxes,
  which prescribe intervals for all inner products.
* Section 14 treats these boxes with certificates that are sums of squares on four points: a
  minimizer in a box is close to one of ten tables of points. Section 15 turns this into a bound for
  the distance after a rotation and a relabelling.
* Section 16 treats the balls around the ten tables, one after the other: a minimizer in one of them
  is congruent to $X$ or lies in an earlier ball. Section 17 completes the proof that $X$ is the
  only minimizer.
* Section 18 determines the symmetry group of $X$, and Section 19 the faces of its convex hull. The
  statement on the faces needs no stored certificate.
* Section 20 describes the Lean files and lists the statements and the certificates with their
  theorems.

The note states the finite parts of the proof as certificates: for each it says what is asserted, and
it names the Lean theorems. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
