# A second stationary point inside the larger comparison region

This optional corollary uses [the local theorem](PROOF.md). Run
`python3 -B midpoint.py` to check its extra inequalities with python-flint.
The argument proves existence of a distinct, higher-energy stationary
configuration. Its Hessian index and uniqueness are left open.

Use the same involution $\tau$, reflection $O$ and normalized table $P$.
The orthogonal map $J(B)=(\tau B)O$ is an involution preserving energy.
Let $T$ be the integer matrix in `midpoint.txt`. Normalize the rows of
$T+J(T)$ separately to obtain $B_0$. The normalization commutes with $J$,
so $J(B_0)=B_0$. In particular the products at $(0,2)$ and $(1,5)$ coincide.
The verifier gives

$$
 \|B_0-P\|_F<0.054,\quad \|g(B_0)-g(P)\|>0.1417,\quad
 0.00000627592<E(B_0)-E(P)<0.00000627593 .
$$

Minimize energy over the compact set of fixed points of $J$ satisfying
$d(B,X_*)\le0.101$. The trial above is feasible. At every such point
$d(\tau B,X_*)=d(B,X_*)$, and $d(B,P)<0.10199$ by the local theorem.
On the distance boundary the excess energy is at least
$0.0008(0.101)^2>0.000006276$, exceeding the trial excess since
$E(P)-E(X_*)<10^{-200}$. A minimizer $B_s$ is therefore interior
relative to the fixed set and has no collision.

The spherical gradient at $B_s$ is fixed by $J$ since energy is invariant.
If nonzero, a small step against it followed by row normalization stays
fixed and decreases energy. Thus $B_s$ is stationary without imposing any
symmetry on the variations. The triangle inequality and
$d(X_*,\tau X_*)>0.106$ give $d(B_s,X_*)>0.053$. In particular

$$
 0.000002247<E(B_s)-E(X_*)<0.000006276 .
$$

This rules out a claim of unique stationarity in the large ball. It also
quantifies a limitation for exterior comparisons. On any domain containing
$B_0$, every lower bound for $E(B)-c\|g(B)-g(P)\|^2$, $c\ge0$, is at most
$E(P)+0.00000627593-c(0.1417)^2$.
