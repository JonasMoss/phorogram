# Matching deterministic partitions for power bias

[FastMatchRate.lean](lean/Penalised/FastMatchRate.lean) proves the
matching construction from [§3 of the fast-width draft](notes/width-optimal-price.md#3-deterministic-bias-and-matching-constructions).
Names below are in `OracleCount.Penalised.Extreme.Fast.Bias`.

## Theorem `matching`

Fix a power $\alpha\ge0$ and $0<c_0\le c_1$. Use the
[power generator and bias normalization](PENALISED-PROFILE-LEAN.md).
Let $s=(g^2/f)^{1/3}$ and $M=\int_0^1 f^\alpha s$ with
$g=f'$ on the open pieces. For eventually positive $w_n$ suppose
$$
L=2\log(n^{-1/3}/w_n)\to\infty,\qquad nw_n/\log n\to\infty.
$$
Put $d=(n/L)^{1/3}$, $u=1/(dL^6)$ and
$e_n=\sqrt{\log L/L}+\sqrt{\log n/(nw_n)}$.

Under the regularity conditions below, there is one deterministic
$\varepsilon_n=o(e_n)$ such that eventually, for **every**
$c\in[c_0,c_1]$, there exists a partition $D$ with all widths at least
$w_n$ and strictly greater than $u$, satisfying
$$
\left|U-cM\right|\le\varepsilon_n,\qquad
\left|B-\frac{M}{12c^2}\right|\le\varepsilon_n .
$$
Here $U=d^{-1}\sum_{I\in D}\bar f_I^\alpha$ and
$B=d^2\sum_{I\in D}(\int_I\phi_\alpha(f)-|I|\phi_\alpha(\bar f_I))$.
The short-bin set is empty. When $M>0$, eliminating $c$ gives the
same limiting bias $M^3/(12U^2)$ as the lower estimate.

## Assumptions

`Regular` takes continuous $f$ on the real line, positive on the unit
interval, with $f^\alpha\le V$ and bounded interval-integrable $f^\alpha s$.
`Layout` takes a fixed finite partition $P$, integrable $s$ and uniform
width, speed and local variation controls.
[FastLayout.lean](lean/Penalised/FastLayout.lean) gives the following
sufficient conditions in `layout_of_holder`.

* Choose $b>0$ below the piece widths. On each piece either $f$ is
  constant with $g=0$ in the interior or $b\le s\le B_0$ there.
  The derivative identity holds on open pieces.
* On sloping pieces each of $f^\alpha,f^{\alpha-1},g^2,s$ satisfies
  $|F(x)-F(y)|^k\le H|I|$ on subintervals $I$ for some common positive
  integer $k$ and $H\ge0$. Use closed intervals for density powers and
  open intervals for slope factors. Each nonzero factor is bounded
  below by $b$.

These transformed bounds follow mathematically on the draft's finitely
many positive smooth pieces with slopes bounded away from zero. The Lean
input is the transformed bounds, with integrability supplied separately.

## Construction and estimates

[FastMatch.lean](lean/Penalised/FastMatch.lean) cuts each piece of positive
speed mass into $N=\lceil cd\int_p s\rceil$ equal increments of $\int s$.
The proof uses continuity of the primitive and induction on $N$.
Zero-mass pieces stay intact. With $R=1-1/L$, each slope bin satisfies
$R\le cd\int_I s\le1$ eventually.

[FastUpper.lean](lean/Penalised/FastUpper.lean) bounds the population gap
$F_I$ using the two curvature estimates and the value of $f$ at the
midpoint as an upper comparison. The key local estimate is
$$
R^4 (\int_I s)^2\int_I f^\alpha s
\le 12 F_I
\le R^{-4}(\int_I s)^2\int_I f^\alpha s .
$$

[FastAttain.lean](lean/Penalised/FastAttain.lean) sums these bounds and
charges at most one weight per flat piece. The resulting inequalities are
$$
RcM\le U,\qquad R^2U\le cM+\#P\,V/d,\qquad
R^6M\le12c^2 B,\qquad 12R^4c^2 B\le M.
$$
The final proof uses the common error
$(12c_1M+2\#P\,V+M/c_0^2)/L$.
These partitions are deterministic comparison objects. The stochastic
comparison with a fitted partition and the lower-price construction
inserting short bins require separate proofs.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedMatchCheck.lean` from the repository root.
