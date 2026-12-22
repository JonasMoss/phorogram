# Two principles for sharp irregular histograms

The [local count rule](local-count-rule.md) removes clipping in the
nested H2 construction and treats left and right symmetrically.

These are written arguments, not formalized proofs. Throughout, $D$ is
the unit interval, the positive half-line or the line. Grids have finite
positive cell lengths, possibly countably many cells. Put $g=f'$,
$r=n^{1/3}$ and
$$
J(u)=\int_D[g^2/(12u^2)+fu],\qquad
C(f)=\frac{3}{2\,6^{1/3}}\int_D|fg|^{2/3}.
$$
The pointwise infimum gives $C(f)$, with boundary optima understood as
limits. Hölder bounds the integral by $\|f\|_1^{2/3}\|g\|_2^{2/3}$.
The [bounded](optimal-placement.md) and [unbounded](unbounded-support.md)
deterministic arguments give the same scaled oracle limit.
For a grid $P$ also denoting projection onto its cell constants,
write $w_P(x)$ for the cell width and $Q=1/(rw_P)$.

## 1. Selection among grids, even on infinite domains

**Lemma.** Consider $J_n\le\log n$ candidate grids independent of
the sample used to score them, with $1/L\le Q\le L$ for $L=2\log n$.
They may be random. Each of two independent scoring samples has size
$l\gtrsim n^{9/10}$. Let $N\sim n$ denote the sample size for final
counts and $R_N(P)$ the fixed-grid MISE. For empirical measures $A,B$
on the scoring samples use
$$
S(P)=-(1+1/N)(A\otimes B)K_P+A(1/w_P)/N,\qquad
K_P(x,y)=\sum_{I\in P}1_I(x)1_I(y)/|I|.
$$
Then minimizing the score selects a grid with expected fixed-grid
risk within $o(r^{-2})$ of the expected minimum. With independent final
counts this is the actual MISE statement.

**Proof.** Condition on the candidates. The score has mean
$R_N(P)-\|f\|_2^2$. Compare every score with the first. The two linear
parts of the kernel contrast have standard deviations bounded by
$O_f(L/(r\sqrt l))$ by cell Poincaré, since $f$ is bounded and the
two projections differ by at most $2L\|g\|_2/r$ in norm. For the
degenerate part use the probability-weighted bound
$$
E K_P(X,Y)^2=\sum_I p_I^2/|I|^2
\le rL\|P f\|_2^2\le rL\|f\|_2^2 .
$$
Here $X,Y$ are independent. Double centering is an orthogonal projection,
and centered pairs sharing just one observation are uncorrelated. Thus
the contrast's degenerate term has standard deviation $O_f(\sqrt{rL}/l)$.
The last linear term costs $O(rL/(N\sqrt l))$.
Multiplying the sum of these bounds by $r^2 J_n$ gives $o(1)$.
Twice the maximum contrast error bounds the regret. No bin-count or
tail-mass assumption enters. Only occupied cells are needed for scoring.

### Corollary A. The three-block rule attains the oracle for all H1 densities

Use three independent blocks of size $\lfloor n^{9/10}/6\rfloor$,
and the remaining $N$ observations for final counts. On block one
form the ordinary pilot heights $F$ on cells of width $1/b$ anchored at
zero with $b\asymp l^{1/5}$ an integer. Use forward height slopes $D_b$
(repeat the last slope on the unit interval). For $1\le j\le\lfloor\log n\rfloor$
clip $(D_b^2/(6(F+\rho_b/j)))^{1/3}$ to $[1/j,j]$, where $\rho_b$
is the cell average of a bounded continuous positive integrable function
such as $1/(1+x^2)$, or 1 on the unit interval. Subdivide each pilot
cell equally into $\lceil r q/b\rceil$ children for that clipped value
$q$. Use blocks two and three for the lemma. Using $N^{1/3}$ instead
of $r$ in the construction has the same limit.

On every domain $E\|D_b-g\|_2^2=o(1)$ by the triangular averaging
argument of the [regular proof](regular-unbounded.md) and the sampling
bound $O(b^3/l)$ from the first-difference operator. Also
$E\|F-f\|_2^2=O_f(b^{-2}+b/l)$. For fixed $j$, $Q$ tends locally in
measure on sample times space to the corresponding population formula
$u_j$ since $0\le Q-q\le b/r$. For any slope $d$ constant per final cell,
subtracting a line on each cell gives
$$
\left|r\|f-Pf\|_2-\|d/(\sqrt{12}Q)\|_2\right|
\le\|(g-d)/Q\|_2. \tag{1}
$$
Use $d=D_b$, then replace it by $g$ in the proxy. For fixed $j$ the
resulting scaled expected bias and variance converge to $J(u_j)$
in sum, by domination with a constant times $g^2+f$ and
$r^2/N\sim1/r$. This domination works on infinite domains.
As $j\to\infty$, the true costs tend pointwise to the infimum
and are dominated by $g^2/12+f+\rho$ by comparing the regularized
objective with 1. Dominated convergence gives $J(u_j)\to C(f)$.
The selection lemma and deterministic lower bound finish the proof.

### Corollary B. A full-sample H1 existence theorem

There is even a direct full-sample alternative. Enumerate deterministic
positive rational step intensities with finitely many rational breakpoints,
constant outside a compact interval on each tail. They satisfy
$\inf J=C(f)$: first clip the pointwise optimizer to $[1/j,j]$,
dominate by comparison with 1, then approximate in $L^1((f+g^2)dx)$
on that range. Include 1 first. At size $n$ use the first
$\lfloor\log n\rfloor$ entries whose values lie in $[1/\log n,\log n]$.
Take pilot width $1/b$ with $b\asymp n^{1/5}$, sample each intensity
at cell midpoints and subdivide as above. Every fixed candidate
attains its $J$ limit by (1) with deterministic population slopes.
Score on two halves with $N=n$, then count **all** observations.

Indeed the lemma controls fixed-grid risk. To transfer to actual loss
let $Y_i=1_{I(X_i)}/|I(X_i)|-Pf$ as an $L^2$ vector for a fixed grid.
Its covariance has trace $\le rL$ and operator norm $\le\|f\|_\infty$
by Jensen. In $S=n^{-1}\|\sum Y_i\|^2$ the diagonal average has
standard deviation $O_f(rL/\sqrt n)$ and the off-diagonal term
$O_f(\sqrt{rL})$ by degeneracy and the trace of squared covariance.
Summing over the list gives $E\max|S-ES|=o(r)$.
Pathwise orthogonality transfers both bounds to selected actual loss.
This existence construction may approximate slowly.

## 2. Full reuse for a local plug-in via conditioning

**Theorem.** For every $H^2(D)$ density the following single-sample
rule has scaled MISE tending to $C(f)$. Use $b\asymp n^{1/5}$,
$\delta=n^{-1/10}$, and the preceding histogram heights and forward
slopes from all observations. Let $Z$ be the mean of the two heights
in the slope contrast for each block. Minimize
$$
D_b^2/(12q^2)+Zq,\qquad \delta\le q\le1/\delta.
$$
Use the clipped cube root, with the lower end for zero slope.
Subdivide into $\lceil rq/b\rceil$
equal cells and fill from those same observations. This is a nested
alternative to the simulated global quantile rule.

**Proof.** The pilot bounds above improve to
$E\|D_b-g\|_2^2=O_f(b^{-2}+b^3/n)$ by averaging differences of $g$
over distances at most $2/b$ and Cauchy–Schwarz with bounded overlap.
Thus (1) has mean-square error $o(1)$ since $Q\ge\delta$.
Also $E\|F-f\|_1\to0$ by the local $L^2$ bound and controlling exterior
mass by the expected pilot mass outside each compact core.

The same $L^1$ consistency holds for $Z$ by translation continuity
and the same tail estimate. Define $c(d,z)=3|dz|^{2/3}/(2\,6^{1/3})$.
Pointwise,
$$
c(D_b,Z)\le D_b^2/(12Q^2)+ZQ
\le c(D_b,Z)+(\delta+b/r)Z+\delta^2 D_b^2/12.
$$
Clipping below only increases the variance term, clipping above only
increases the bias term and rounding only increases the variance term.
Holder on sample times space gives $c(D_b,Z)\to c(g,f)$ in $L^1$,
using the $L^2$ slope and $L^1$ height convergences. Thus the proxy
cost converges in $L^1$ to the optimal integrand. In particular the
proxy bias has bounded integral in expectation, so (1) transfers
squared bias at $o(1)$ cost by Cauchy-Schwarz. Furthermore $FQ-ZQ$
tends to zero in $L^1$: it equals $(F/Z-1)ZQ$ with zero contribution
at $Z=0$, the ratio error is bounded by 1 and tends locally in measure
to zero where $f>0$, and the dominating proxy cost has an integrable
limit vanishing elsewhere.

Condition on all coarse counts. Within each coarse cell $B$ of mass
$p_B>0$, child counts are multinomial with conditional probabilities
$\pi_i=p_i/p_B$. Write $l_B$ for the number of children. The conditional
mean on child $i$ is $(N_B/(np_B))P f$. The scaled integrated conditional
variance is exactly
$$
\sum_B (N_B/n)Q_B(1-\sum_{i\subset B}\pi_i^2).
$$
Zero-mass blocks contribute zero. Its difference from $\int FQ$ tends
to zero in expectation: for each $x$ with $f(x)>0$, continuity gives
$\max_i\pi_i\le 2/l_B$ eventually in its block, uniformly in the
pilot, and $\min l_B\ge r\delta/b\to\infty$. The variance correction
is dominated by the proxy cost, which converges in $L^1$ to a fixed
integrable function vanishing where $f=0$.

The conditional mean differs from $Pf$ by a blockwise multiple
of $Pf$, hence orthogonally to the projection bias. Using
$\int_B(Pf)^2=p_B^2 rQ_B\sum_i\pi_i^2$, its scaled expected squared
difference is exactly
$$
\sum_{B:p_B>0} E\left[Q_B\frac{(N_B-np_B)^2}{n}\sum_i\pi_i^2\right].
$$
We show this vanishes even without any tail rate.

Write $F^0,Z^0,D^0$ for population versions. Outside probability
$O_L(n^{-L})$, simultaneously for all blocks,
$$
|F-F^0|\le C_L(\sqrt{F^0 t}+t),\qquad t=b\log n/n .
$$
Indeed for masses at least $n^{-2}$ use Bernstein and union bound
over at most $n^2$ blocks. For smaller masses the probability any
count reaches $k$ is at most $n^k\sum p_B^k/k!\le n^{2-k}/k!$,
so choose a sufficiently large fixed integer $k$ (the sum here is
restricted to the smaller masses).
On this event
$$
Q\le C_L\left[\delta+b/r+(b^2t)^{1/3}
+ (|D^0|^2/Z^0)^{1/3}\right]=:U,
$$
using $0/0=0$. Indeed if $Z^0\le C'_L t$ then $Z=O_L(t)$
and $|D_b|\le2bZ$. Otherwise $Z\ge Z^0/2$ and
$|D_b-D^0|\le C''_L b\sqrt{Z^0t}$.
Thus $F^0 U$ is bounded by a constant times
$o(1)F^0+|D^0 Z^0|^{2/3}$ since $F^0\le 2Z^0$.
This majorant converges in spatial $L^1$ to a multiple of
$|gf|^{2/3}$ by the same Holder argument.

Bound $\sum\pi_i^2$ by its deterministic supremum $v_B$ over
all subdivisions with at least $r\delta/b$ children. As above
$v_B\le1$ and $v_B\to0$ wherever $f>0$. Taking the unconditional
second moment of each count now bounds the good-event contribution by
$\sum_B U_B p_B v_B=\int F^0 U v_B\to0$. On the exceptional event
use $Q\le1/\delta+b/r$ and $\sum(N_B-np_B)^2/n\le4n$.
This proves the claim and hence the theorem.

## Scope

The arguments require neither finite total knot intensity nor a
probability distribution on knots. They concern risk. The nested
full-sample theorem uses two-cell average heights, hard clipping and
integer subdivisions. It does not cover crossing pilot boundaries,
the simulated boundary fit or the fixed $n^{-1/6}$ stabilization.
The exponents work whenever $b\to\infty$, $b^3\log n/n\to0$,
$\delta\to0$, $b/(r\delta)\to0$ and
$(b^{-2}+b^3/n)/\delta^2\to0$ with polynomially bounded inverse
floor. No claim of novelty or Lean verification is made.
