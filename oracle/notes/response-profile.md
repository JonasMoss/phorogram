# Optimal prices at exceptional scales

Conditional paper argument. Assume the inputs and estimates of the
[pressure comparison](response-window.md), including first-order
localisation. No curvature assumption and no exceptional set are
needed for the variational formula below. This is an asymptotic
formula involving one universal Brownian function. Evaluating that
function to the required precision remains a separate problem.

The [Lean comparisons](../lean/Penalised/FastResponseProfile.lean)
check unit-increment telescoping, subdivision, the regret from a
slope jump, the comparison after a price shift and the quadratic
bound at the predicted minimum. The limiting arguments below
remain on paper.

The [fine-noise argument](response-tubes.md) now proposes a proof of
condition (3) below. Its sufficiency gives the simpler explicit
optimal price even on sequences formerly excluded.

## A deterministic scalar problem for every width sequence

Use [the optimum notation](critical-optimum.md), including $T>0$,
$b=T/3$, $A>0$, $P=L+(11/3)\log L$, $s_*=2\log(A/(2b))$.
Let $F$ be the [unit Brownian pressure](response-dilation.md).
Define for positive prices $p$
$$
 j(p)=F'_-(p^{-1/2}),\qquad
 g(s)=bs+A e^{-s/2},\qquad
 \mathcal B_L=\frac{TL}{3}(P/L)^{2/3}F(P^{-1/2}).
$$
Concavity makes $j$ nondecreasing and right continuous, with $j(p)\to0$
by the homogeneous noise lemma. Define
$$
 G_L(s)=g(s)-\frac T2\sqrt L\, j(P+s),\qquad
 I_L=[s_*-1,\sqrt L].
$$

**Theorem.** For every admissible sequence,
$$
 \boxed{L\inf_{\lambda\ge0}R_n(\lambda)=
 \mathcal B_L+\min_{s\in I_L}G_L(s)+o(1).}                                \tag{1}
$$
The minimum exists by lower semicontinuity. For any minimiser
$m_L$, prices $P+m_L+\epsilon_n$ achieve $o(1/L)$ scaled regret
for sufficiently slowly decreasing $\epsilon_n\downarrow0$.
The small positive shift matters when the minimiser lies at a
downward jump. This is an existence statement with no explicit
rate for the shift.


**Proof.** For any fixed $0<\delta\le1$, along sequences with
$s\ge s_*-2$ and $s=o(\sqrt L)$ we have
$$
 G_L(s+\delta)-C\delta-o(1)
 \le L R_n(P+s)-\mathcal B_L
 \le G_L(s-\delta)+C\delta+o(1).                                  \tag{2}
$$
Here $C$ does not depend on $\delta$ and the remainders may.
Use the two tilt bounds of [the pressure transfer](response-pressure.md)
with $a=c_0\delta$ where $c_0>0$ is sufficiently small. In (2)
of the [window calculation](response-window.md#secants-in-the-tilt)
use the actual secant slope at each spatial point. The Taylor
error there is $O(a/L)+o(1/L)$ for fixed $a$, since the only
non-smooth term uses its exact secant. The corresponding two
price arguments of $j$ are $P+s$ and
$(P+s)(1+vk/L)$, $v=\pm a$, $k=f^{\gamma-\alpha}$.
Both lie strictly between $P+s-\delta$ and $P+s+\delta$.
The secant therefore lies between $j(P+s-\delta)$ and
$j(P+s+\delta)$, even at corners.

For clarity, after multiplication by $L$, the term involving
$F$ without a secant contributes
$$
 \frac{TL}3 ((P+s)/L)^{2/3} F((P+s)^{-1/2})
 = \mathcal B_L+bs+o(1).
$$
Indeed the change in $F$ costs $O(|s|/\sqrt L)$, and
$F(P^{-1/2})=3/2+O(L^{-1/2})$. The quadratic Taylor error costs
$O(s^2/L)$. The factor on the negative slope can be replaced by
$\sqrt L/2$ before integrating against $f^\gamma/r$, since the
error is $O((|s|+\log L)/\sqrt L)$. The correction from $-1/\lambda$
cancels the variance contribution $T$ up to $o(1)$.
The short loss contributes $A e^{-s/2}+o(1)$, using the upper
mark bound for $s\to+\infty$ and the good-bin Taylor calculation
with negligible exceptional loss. Finally $g$ has bounded derivative
on $[s_*-3,\infty)$, proving (2).

Every scalar minimiser satisfies $m_L\ge s_*$ since $g$ decreases
below $s_*$ and $j$ is nondecreasing. Also $m_L=o(\sqrt L)$ by
comparison with $s_*$ and uniform smallness of $j$ there.
Apply the upper bound in (2) at $s=m_L+\delta$.
For the reverse bound take true $o(1/L)$ near minimisers. By
[the one-sided result](response-window.md#one-sided-conclusion-for-every-sequence)
their offsets satisfy $\liminf s\ge s_*$ and $s=o(\sqrt L)$,
so $s+\delta\in I_L$ eventually. Apply the lower bound of (2).
Letting $\delta\downarrow0$ proves (1), and a diagonal choice
gives the assertion about shifted minimisers. Conversely for
any true near minimisers there are $\epsilon_n\downarrow0$ with
$G_L(s+\epsilon_n)-\min G_L=o(1)$ by the same diagonal argument.


## The exact obstruction

For a fixed admissible density and evaluation, consider **all**
admissible width sequences. The following assertions are equivalent.

1. Every sequence of $o(1/L)$ near minimisers has
   $\lambda-P=s_*+o(1)$.
2. For all real $p\to\infty$,
   $$
    \boxed{\sqrt p\, [j(p+1)-j(p)]\to0.}                          \tag{3}
   $$

Even the existence of near minimisers with the stated offset for
each width sequence implies (3). Conversely (3) makes *every*
sequence at the stated offset near optimal.

**Sufficiency.** Telescope unit intervals. For any offsets
$s,t\in I_L+[-1,1]$,
$$
 \sqrt L |j(P+s)-j(P+t)|\le o(1)(1+|s-t|)
$$
uniformly, since all arguments are asymptotic to $L$.
Thus scalar $o(1)$ near minima must have bounded offsets by the
positive linear growth of $g$ to the right. Strict minimality of
$g$ then forces $s\to s_*$. Use the converse after (2) for
true near minima. For a prescribed $s=s_*+o(1)$ use the upper
bound in (2), followed by $\delta\downarrow0$.

**Necessity.** Suppose instead that the left side of (3) exceeds
$\eta>0$ along $p_i\to\infty$. Fix a large integer $k$,
$h=1/k$. Partition each price interval into $k$ equal parts.
Some $[a_i,a_i+h]$ has
$$
 \sqrt{p_i}\,[j(a_i+h)-j(a_i)]\ge\eta h .
$$
Choose $L_i$ by $P(L_i)+s_*=a_i-h$, so $L_i\sim p_i$.
This is an admissible subsequence: take integers $n_i$ growing
sufficiently fast and $w_{n_i}=n_i^{-1/3}e^{-L_i/2}$, filling
other indices with any admissible polynomial widths. In fact for
any fixed $w_n=K n^{-\beta}$ in the permitted range one can
choose a subsequence with the required equality up to $o(1)$
since successive $P(L_n)$ increments tend to zero.

For $s=s_*+o(1)$ and fixed $\delta<h/4$, the lower comparison
in (2) sees $j$ at an argument below $a_i$. For the competitor
$s=s_*+3h$ the upper comparison sees it above $a_i+h$. Hence
the liminf of the scaled regret multiplied by $L$ at the claimed
offset is at least
$$
 (T/2)\eta h - [g(s_*+3h)-g(s_*)]-2C\delta .
$$
The square bracket is $O(h^2)$ since $g'(s_*)=0$. Choose $h$
small first and then $\delta$ small to obtain a strictly positive
gap. This contradicts even existence at that offset. Thus the
exceptional-set issue cannot be bypassed merely by weakening the
increment theorem to an argmin theorem. The example in the
[curvature note](response-curvature.md) violates (3) for an
abstract pressure. It says nothing definitive about this particular
Brownian $F$.


The [finite-count comparison](response-interlace.md) reformulates
(3) on a single finite horizon, and handles the effect of changing
the coarse Brownian increments there.

## A narrower upper window without excluding prices

The [translated-grid bound](critical-long.md#a-uniform-comparison-to-translated-regular-grids)
gives the quantitative estimate
$$
 0\le 3/2-F(\tau)\le C\tau^{4/3}\log^2(1/\tau),
 \qquad |j(p)|=O(p^{-1/6}\log^2 p).
$$
Indeed take integer horizon $M=\lceil\tau^{-4}\rceil$, with
$L=\tau^{-2}$ in that bound. Every chain here has $m\asymp M$
intervals, $q=1$ and mean squared error $E$ about one. The
deterministic excess per length is at least $cE$. By (3) of
the long draft, absorbing the fixed factor $2\sqrt6$ into constants,
the possible stochastic gain per length is bounded by
$$
 C\tau\sqrt{\log L}(M^{-1/2}+\log L\, E^{1/4}+L^{-3})
 +C\tau^2\log L
$$
simultaneously with failure $O(L^{-12})$. Use the unit-cell
oscillation bound for $Q$ and Cauchy–Schwarz on failures (the
per-length absolute supremum has bounded second moment).
Optimising the bound minus $cE$ gives the claimed order.
The finite-horizon correction is $O(1/M)$, and the unit grid
gives the other inequality. Concavity brackets the slope at
$\tau$ by secants to zero and $2\tau$, proving the second estimate.

Thus the scalar minimisers and all $o(1/L)$ near minimisers of
the original scaled risk satisfy
$$
 s=O(L^{1/3}\log^2 L).
$$
Indeed on $I_L$ this bounds the entire slope correction, whereas
$g(s)\ge bs$. Apply (1)–(2) and the one-sided lower bound.
This improves the upper window without proving (3).


The same estimate improves the [exceptional set bound](response-curvature.md).
On a dyadic interval indexed by $M=2^j$ the curvature mass
$m_j$ there is $O(M^{-1/6}\log^2 M)$. Taking
$\epsilon_j=1/j$ in that proof gives
$|E\cap[M,2M]|=O(M^{1/3}\log^3 M)$ and the same bound on
the number of covering intervals. The tilt argument is unchanged.

## A finite-horizon alternative to computing derivatives

For any fixed tolerance $0<a\le 1/4$ there is a prescription with
limsup regret at most $Ca$ in the units of (1). Take a grid of
step $a$ from $s_*-1$ up to $\sqrt L$. In $G_L$ replace $j(p)$
by the secant slope between $(p+a)^{-1/2}$ and $p^{-1/2}$ of
the **finite-horizon** pressure $F_M$ with $M=\lceil L^4\rceil$.
Choose a minimising grid point $m$ and use price $P+m+2a$.

Indeed replacing $F$ by $F_M$ costs $O(L^2/(aM))=o(1)$ in
the profile uniformly, by the $O(1/M)$ value estimate. With
exact $F$ the secant is between $j(p)$ and $j(p+a)$.
Consequently the new profile $\widetilde G_L$ satisfies
$$
 G_L(s+a)-Ca-o(1)\le\widetilde G_L(s)\le G_L(s)+o(1).
$$
These bounds and smallness of $j$ give $m=o(\sqrt L)$.
Round an exact scalar minimiser **up** to the grid. This increases
$G_L$ by at most $Ca$ since the correction is nonincreasing.
Thus (2) at $s=m+2a$ bounds the actual centred risk from above by
$G_L(m+a)+Ca+o(1)\le\min G_L+O(a)+o(1)$, proving the prescription.
Here the inputs still include the finite-horizon expected Brownian
minima. Numerical approximations to those values would need
uniform errors $o(a/L^2)$ to cost $o(1)$ in this comparison.
