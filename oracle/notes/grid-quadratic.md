# The quadratic grid scale

## Formal order theorem

For $f(x)=1/2+x$, let $m_G^-$ and $m_G^+$ denote the least and greatest
occupied counts among exact grid minimizers. For every fixed $D>0$,
[Quadratic](../lean/GridMiddle/Quadratic.lean) proves that there is a
$c_D>0$ and a sequence of measurable events of probability tending to
one on which, simultaneously for every integer $G\ge Dn^2$,
$$
m_G^-\ge c_D n^{2/3}.
$$
The constant is fixed before choosing a failure probability. Moreover
for all sufficiently large $n$ and every such $G$,
$$
(c_D/2)n^{2/3}\le \mathbb E m_G^-\le\mathbb E m_G^+\le C n^{2/3}.
$$
The upper bound uses [expected_gridSup_upper](../lean/Count/Upper.lean),
which even bounds the expectation of the supremum. Markov therefore
gives tightness on the upper side. The [regression](../lean/GridMiddleCheck.lean)
sets $D=1$ and $G=n^2$. Taking $D=d/2$ also works for any deterministic
sequence with $G/n^2\to d>0$.

### Why a bounded number of crossings suffices

The [original proof](../lean/Count/LowerScale.lean) requires a grid
fine enough that any two robust crossings in one cheap bin force a
profitable split. This fixes a large lower cutoff on $G/n^2$.
[Multiplicity](../lean/GridMiddle/Multiplicity.lean) keeps the original
crossing margin $\beta/n$ but lets the required distance to each bin
endpoint depend on the mesh.

Set $k=3/D$ and $A=12\sqrt{k}$. For $G\ge Dn^2$ and $Dn\ge12/\beta$,
$3/G\le k/n^2$ and $4k/n^2\le\beta/n$. In a bin $[l,r)$ whose loss
times $n$ is at most $3/4$, the fitted height is at most three.
Between any two robust crossings $u<v$ the grid crossing lemma gives a
site $x$ with fitted minus empirical left CDF in $[k/n^2,2k/n^2]$,
and $v-u\ge\beta/(3n)$. If $u-l,r-v\ge A/(6n)$ then
$2k=A^2/72$ makes the split gain strictly positive, a contradiction.

Thus there is at most one interior crossing. Each end interval can
hold at most $\lceil A/(2\beta)\rceil$ crossings by spacing. Assign
overlap to the left end first. This proves the multiplicity bound
$$
1+2\left\lceil\frac{6\sqrt{3/D}}{\beta}\right\rceil.
$$
The existing block frequency theorem supplies order $n^{2/3}$
crossings. The division by this multiplicity works for all eligible
grids and all fits on one event. As $D\downarrow0$ it pays a factor
of order $D^{1/2}$. The conjectured factor is $D^{1/5}$, so this proof
does not close the intervening subquadratic range.

## The two extremal counts

[Equal-height splits](grid-ties.md) extends the conditional phase argument
to the greatest count. For the ramp and fixed $G/n^2\to d>0$, it gives
different leading counts exactly on $0<d<27/8$. The greatest count reaches
the free value at $27/16$. This extension awaits review.

## A kink in the proposed sharp limit

**Paper deduction, conditional on [Claim 2](grid-phase.md) and the
[return branch](return-branch.md).** This is separate from the Lean
order theorem. For $G/n^2\to d>0$, write $J(d)$ for the proposed limit
of $m_G^-/n^{2/3}$ and $q=q_{\rm lin}$. With $a=1/2+x$ and $z=d/a^3$,
$$
J(d)=\kappa\int_{1/2}^{3/2} a^{1/3}q(d/a^3)\,da
=\frac{\kappa d^{4/9}}3\int_{8d/27}^{8d}q(z)z^{-13/9}\,dz.
$$
A continuous local curve in the [original conjecture](grid-count-conjecture.md)
would replace $\kappa q$ by a continuous $F$. This would make $J$ continuously
differentiable for $d>0$ by the fundamental theorem of calculus.

At $d_0=27/16$ the lower integration endpoint crosses $1/2$ and the
upper one is already in the constant branch. The two formulas on either
side give, up to null sets, with $p=e^{-1}$,
$$
q(1/2+)-q(1/2-)=p^2(1-p)^2/2.
$$
The integral is continuous. Its moving lower endpoint gives
$$
J'_+(d_0)-J'_-(d_0)
=-\frac{\kappa(3/2)^{4/3}}{3d_0}\frac{p^2(1-p)^2}{2}
\approx-0.00917074\,\kappa.
$$
The value assigned at the tie itself has no effect. Thus even for
this one density a continuous local factor cannot reproduce all the
predicted integrated limits. Allow jumps in the local factor.

At $d=1$ the local resolution ranges from $8/27$ to $8$. The explicit
branches above $1/3$ leave only $x\in(\sqrt[3]{3}-1/2,1]$ unevaluated
in closed form. The order result does not identify the limiting constant.
