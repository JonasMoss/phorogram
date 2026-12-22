# Initial spaces, null spaces and knot density

The [endpoint extension](endpoint-powers.md) treats additional singular
directions at either boundary, including unknown powers.

[Definitions](phorograms.md) · [Approximation on arbitrary meshes](phorogram-theorem.md) ·
[Polynomial spline constants](spline-knots.md)

The [order and initial space guide](recognizing-phorograms.md) gives a
test for when the local differential case below applies, starting from
the generator alone.

A knot changes the coefficient of one new translate. What can the model
already express before the first interior knot, and what remains to be
approximated? Here we separate these two questions from the estimation
of a pilot. All spaces live on $[0,1]$ with Lebesgue measure.

## 1. Three spaces

**Definition.** Use a one-sided generator $G$, an initial space
$\mathcal A$ containing the constants, and a partition
$0=t_0<\cdots<t_m=1$. Write
$$
 \mathcal N=\mathcal A+\operatorname{span}\{G|_{[0,1]}\},\qquad
 V_\tau=\mathcal N+\operatorname{span}\{G(\cdot-t_i):1\le i<m\}.
$$
The zero knot is included exactly once, in $\mathcal N$. Hence $\mathcal N$
is the space available without interior knots. Writing the model with
initial space $\mathcal N$ and only interior knots gives the identical
space. Fitting a density adds the separate requirements of nonnegativity
and integral one.

For a quadratic spline this reads
$$
 v(x)=a+bx+cx^2+\sum_{i=1}^{m-1}d_i(x-t_i)_+^2.
$$
Thus $\mathcal A=\operatorname{span}\{1,x\}$ and
$\mathcal N=\operatorname{span}\{1,x,x^2\}$. The raw dimension is
$m+2$. In distributions on the open interval,
$D^3v=2\sum_i d_i\delta_{t_i}$. A knot permits a jump in curvature,
of size $2d_i$. Any quadratic density, including $3x^2$, has zero
approximation error with a single span. Its empirical fit still has
sampling error.

**Proposition 1 (local differential case).** Let $L$ be a monic
constant-coefficient differential operator of order $s\ge2$ annihilating
constants. Suppose the right branch of $G$ solves $LG=0$ and its first
$s$ initial derivatives of orders $0,\ldots,s-1$ are
$(0,\ldots,0,c)$ with $c\ne0$. Choose $\mathcal A$ complementary to
$\operatorname{span}\{G\}$ in $\ker L$ and containing constants.
Then $\mathcal N=\ker L$, and $V_\tau$ consists exactly of the
$C^{s-2}$ functions that solve $Lv=0$ on each open cell.

**Proof.** Each translate satisfies these conditions. Conversely, subtract
the translate at each interior knot times the jump of $v^{(s-1)}$
divided by $c$. The remaining pieces match through order $s-1$, so
uniqueness for the homogeneous initial-value problem gives one global
solution. Equivalently, $Lv$ is a sum of point masses on the interior
knots. $\square$

| Right branch of $G$ | Basis of $\mathcal A$ | Basis of $\mathcal N$ | $L$ |
|---|---|---|---|
| $1$ (histogram) | $1$ | $1$ | $D$ |
| $x$ | $1$ | $1,x$ | $D^2$ |
| $1-e^{-x}$ | $1$ | $1,e^{-x}$ | $D^2+D$ |
| $x^2$ | $1,x$ | $1,x,x^2$ | $D^3$ |
| $1-\cos x$ | $1,\sin x$ | $1,\sin x,\cos x$ | $D^3+D$ |
| $1-(1+x)e^{-x}$ | $1,xe^{-x}$ | $1,e^{-x},xe^{-x}$ | $D(D+1)^2$ |

The histogram is the order-one exception where the zero knot duplicates
the constant. A choice of complement inside the same $\mathcal N$ does
not affect $V_\tau$. Changing $\mathcal N$ itself can matter at leading
order, as shown below.

## 2. The residual operator for a general smooth generator

Use precisely the integer-order assumptions of the
[approximation theorem](phorogram-theorem.md). Write $s=k+1\ge2$.
Assume $G\in C^s[0,1]$ on the right with
$G^{(j)}(0)=0$ for $j<k$ and $G^{(k)}(0)=c\ne0$.
The $k$-dimensional $\mathcal A\subset H^s$ contains constants and
its first $k$ traces at zero give an isomorphism onto $\mathbb R^k$.

**Definition (residual operator).** For $f\in H^s$ take the unique
$p_f\in\mathcal N$ matching $f^{(j)}(0)$ for $0\le j<s$.
Put $p_f=a_f+b_fG$. With causal convolution
$(K*w)(x)=\int_0^x K(x-t)w(t)\,dt$, define
$$
 T=I+(G^{(s)}/c)*,\qquad
 \mathcal L_{G,\mathcal A} f=T^{-1}(f-p_f)^{(s)}.
$$
Here $G^{(s)}$ denotes the ordinary derivative of the right branch.
The Volterra inverse is bounded by the convergent Neumann series
from the approximation theorem.

**Proposition 2 (meaning of the residual).** Let $J$ denote integration
from zero. Then
$$
 f=p_f+\frac1c G*(\mathcal L_{G,\mathcal A} f),
 \qquad \ker\mathcal L_{G,\mathcal A}=\mathcal N.
$$
If Proposition 1 applies then $\mathcal L_{G,\mathcal A} f=Lf$.

**Proof.** Taylor's integral formula yields
$T(x^k/k!)=G/c$ on $[0,1]$. Consequently $TJ^s w=G*w/c$.
Causal convolutions commute with $J^s$. Apply $J^s$ to the defining
equation and use the zero initial traces of $f-p_f$. The kernel follows
at once. In Proposition 1, acting on the representation with $L$ gives
the result since the causal extension satisfies $LG=c\delta_0$.
$\square$

Thus the residual is the continuous coefficient density that reconstructs
$f$ from translates, with a normalization invariant under rescaling $G$.
It can depend on the past of $f$. There need not be a fixed
finite-dimensional space of pieces on every cell.

**Example where the initial space matters.** Keep $G=x_+^2$ and replace
$x$ in the initial basis by $x+\alpha x^3$. The trace condition still
holds. Here $T=I$ and
$$
 \mathcal L_{G,\mathcal A} f=f'''-6\alpha f'(0).
$$
The order is unchanged, but the leading residual can change throughout
the interval. In contrast, replacing $x$ by $x+\alpha x^2$ leaves
$\mathcal N$ and the entire phorogram space unchanged.

## 3. A fixed-design theorem for the smooth one-sided class

**Theorem.** Under Section 2's assumptions, let $q$ be any fixed strictly
positive continuous function. For $r\to\infty$ take
$m=\max(1,\operatorname{round}(r\int q))$ equal-$q$-mass intervals.
Write $C_s=\int_0^1(B_s(t)/s!)^2\,dt$ for the
[Bernoulli spline constant](spline-knots.md). For each fixed $f\in H^s$,
$$
 r^{2s}\operatorname{dist}_2(f,V_\tau)^2
 \longrightarrow C_s\int_0^1|\mathcal L_{G,\mathcal A} f|^2 q^{-2s}.
 \tag{1}
$$
For a density $f$, set $r=n^{1/(2s+1)}$. The raw empirical least-squares
fit satisfies
$$
 r^{2s}\mathbb E\|\widetilde f-f\|_2^2
 \longrightarrow \int_0^1
 \left(C_s|\mathcal L_{G,\mathcal A}f|^2q^{-2s}+fq\right).
 \tag{2}
$$
The right side is an upper bound on the limiting upper scaled risk
after projection onto all densities. These are deterministic designs,
with $q$ fixed as $n$ increases. There is no estimation of $q$ in this
statement.

### Proof

**Polynomial comparison.** Put $h=1/r$. All widths are comparable
to $h$, with adjacent ratios tending uniformly to one. Let $S$ be the
full degree-$k$ polynomial spline space with simple interior knots,
and $S_0$ its subspace with traces of orders $0,\ldots,k-1$ zero at
zero. The latter has basis $(x-t_i)_+^k/k!$ for $0\le i<m$.
The identity for $T$ commutes with causal translations, so
$$
 V_\tau=\mathcal A+T S_0,\qquad
 f=a_f+T u,\qquad
 u=b_fc\,x^k/k!+J^s\mathcal L_{G,\mathcal A}f.
$$
In particular $u\in H^s$ with the lower traces zero and
$u^{(s)}=\mathcal L_{G,\mathcal A} f$. Both $T-I$ and $T^{-1}-I$
are compact on $L^2$ since the first is an integral operator with
square-integrable kernel and the second is $-T^{-1}(T-I)$.

For such $u$ both $S$ and $S_0$ have the same leading squared error
$h^{2s} C_s\int |u^{(s)}|^2q^{-2s}$. For $S$ this is the
[continuous fixed-intensity polynomial calculation](spline-knots.md)
with $y=x$. It holds for smooth functions of either sign since the bias
proof uses no density assumption. Extend it to $H^s$ by smooth
approximation and the bound $\operatorname{dist}(w,S)\le C h^s\|w\|_{H^s}$.

Here are details for the left boundary of $S_0$. For smooth $u$ the
Bernoulli construction in that calculation has left trace errors
$O(h^{s-j})$ for $0\le j<k$, since the integrated step derivative
matches the initial traces and interior repairs are to the right.
Correct them with the $k$ functions $((t_i-x)/h)_+^k$, $1\le i\le k$.
Their matrix of traces scaled by $h^j$ has uniformly bounded inverse
by the Vandermonde determinant and the width bounds. Thus the repair
has norm $O(h^{s+1/2})$. The lower bound follows from inclusion in $S$.
For extension to $H^s$, a uniform bound for $S_0$ follows directly
from orthogonality. If $z\perp S_0$, then $(J^s)^*z$ vanishes at every
partition endpoint and has $s$th derivative $(-1)^s z$. The repeated
Rolle argument on $s$ consecutive cells in the
[mesh proof](smooth-phorograms.md) bounds its norm by $C h^s\|z\|_2$.
The $x^k$ term is already in $S_0$. Duality gives
$\operatorname{dist}(u,S_0)\le C h^s\|u^{(s)}\|_2$.
Approximate $u^{(s)}$ by smooth functions and integrate with the
same initial data. This completes the polynomial comparison.

**Upper bound.** Write $P_E$ for orthogonal projection onto $E$.
The residual $e=u-P_{S_0}u$ is $O(h^s)$ in norm and $h^{-s}e$
converges weakly to zero. Indeed every fixed smooth function supported
inside $(0,1)$ can be approximated by $S_0$ by the preceding bound, and
these functions are dense in $L^2$. Compactness yields
$\|(T-I)e\|_2=o(h^s)$. Use $a_f+T P_{S_0}u$ as a competitor.

**Lower bound and the initial traces.** The best fit has the form
$v=a+Tw$ for $w\in S_0$, with $\|f-v\|_2=O(h^s)$.
Let $a_j$ be the basis of $\mathcal A$ with unit trace of order $j$
and other lower traces zero. Write $a-a_f=\sum_{j<k}\eta_j a_j$.
On the first cell $v-p_f$ is this combination plus a multiple of $G$.
Its norm on that cell is $O(h^s)$ since $f-p_f=J^s(f-p_f)^{(s)}$
there. On rescaling the first cell of length $H$ to $[0,1]$,
$a_j(Ht)/H^j$ and $G(Ht)/H^k$ converge uniformly to
$t^j/j!$ and $ct^k/k!$. The limiting Gram matrix is invertible. Hence
$$
 |\eta_j|=O(h^{s-j-1/2}).
$$
Also $T^{-1}a_j\in H^{j+1}$. Indeed
$a_j=J^j(1+J a_j^{(j+1)})$ and $T^{-1}$ commutes with integration.
The inverse applied to $1$ is in $H^1$ because
$T^{-1}1=1-JT^{-1}(G^{(s)}/c)$. By the
[lower-order polynomial approximation bound](fractional-phorograms.md),
$$
 \|(I-P_S)T^{-1}(a-a_f)\|_2
 \le C\sum_{j<k}|\eta_j|h^{j+1}=O(h^{s+1/2}).
$$
Since $P_S\to I$ strongly and $T^{-1}-I$ is compact,
$\|(I-P_S)(T^{-1}-I)\|_{\rm op}=o(1)$ by finite-rank approximation.
Apply $I-P_S$ to
$u=w+T^{-1}(a-a_f)+T^{-1}(f-v)$. This gives
$\operatorname{dist}(u,S)\le\|f-v\|_2+o(h^s)$, proving (1).

**Variance.** The diagonals of the projection kernels enter through
$\operatorname{tr}(M_f P_V)$, where $M_f$ multiplies by the bounded
continuous density $f$. The trace for $S$ divided by $r$ tends to
$\int f q$ by the dimension sandwich in the
[spline proof](spline-knots.md). Passing from $S$ to $S_0$ or from
$TS_0$ to $V_\tau$ changes the trace by at most $k\|f\|_\infty$.
For $P=P_{S_0}$ and $Q=P_{TS_0}$, equal ranks give
$$
 \|P-Q\|_{\rm HS}^2=2\|(I-Q)P\|_{\rm HS}^2
 =2\|(I-Q)(I-T)P\|_{\rm HS}^2
 \le 2\|I-T\|_{\rm HS}^2.
$$
Thus the trace difference is at most
$\|f\|_\infty\sqrt{2m}\|P-Q\|_{\rm HS}=o(r)$ by the rank bound.
The subtracted term $\|P_{V_\tau}f\|_2^2/r$ vanishes. The exact
[fixed-space risk identity](phorograms.md) proves (2), and projection
can only reduce squared error. $\square$

## 4. Two questions about knot density

**Approximation with a fixed number of spans.** Normalize a design
density $\rho$ by $\int\rho=1$ and set $r=m$. Minimizing (1) yields
$$
 \rho_*(x)\ \propto\ |\mathcal L_{G,\mathcal A} f(x)|^{2/(2s+1)}.
$$
Hölder's inequality applied to
$(|\mathcal L f|^2\rho^{-2s})^{1/(2s+1)}\rho^{2s/(2s+1)}$
gives the lower bound and its equality condition. If the residual is
zero everywhere, every design fits the target exactly in population.

**Density estimation with both count and placement free.** In (2) $q$
is unnormalized. Pointwise minimization gives
$$
 q_*(x)=\left(\frac{2s C_s|\mathcal L_{G,\mathcal A} f(x)|^2}
                         {f(x)}\right)^{1/(2s+1)},\qquad
 \inf_q \lim_n r^{2s}\operatorname{MISE}
 =\frac{2s+1}{2s}\int (2sC_s|\mathcal L_{G,\mathcal A}f|^2)^{1/(2s+1)}
                  f^{2s/(2s+1)}.
$$
Where only $f$ vanishes the minimizing intensity is formally infinite,
where only the residual vanishes it is zero, and where both vanish
the leading cost is indifferent. These formulas give infima over
continuous strictly positive designs. To see this, minimize first
on $[1/M,M]$ at each point, approximate the bounded field by continuous
functions in $L^1((f+|\mathcal L f|^2)dx)$ and clip again. The integrand
is Lipschitz on this range with respect to that weight. Send $M$ to
infinity by domination by the cost at $q=1$. Normalizing clipped fields
in the first problem gives the analogous approximation whenever its
residual is nonzero. Only when $0<\int q_*<\infty$ can one directly
interpret $q_*/\int q_*$ as a probability density of knots.

For example, if $f$ is an exact quadratic density and $G=x_+^2$
with the usual initial space, the leading optimal constant is zero.
A single span already gives raw risk $O(1/n)$ by the fixed-space identity.
The zero intensity refers to additional knots, never to discarding the
initial functions.

**A nonlocal example.** Take $G(x)=x_++x_+^2/2$ and
$\mathcal A=\operatorname{span}\{1\}$. Then $s=2$, $T=I+J$ and
$$
 \mathcal L f=(I+J)^{-1}(f''-f'(0)).
$$
For the linear density $f(x)=2x$, $f''$ is zero but the residual is
$-2e^{-x}$ since $(I+J)e^{-x}=1$. In particular a linear density
is not exactly reproducible by this generator on a single span.
For fixed $m$ the asymptotically optimal approximation density is
proportional to $e^{-2x/5}$. The statistical intensity instead is
$(e^{-2x}/(90x))^{1/5}$ for $x>0$.

The [direct population calculation](../sim/phorogram_residual_check.R)
uses a QR projection against the original translates and exact
polynomial quadrature. The entries below are $m^4$ times squared bias.

| Spans | Uniform | Approximation design |
|---:|---:|---:|
| 8 | 0.002413247 | 0.002117806 |
| 32 | 0.002402611 | 0.002113258 |
| 256 | 0.002401859 | 0.002112960 |
| Predicted limit | 0.002401846 | 0.002112955 |

**Scope.** The key ingredient here is the first nonzero right derivative
at zero together with a complete set of initial traces. They make the
moving part a bounded invertible, compact perturbation of polynomial
splines. The elementary consistency condition of having no initial
gap in $G$ is much weaker. For example, the right branch $e^{-1/x}$
extended by zero at zero has no gap but no first nonzero derivative
there. The theorem gives no knot law for that case. It also makes no
claim about optimizing over arbitrary degenerating grids. The
[ordinary Sobolev theorem](ordinary-sobolev.md) extends the result
to a same-sample selector for this class and gives the correction for
projection at zeros. The [count pilot](spline-knots.md) has its own
hypotheses.
