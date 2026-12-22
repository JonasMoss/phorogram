# Learning the two endpoint powers separately from the interior

See [local and joint fits](joint-endpoint-fits.md) for the power-polynomial
experiment and the simultaneous log-spline likelihood.

[Reference-weight fit](weighted-phorograms.md) · [Pilot](../sim/edge_exponents.R) ·
[Count check](../sim/edge_exponents_check.R)

## Identification comes first

Write $f=w_{a,b}g$ with $w_{a,b}$ the beta weight. If $g$ is free,
moving powers between $w$ and $g$ leaves the density identical. Even
smoothness alone permits $f(x)=2x$ to have either $a=1$ and a constant
ratio or $a=0$ and a linear ratio. A joint fit cannot resolve this
ambiguity without additional structure.

A convention with statistical content is $g\in C^s[0,1]$ and
$g(0),g(1)>0$. Then $a,b$ are the endpoint orders of $f$, uniquely.
For $F_0(H)=\Pr(X\le H)$ and $F_1(H)=\Pr(1-X\le H)$,
$$
 a=\lim_{H\downarrow0}\log_2\{F_0(H)/F_0(H/2)\}-1
$$
and likewise at one for $b$. An interior perturbation can change a
global beta fit without changing either limit. For instance
$f=1/2+3x(1-x)$ has $a=b=0$, mean $1/2$ and variance $1/15$.
A symmetric beta distribution matching those two moments has
$a=b=3/8$.

The reference-weight least-squares objective changes with the weight.
Even its unrestricted population minimum is $-\int f^2/w$ when finite.
Minimizing those values over weights does not identify endpoint orders.

## A sufficient count construction

Use order $s=1,2,3$ as in the weighted spline result. Work at each end
independently using the same observations. Let $N(H)$ count observations
within distance $H$ of that end. Take the smallest dyadic $H$ in
$1,1/2,\ldots,2^{-\lceil\log_2 n\rceil}$ satisfying
$$
 N(H)H^{2s}\ge \log n.
$$
Set
$$
 D(H)=\log_2\frac{N(H)\vee1}{N(H/2)\vee1}-1,\qquad
 \widehat a=\operatorname{clip}_K\sum_{j=0}^{s-1}c_jD(2^{-j}H),
 \qquad
 \sum_j c_j z^j=\prod_{k=1}^{s-1}\frac{z-2^{-k}}{1-2^{-k}} .
$$
Use the right-end analogue for $\widehat b$. Here $K$ is a fixed compact
interval in $(-1/2,\infty)$ containing the true powers. The coefficients
are $(1)$, $(-1,2)$ and $(1,-6,8)/3$. The bandwidth rule, dyadic spacing
and clipping range are sufficient choices for the proof. They have
not been optimized for small samples.

**Lemma.** With probability at least $1-O(n^{-L})$ for any fixed $L$,
$$
 |\widehat a-a|\le C_L(\log n/n)^{s/(2s+1+a)},\qquad
 |\widehat b-b|\le C_L(\log n/n)^{s/(2s+1+b)}.
$$

**Proof.** At the left end $f=x^a A(x)$ with $A$ positive at zero
and $C^s$ locally. Thus
$F_0(H)=H^{a+1}\int_0^1 z^a A(Hz)\,dz$.
The logarithm of the last integral has a Taylor expansion through
degree $s-1$ with remainder $O(H^s)$. The constant cancels in the
log ratio and the chosen polynomial kills each power $H^k$ for
$1\le k<s$. This accounts for the unknown smooth shape near the edge.

Put $H_*=(\log n/n)^{1/(2s+1+a)}$. With the stated probability the
selected $H$ lies between fixed positive multiples of $H_*$.
Indeed $nF_0(H)H^{2s}$ crosses $\log n$ on that scale. Bracket by
two dyadic widths with expectations below half and above twice the
threshold, respectively. Their expected counts grow polynomially,
so binomial concentration and monotonicity give the claim. Simultaneously
at the finitely many widths in that range and their required halvings,
relative count errors are $O_L(\sqrt{\log n/(nH_*^{a+1})})=O_L(H_*^s)$
by the same concentration bound. This controls the logs, including
selection from these widths. Reflect for the other end.

## Same-sample substitution on fixed grids

**Proposition.** In the [weighted fixed-design proposition](weighted-phorograms.md),
assume in addition $g(0),g(1)>0$ and $a,b\in K$. Use the count
construction above, then fit the weighted phorogram with these estimated
exponents on the original sample. Write $F_\theta$ for the raw fit
with $\theta=(a,b)$, and $h=n^{-1/(2s+1)}$. Then
$$
 \mathbb E\|F_{\widehat\theta}-F_\theta\|_2^2=o(h^{2s}).
$$
In particular the leading raw MISE and the infimum of its fixed-design
limits are unchanged. Projection onto densities preserves the closeness
by nonexpansiveness. The result does not permit choosing the knots from
the same observations without further argument.

### Proof

We give the details since consistency of the exponents alone is
insufficient. Use the local basis $\phi$, Gram matrix $A_\theta$ and
diagonal scaling $D_\theta$ from the weighted proof. Define
$$
 L_\theta v=w_\theta\phi^\top A_\theta^{-1}v,\qquad
 T_\theta u=L_\theta\int\phi u,\qquad
 F_\theta=L_\theta P_n\phi.
$$
Then $T_\theta$ reproduces $w_\theta V$. All following matrix constants
are uniform over $K^2$.

**Operator bounds.** For $\ell=1+|\log h|$,
$$
 \|L_\theta\|_{\ell^2\to L^2}\le C h^{-1/2},\qquad
 \|\partial_\theta L_\theta\|_{\ell^2\to L^2}\le C h^{-1/2}\ell,\qquad
 \|T_\theta\|_{2\to2}\le C .
$$
Indeed write $W_i=w_\theta(\xi_i)$ at the support midpoints used in the
weighted proof. The map $c\mapsto w_\theta\phi^\top c$ has norm at most
$C\sqrt h$ when the input norm is $\|(W_i c_i)_i\|_2$, by bounded
overlap and $\int_I w^2\lesssim h W_i^2$. Its derivative costs at most
an additional factor $\ell$ by integrating the squared endpoint logs
against $w^2$. The scaled inverse estimate gives
$|(A_\theta^{-1})_{ij}|\le C\eta^{|i-j|}/(h\sqrt{W_iW_j})$
for $\eta<1$. Hence $\operatorname{diag}(W_i)A_\theta^{-1}$ has norm
$O(1/h)$ by the polynomial weight ratios and row and column summation.
Differentiating the inverse gives the same bound times $\ell$ since
$D_\theta^{-1}(\partial A_\theta)D_\theta^{-1}$ is banded with entries
$O(\ell)$. The exponential tails remain exponential after convolution
with a slightly larger $\eta<1$. Finally $\|\int\phi u\|_2\le
C\sqrt h\|u\|_2$ by bounded overlap.

**Sampling term.** For $Z=(P_n-P_f)\phi$ where $P_f$ denotes expectation,
$\mathbb E\|Z\|_2^2\le C/n$ by the partition of unity. On the good
event in the lemma, the deterministic bound on
$\ell|\widehat\theta-\theta|$ is $o(1)$. Thus the expected squared
difference of the sampling terms restricted to this event is
$o(1/(nh))=o(h^{2s})$, without conditioning on the pilot.

**Population term.** Let $\theta'=\theta+(\delta_a,\delta_b)$ in
the lemma's good range and $g_0$ be the population ratio fit at the
true weight. The spline construction and uniform projection bound in
the weighted proof give $\|g_0-g\|_\infty=O(h^s)$. Since $T_\theta$
matches all basis moments,
$$
 T_{\theta'}f-T_\theta f
 =(T_{\theta'}-I)[(w_\theta-w_{\theta'})g_0].
$$
Replacing $g_0$ by $g$ costs $O(h^s|\theta'-\theta|)$ by the operator
bounds and $L^2$ differentiability of the weights. To bound the rest,
approximate $R=(w_\theta/w_{\theta'}-1)g$ by a spline in $L^2(w_{\theta'}^2 dx)$.

Here are explicit estimates. In the ratio of weights replace
$x^{-\delta_a}$ by $\lambda_h(x)^{-\delta_a}$ where $\lambda_h=x$
for $x\ge2h$, equals $h$ for $x\le h$, and interpolates smoothly by
rescaling a fixed positive profile. Do likewise at one. Call the result
$R_h$. The weighted $L^2$ cost is
$O(|\delta_a|h^{a+1/2}+|\delta_b|h^{b+1/2})$.
For instance, at zero rescale $x=hz$ and use
$|1-(z/\lambda_1(z))^{\delta_a}|\le C|\delta_a|(1+|\log z|)z^{-|\delta_a|}$
for $0<z<2$. Integrability follows from $a>-1/2$ and $\delta_a\to0$.

The derivatives of $R_h$ through order $s$ are bounded by a constant
times
$$
 U(x)=|\delta_a|(x+h)^{-s}+|\delta_b|(1-x+h)^{-s}.
$$
This follows by differentiation using $\ell|\theta'-\theta|=o(1)$.
The estimate also holds in the smooth spline coordinate $y$.
On each cell $I$ a spline approximant has uniform error at most
$C h^s\sup_I U$. To construct it, take Taylor polynomials of degree
$s-1$ on each cell, then repair jumps through order $s-2$ on the
next $s-1$ cells by the scaled truncated powers of the weighted proof.
The jumps of order $j$ are $O(h^{s-j}\sup_I U)$, and $U$ is comparable
across bounded numbers of neighbors. No repair is needed for histograms.

Integrating the squared errors bounds the total weighted approximation
error in norm by
$$
 C\sqrt{\ell}\left(
 |\delta_a|h^{\min(s,a+1/2)}
 +|\delta_b|h^{\min(s,b+1/2)}\right).
$$
For the left term integrate $h^{2s}x^{2(a+\delta_a)}(x+h)^{-2s}$
up to $1/2$, splitting at $h$ and using $h^{2\delta_a}=O(1)$.
The logarithm covers the borderline $a=s-1/2$. The other end is
identical. This bound is $o(h^s)$ because for $a>-1/2$,
$$
 \frac{s(2s+1)}{2s+1+a}+\min(s,a+1/2)>s,
$$
and similarly for $b$. Reproduction and boundedness of $T_{\theta'}$
give the claimed population error. On the exceptional event both
empirical fits have squared norm $O(1/h)$ by the operator bounds and
the bounded basis vector. Taking $L$ sufficiently large finishes the
mean-square proof. Cauchy–Schwarz gives the MISE assertion.

## Finite samples

This is a sufficient construction. It can still use a rather large
edge window. The [count check](../sim/edge_exponents_check.R) uses 5,000
multinomial draws per law and size, clipping to $[-0.49,4]$. These are
left-exponent results for order two. The reported error is root mean
squared error of the exponent, not density loss.

| Density | True exponent | n | Mean estimate | RMSE |
|---|---:|---:|---:|---:|
| $1/2+3x(1-x)$ | 0 | 1,000 | 0.253 | 0.359 |
| Same | 0 | 100,000 | 0.101 | 0.108 |
| Same | 0 | 10,000,000 | 0.036 | 0.036 |
| Proportional to $x^{-0.3}(1+2x)$ | −0.3 | 1,000 | −0.259 | 0.162 |
| Same | −0.3 | 100,000 | −0.291 | 0.024 |
| Same | −0.3 | 10,000,000 | −0.298 | 0.004 |

The bump's median order-two window at $n=1000$ extends to $1/2$.
A practical alternative worth comparing is to fit the exponent and
a low-degree positive polynomial jointly **within each end window**,
using the conditional law there. Its finite-sample identifiability
and window choice require separate checks.
