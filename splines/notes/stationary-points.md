# Shrinkage at nondegenerate stationary points

The [discrete theorem](discrete-shrinkage.md) shows why the optimum
below does not transfer to actual bins, including with count reuse.

This is a written asymptotic argument for the **continuous allocation
criterion** of [the second-order note](second-order.md). The result is
specific to the positive-part noise subtraction in [balanced.R](../sim/balanced.R).
It does not identify the MISE-optimal weight for the finite histogram.

## Theorem

Let $f\in C^3[0,1]$ be a density bounded below by a positive constant.
Suppose the zero set $Z$ of $g=f'$ is finite and nonempty and
$f''(z)\ne0$ at every $z\in Z$. Endpoints are allowed, using one-sided
derivatives. Set $h=1/K$, for even $K$ with $K^5/n\to\kappa\in(0,\infty)$.
Use both resolutions $K,K/2$ with the same sample, the screen off,
and no endpoint replacement. Precisely, for widths $\ell=h,2h$ let
$F$ be the empirical histogram height and form adjacent differences
of $2\sqrt{F+3/(8n\ell)}$ divided by $\ell$. On each cell average the
squares of its incident differences, using the single available one at
the ends. Subtract $2/(n\ell^3)$, take the positive part, divide by six
and take the cube root. Average the two resulting functions to obtain $U$.

Write
$$
a=(g^2/(6f))^{1/3},\quad B=\max(1,\int a),\quad
\hat B=\max(1,\int U),\quad q_t=(1-t)U+t\hat B,
$$
$$
J(q)=\int\left(\frac{g^2}{12q^2}+fq\right),\quad R_n(t)=\mathbb E J(q_t),
\qquad H=\int\frac{3f}{a}(B-a)^2.
$$
At isolated zeros use the integrals in the almost-everywhere sense.
Define the deterministic coefficient
$$
D_n=\frac1{12 B^2 h^3}\int g(x)^2\,\Pr\{U(x)=0\}\,dx.
$$
Then $0<H<\infty$ and $0<c\le D_n\le C<\infty$ eventually. Uniformly
for $u$ in compact subintervals of $(0,\infty)$,
$$
\boxed{\displaystyle
R_n(u h^{3/4})-J(a)
=h^{3/2}\left(\frac H2 u^2+\frac{D_n}{u^2}+o(1)\right).}
$$
Consequently every deterministic minimizer on $0<t\le1$ satisfies
$$
\boxed{\displaystyle
t_n^*=h^{3/4}\left[(2D_n/H)^{1/4}+o(1)\right]
\asymp n^{-3/20}.}
$$
The optimal excess is $h^{3/2}(\sqrt{2HD_n}+o(1))$.
A limiting coefficient need not be assumed. A stationary point's
position relative to the nested pilot grids enters the local calculation.

## Proof

### 1. Local estimates and zero cells

Write $d(x)=\operatorname{dist}(x,Z)$, $s=g/\sqrt f$.
Then $|s|\asymp d$ and $a\asymp d^{2/3}$. In particular $1/a$ is
integrable. Since $a$ approaches zero near $Z$, $H$ is positive.

Let $E_x$ be the maximum discrepancy between any of the at most four
incident empirical slopes at $x$ and $s(x)$. Constants below are uniform
in $x$. For any fixed sufficiently large $L$ and $Lh\le y\le C_0$,
$$
\Pr(E_x>y)\le C\exp[-c(y/h)^2],\qquad
\mathbb E E_x^p=O(h^p)
$$
where the moment bound means an ordinary deterministic bound for
each fixed $p>0$. In fact population slopes differ from $s(x)$ by
$O(h)$ by midpoint integration and Taylor expansion. A height error
of at most a small constant times $hy$ suffices for the remaining
slope bound, by positivity and the Lipschitz property of square root
away from zero. The added pseudocount is $O(h^4)$ in height units.
Binomial Bernstein gives exponent of order $nh^3 y^2\asymp(y/h)^2$.
Above any fixed positive threshold the exponential tail and polynomial
deterministic bounds on slopes suffice for every moment.

For $d\ge Lh$ take the good local event $E_x\le c_1 d$ with $c_1$
small, increasing $L$ if necessary. On this event $U\asymp a$ and
$$
|U-a|\le C d^{-1/3}(E_x+h^2/d).
$$
Indeed each pooled square differs from $s^2$ by $O(d E_x+h^2)$
after noise subtraction, and cube root has derivative $O(d^{-4/3})$
there. Call the complement bad, declaring all points with $d<Lh$
bad. Its probability is bounded by $C e^{-c(d/h)^2}$ throughout.
Also $U\le C(d+E_x)^{2/3}$ everywhere. In particular
$\Pr(U=0)\le C e^{-c(d/h)^2}$ and $D_n=O(1)$ by integration.
The same slope estimates and a union bound give uniform convergence
of $U$ to $a$ in probability and $\hat B\to B$ in every fixed
finite moment. For example on events of arbitrarily high polynomial
probability the maximum slope error is $O(h\sqrt{\log n})$, and
all variables have polynomial deterministic bounds.

### 2. Local Gaussian description

Pass to any subsequence along which each phase
$\theta_z=(z/h)\bmod 2$ converges in $[0,2]$. Use coordinates
$y=(x-z)/h$ and denote a limiting phase by $\theta$. Fine cells
are $[j-\theta,j+1-\theta]$, paired starting at even $j$ to make
coarse cells. At endpoints retain only cells inside the limiting
half-line. Use a single field of iid standard normals $G_j$ for the
fine cells around a given point. For an interface at coordinate $v$,
the limiting slopes divided by $h$ are
$$
\begin{array}{ll}
s'(z)v+\sqrt\kappa(G_j-G_{j-1}), & v=j-\theta,\\[2pt]
s'(z)v+\frac{\sqrt\kappa}{4}
 (G_j+G_{j+1}-G_{j-2}-G_{j-1}), & v=j-\theta,\ j\text{ even}.
\end{array}
$$
Indeed the centered fine heights divided by $h^2\sqrt{f(z)}$
converge on each fixed stencil to independent normals of variance
$\kappa$, by the multinomial triangular-array CLT (individual
normalized summands are $O(1/(nh^3))$ and cross covariances vanish).
Linearize the square root, average fine heights for the coarse
cells, and divide by the coarse width. The population slope
at a shared interface is $s(z+hv)+O(h^2)$. This gives the display.

For almost every fixed $y$, form $W_z(y)$ by the same pooled-square
and cube-root construction from these slopes, subtracting $2\kappa$
and $\kappa/4$ at fine and coarse resolution respectively.
Then $U(z+hy)/h^{2/3}$ converges in law to $W_z(y)$ **jointly with**
the corresponding zero indicator. The boundaries of both threshold
events have probability zero since their defining nonconstant Gaussian
quadratic polynomials have no atoms. This joint convergence is needed
because $W_z$ itself has an atom at zero.

The simultaneous zero event has positive probability. On a finite
stencil choose fine Gaussian values cancelling the deterministic
quadratic height profile up to an additive constant. This cancels
all the limiting differences, including coarse ones since their
heights are averages. There is an open neighborhood still strictly
below both positive thresholds. Dominated convergence, using the
Gaussian tail in step 1 and assigning each $x$ to its nearest $z$,
now gives along the subsequence
$$
D_n\longrightarrow
\sum_{z\in Z}\frac{f''(z)^2}{12B^2}
\int_{\mathcal T_z} y^2\Pr(W_z(y)=0)\,dy>0,
$$
where $\mathcal T_z$ is the line or the inward half-line. Compactness
of the phase vectors therefore gives the uniform lower bound.

### 3. Risk away from and inside the noisy cells

Put $t=u h^{3/4}$ and write $j_x(q)=g(x)^2/(12q^2)+f(x)q$.
Use the exact identity
$$
j_x(q)-j_x(a)=f(x)(q-a)^2(2q+a)/(2q^2).
$$
On the good event, $q_t\gtrsim a$, so the integrated contribution
from the squared pilot error in this identity is bounded by
$$
C\int_{d\ge Lh} h^2 d^{-4/3}\,dx=O(h^{5/3})=o(t^2).
$$
Here we used step 1 and $q_t-a=(1-t)(U-a)+t(\hat B-a)$.
The squared shrinkage term divided by $t^2$ tends in integrated
expectation to $H/2$: its coefficient tends pointwise in probability
to $3f/(2a)$ off $Z$ and is bounded by $C/a$ on the good event.
Use the moment bounds for $\hat B$ and integrability of $1/a$.
Cauchy-Schwarz makes the cross term $o(t^2)$.

On the bad event the integrated contributions of $fq_t$ and
$j_x(a)$ are $O(h^{5/3}+th)$ by the tail and moment estimates
(Cauchy-Schwarz with the bad indicator). For the remaining term
$g^2/(12q_t^2)$, on $U=0$ its integral in expectation equals
$$
\frac{h^3}{t^2}(D_n+o(1)).
$$
Indeed $\hat B^{-2}\le1$ converges to $B^{-2}$, and Cauchy-Schwarz
against the zero indicator gives an integrated error $o(h^3)$ before
division by $t^2$.

The bad event with $U>0$ contributes $o(h^3/t^2)$. To verify this,
take phase subsequences as in step 2. At fixed local $y$, on the
positive branch the ratio $t/h^{2/3}=u h^{1/12}$ tends to zero.
Joint convergence with the zero indicator thus gives
$\mathbb E[1_{\{U>0\}}(t/q_t)^2]\to0$ (the integrand is bounded by
one, and one may first exclude $0<U/h^{2/3}<\epsilon$). Restoring
the bad indicator bounds the scaled integrand by
$C y^2 e^{-cy^2}$, so dominated convergence applies. Every argument
also holds for any sequence of $u$ in a fixed positive compact
interval, proving the required uniformity.

### 4. Minimization

$R_n$ is convex in $t$ because the intensity is affine in $t$.
For large $n$ it diverges at zero by the positive zero-cell term.
Since $D_n$ is bounded above and away from zero, choose a compact
interval of positive $u$ with the limiting expression at both ends
strictly above its value at $u=1$, uniformly in $n$. Convexity
localizes the minimizers there. The leading function has second
derivative at least $H$, and its unique minimum is $(2D_n/H)^{1/4}$.
Uniform approximation gives the theorem.

## Which risks does this answer?

The proof uses the exact atom produced by clipping a debiased square.
It gives no universal exponent for pilots that never return zero.
A nondegenerate critical point where $f=0$ is another regime. At
a quadratic density zero $g^2/f$ approaches a positive constant.
The positive-density assumption is substantive.

At the derived scale $t\asymp h^{3/4}$, the [full-sample proof](full-sample.md)
still gives first-order oracle efficiency for the actual histogram,
even with the optional endpoint correction. To check the floor,
use the [single-weight extension](knot-regularization.md). Its
integrated error bound becomes
$O(t^{-2}(h^2\log n+(rt)^{-2}))=O(h^{1/2}\log n+h^{1/3})=o(1)$
since $r=n^{1/3}\asymp h^{-5/3}$. All geometry and sampling bounds
there persist since $rt\to\infty$ and the mesh tends to zero.

But an isolated zero-intensity pilot cell after mixing receives only
order $r h t\asymp h^{1/12}$ nominal final bins, tending to zero.
An actual histogram bin can cross that entire pilot cell. The
continuous inverse-square cost is then a poor local model for the
discrete approximation error. Even an independent refill needs a
new argument for its optimal shrinkage. This observation is separate
from the additional difficulty of reusing counts.

## Numerical illustration

[critical.R](../sim/critical.R) evaluates the continuous objective's
derivative exactly on each pilot cell for $f(x)=1/2+6(x-1/2)^2$.
It simulates 1,500 multinomial pilots per resolution, using sequential
binomial draws. See [the results](../sim/critical.csv). The predicted
coefficient uses a Monte Carlo estimate of $D_n$ from those same
pilots. This is a diagnostic of the expansion, not independent validation.
Even at $K=2048$ the measured scaled optimum is about 2.27 versus
1.90 predicted. The separation of scales involves $h^{1/12}$ and
convergence can be slow.
