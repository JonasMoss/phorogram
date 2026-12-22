# Density estimation with smooth one-sided phorograms

The [extension to every real smoothness index](fractional-phorograms.md)
uses this proof at the endpoint and treats the three estimators together.

## Theorem

Fix an integer $k\ge1$ and put $s=k+1$. Let $G$ vanish on the negative
half-line and have right branch in $C^s[0,1]$ with
$$
G^{(j)}(0)=0\quad(0\le j<k),\qquad G^{(k)}(0)=c\ne0.
$$
Let $\mathcal A\subset H^s[0,1]$ be a fixed $k$-dimensional space containing
constants such that $a\mapsto(a(0),\ldots,a^{(k-1)}(0))$ is invertible.
For a deterministic partition $0=t_0<\cdots<t_m=1$ of mesh $h$, put
$$
V=\mathcal A+\operatorname{span}\{G(\cdot-t_i):0\le i<m\},\quad
\mathcal D=\{p\in L^2[0,1]:p\ge0\text{ a.e.},\ \int p=1\},\quad
V_+=V\cap\mathcal D.
$$
For every density $f$ with $\|f\|_{H^s}\le R$,
$$
\inf_{p\in V_+}\|p-f\|_2\le C_R h^s. \tag{1}
$$
No lower bound on $f$ or minimum knot spacing is required.

For i.i.d. observations from $f$, write $P_n$ for sample averaging,
$L_n(g)=\|g\|_2^2-2P_ng$ and $\widetilde f=\arg\min_{g\in V}L_n(g)$.
Consider the following three estimates, with $u_+=\max(u,0)$.

* **Constrained least squares** $\widehat f_C=\arg\min_{g\in V_+}L_n(g)$.
* **Projection after fitting** $\widehat f_P=\Pi_{\mathcal D}\widetilde f
  =(\widetilde f-\lambda)_+$, with $\lambda$ chosen for mass one.
* **Truncation and normalization** $\widehat f_N=\widetilde f_+/\int\widetilde f_+$.

Uniformly over this density ball, each satisfies
$$
\mathbb E_f\|\widehat f-f\|_2^2
\le C_R\left(h^{2s}+\frac{m+k-1}{n}\right). \tag{2}
$$
Constants may depend on $G,\mathcal A,k,R$ but not on the partition or $n$.
On a regular grid with $m\asymp n^{1/(2s+1)}$ the MISE is
$O(n^{-2s/(2s+1)})$. Only the constrained fit is guaranteed to remain in $V$.

## Proof of the approximation bound

The main step is to dominate the approximation error by a function in
$V$ of comparable $L^2$ norm. We use a second, coarser partition for the
proof only. None of its endpoints are added to the phorogram knots.

### 1. Integral representation

For any $w\in H^s$ choose $a\in\mathcal A$ matching its derivatives
through order $k-1$ at zero. Choose $b$ so $r=w-a-bG$ has zero traces
through order $k$. Sobolev trace bounds and finite dimensionality give
$\|r\|_{H^s}\le C\|w\|_{H^s}$. With causal convolution on $[0,1]$, solve
$$
cq+G^{(s)}*q=r^{(s)}.
$$
The $j$th power of convolution by $G^{(s)}/c$ has $L^2$ operator norm
at most $\|G^{(s)}/c\|_\infty^j/j!$ by iterated integration and Young's
inequality. The Neumann series therefore gives a bounded inverse.
Differentiation of $G*q$ gives the displayed left side at order $s$,
and all lower traces vanish. Thus
$$
w=a+bG+G*q,\qquad \|q\|_2\le C\|w\|_{H^s}. \tag{3}
$$

### 2. Approximation controlling the maximum on each block

Partition $[0,1]$ into $N$ equal closed blocks $B_i$ of length $H=1/N$
with disjoint interiors, where $H\ge h$. Define
$$
\|v\|_B=\left(H\sum_i\sup_{B_i}|v|^2\right)^{1/2}.
$$
This dominates $\|v\|_2$. For $h\le1/(4k)$ we construct $Qw\in V$ with
$$
\|w-Qw\|_B\le C\sqrt{H/h}\,h^s\|w\|_{H^s}. \tag{4}
$$

For each $t$, place $k+1$ equally spaced reference points in an interval
of length $4kh$ in $[0,1]$ containing $t$ (clamp the left endpoint
$t-2kh$ to $[0,1-4kh]$). Round each point to its nearest partition knot,
breaking ties to the left. The rounded nodes $u_j$ are separated by at
least $2h$ and lie within $4kh$ of $t$. The degree-$k$ Lagrange weights
$\ell_j(t)$ at $t$ are bounded by a constant depending only on $k$,
by their product formula. All choices are measurable.

In (3) replace $G(x-t)$ under the integral by
$\sum_j\ell_j(t)G(x-u_j)$. The result belongs to $V$ after collecting
coefficients. The endpoint 1 contributes zero since $G(0)=0$.
When $|x-t|>4kh$ the interpolation error is $O(h^s)$ by Taylor expansion
on one smooth branch and polynomial reproduction. Otherwise it is
$O(h^k)$ by the vanishing derivatives and bounded weights. Hence
$$
|w(x)-Qw(x)|\le C h^s\|q\|_1+
C h^{k+1/2}\|q\|_{L^2([x-4kh,x+4kh]\cap[0,1])}.
$$
For $x\in B_i$ enlarge the local interval to the block padded by $4kh$
on both sides. The padded blocks have bounded overlap since $H\ge h$.
Taking the block norm and using (3) proves (4).

### 3. A positive correction inside the original space

For any continuous error $e$, take a nonnegative smooth compactly
supported function $\psi$ equal to one on $[0,1]$ and supported in
$[-1,2]$. With $b_i$ the left endpoint of $B_i$, define
$$
M(e)(x)=\sum_i \sup_{B_i}|e|\,\psi((x-b_i)/H).
$$
This dominates $|e|$, including at the endpoints. Bounded overlap and
scaling each derivative of order $j$ by $H^{-j}$ give
$$
\|M(e)\|_2\le C\|e\|_B,\qquad
\|M(e)\|_{H^s}\le C H^{-s}\|e\|_B.
$$
Thus (4) gives
$$
\|M(e)-QM(e)\|_B\le C(h/H)^{s-1/2}\|e\|_B.
$$
Fix $L$ large enough that $CL^{-(s-1/2)}\le1/2$. For sufficiently small
$h$ take $N=\lfloor1/(Lh)\rfloor$, so $Lh\le H\le2Lh$.
Set $e_0=f-Qf$ and recursively
$$
w_j=M(e_j),\qquad e_{j+1}=w_j-Qw_j.
$$
Then $\|e_0\|_B\le C_L h^s\|f\|_{H^s}$ and
$\|e_j\|_B\le2^{-j}\|e_0\|_B$. The series
$$
v=Qf+\sum_{j\ge0}Qw_j
$$
converges in $L^2$ and belongs to the closed finite-dimensional space
$V$. Indeed $\|Qw_j\|_2\le\|w_j\|_2+\|e_{j+1}\|_2\le C\|e_j\|_B$.
Rearranging absolutely convergent $L^2$ series gives
$$
v-f=\sum_{j\ge0}(w_j-e_j)\ge0\quad\text{a.e.},\qquad
\|v-f\|_2\le C h^s\|f\|_{H^s}.
$$
Thus $Z=\int v\ge1$, $Z-1\le\|v-f\|_2$ and
$\|v/Z-f\|_2\le(1+\|f\|_2)\|v-f\|_2$. This proves (1) for small $h$.
For the remaining meshes use $1\in V_+$ and enlarge the constant.

## Proof of the risk bounds

Let $D=\dim V\le m+k$ and take an orthonormal basis with first element
$1$. Completing the square gives $\widetilde f=\sum_j(P_ne_j)e_j$,
so $\int\widetilde f=1$. For $\xi=\widetilde f-\Pi_V f$ put
$$
B=\mathbb E\|\xi\|_2^2=\frac1n\sum_{j=2}^D\operatorname{Var}_f(e_j(X))
\le (D-1)\|f\|_\infty/n.
$$
The unconstrained risk is exactly $\operatorname{dist}(f,V)^2+B$.
Projection onto $\mathcal D$ cannot increase distance to $f$.
The threshold formula follows since the removed residual is at most
$\lambda$ and equals $\lambda$ wherever the projected density is positive.
The threshold exists by continuity of the mass as a function of $\lambda$,
from mass at least one at zero down to zero in the limit.
For normalization, $\int\widetilde f_+\ge1$ and the excess mass is at most
$\|\widetilde f_+-f\|_2\le\|\widetilde f-f\|_2$. Thus the risk bounds are
$$
R_P\le\operatorname{dist}(f,V)^2+B,\qquad
R_N\le(1+\|f\|_2)^2[\operatorname{dist}(f,V)^2+B].
$$
Finally $\widehat f_C=\Pi_{V_+}(f+\xi)$ since the component of $f$
orthogonal to $V$ has no effect on this projection. For any $p\in V_+$
the metric projection inequality yields
$$
\|\widehat f_C-f\|_2^2\le\|p-f\|_2^2+
2\langle\xi,\widehat f_C-p\rangle-\|\widehat f_C-p\|_2^2
\le\|p-f\|_2^2+\|\xi\|_2^2.
$$
Hence $R_C\le\operatorname{dist}(f,V_+)^2+B$. Apply (1) and the Sobolev
bound $\|f\|_\infty\le C_s R$ to obtain (2). $\square$

## Examples and the histogram endpoint

The choice $\mathcal A=\mathbb P_{k-1}$ always qualifies. If the right
branch is $C^{2k}$, the basis $1,G^{(k-1)},\ldots,G'$ also works by
triangularity (only $1$ for $k=1$). In particular $x_+$ and the one-sided
$1-e^{-x}$ both give $s=2$ with constants alone. For $k=0$ the ordinary
Heaviside histogram with constants has the analogous $s=1$ bound directly.
Cell averages preserve mass and positivity, their $L^2$ error is at most
$h\|f'\|_2$ by the interval Poincaré inequality, and all three empirical
fits coincide with the bin-count histogram.
