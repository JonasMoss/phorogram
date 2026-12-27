## Risk from the width and price derivatives

**Theorem (Paper).** In the unit-slope Brownian experiment put
$$
 P(d,\lambda)=\lim_{L\to\infty}\frac1L E\max_\pi
     (N-B-2X-\lambda m),\qquad \mu(d,\lambda)=m_0(d,\lambda).
$$
The maximum is over all partitions of minimum width $d>0$, at price
$\lambda\ge0$. The limit exists, $P$ is continuously differentiable
(with right derivative at price zero), and
$$
 P_\lambda=-\mu,\qquad
 3R=P-2dP_d+3\lambda\mu. \tag{D}
$$
In particular $P+3\lambda\mu\le 3R$, since increasing the floor
can only decrease the score. This gives a lower bound for risk
from **one** feasible fitting score and a lower bound on the selected
count. No human has read this.

**Proof.** The expected maximum is superadditive in the horizon by
concatenation and stationarity of the centred bin scores. Its ratio
to length is bounded above for large lengths by (A) and the
[area inequality](homogeneous-gap.md#the-area-left-after-cancelling-the-noise),
since subtracting the loss leaves $-2B-2X-\lambda m$. The limit is
the supremum of the ratios. Indeed, repeat blocks of any fixed length
$T\ge d$, leaving a last block of length in $[d,T+d)$ where even
one bin gives a bounded lower mean score.

Write $n=n_0$, $v=b_0$ and $c=P-n+v+\lambda\mu$ at $(d,\lambda)$.
By (A) these are the limits of the mean $N,B,-2X$ per length for
an exact fit. For $h>0$ use the path $\sqrt h\,W(x/h)$ and multiply
all the fitted cut locations by $h$. This preserves the Brownian
law, multiplies $B$ by $h^3$ and $X$ by $h^{3/2}$, and preserves
$N,m$. Testing at any price $p\ge0$ gives
$$
 P(hd,p)\ge (n-p\mu)/h-h^2v+\sqrt h\,c. \tag{T}
$$
The reverse test uses the means at $(hd,p)$ and scale $1/h$.
The functions $n,v,\mu$ are continuous by (A). Substituting the
definition of $c$ into the reverse test and isolating $P(hd,p)$
first proves continuity of $P$ and hence of $c$. The matching
linear terms of the two tests give $P_\lambda=-\mu$ and
$dP_d=-n+\lambda\mu-2v+c/2$. Eliminating $c$ proves (D).
The same limiting comparisons hold for expected score deficits
$o(L)$ by (A). This uses the [dilation argument for long bins](response-dilation.md#dilation-and-the-observable)
with a variable lower width constraint.

### Smoothness in the floor

**Theorem (Paper).** $n,v,\mu,R,P$ have continuous derivatives of
every order in $d$, jointly continuous in $(d,\lambda)$. On each
compact parameter box $K$ as in (A), the order-$k$ derivatives are
bounded by $C_K^{k+1}(k!)^2$ for all $k\ge0$ (Gevrey order two).
An independent AI agent checked the argument. No human has read this.

Use floor one and slope $t=d^{3/2}$. For an integer $H\ge1$ take
the bin $[a,b]$ covering zero in an exact fit on $[-H,H]$, using the
bin on the right at a cut. Given the observed cumulative path
$Y(x)=W(x)+tx^2/2$, take a measurable maximiser using $Y$ and
$\lambda$ alone. For $l=b-a$ the local variables to average are
$$
 l^2/12,\qquad
 \left(\frac{Y(b)-Y(a)}{l}-t\,\frac{a+b}2\right)^2,\qquad 1/l.
$$
Their limiting means multiplied respectively by $d^2,1/d,1/d$
give $v,n,\mu$ by (L) and the [boundary estimate](#boundary-errors-for-exact-fits).
At a fixed path these variables are polynomials in $t$ of degree
at most two. The chosen cuts do not depend on the trial value of
$t$ once $Y$ and $\lambda$ are fixed.

Take differences of these variables for radii $H+1$ and $H$ on
the same path. Except on an event of probability $O_K(e^{-c_K H})$
the polynomials coincide, since successful blocks on both sides
force the same cuts enclosing zero. This is the coupling in the
boundary estimate. The variables and their first two polynomial
derivatives have fourth moments bounded by a fixed polynomial in
$H$ by $1\le l\le2(H+1)$ and the Brownian maximum bound. Thus
the differences and their polynomial derivatives have $L^2$ norm
at most $C e^{-c H}$ uniformly on the box, reducing $c>0$ if necessary.

To differentiate their expectations in $t$, change the path law
on $[-H-1,H+1]$ by the density
$$
 \exp\left(u\int x\,dW-\tfrac12 u^2 V_H\right),
 \qquad V_H=\int x^2\,dx=2(H+1)^3/3
$$
for slope $t+u$, and evaluate the polynomials at $t+u$.
The order-$j$ derivative of this density at zero has $L^2$ norm
$\sqrt{j!}\,V_H^{j/2}$ by the Gaussian generating function.
All finite-window differentiations are justified by Gaussian
exponential moments. Their expectations are continuous also in
price. Indeed at a fixed price the finite maximiser is almost
surely unique by the [Gaussian coordinate argument](knot-stein.md#a-bridge-with-all-competitors-present).
With finitely many possible counts, it stays the same for all
sufficiently small price changes on that path. Dominated convergence
applies also with the Gaussian weights, using a fixed reference
slope on each finite window.

The product rule and Cauchy–Schwarz therefore bound the order-$k$
derivative of each mean difference by
$C^{k+1}\sqrt{k!}(H+1)^{3k/2}e^{-c H}$.
Sum the differences starting at $H=1$, whose local expectations
satisfy the same bound with a larger constant. For each $k$ the sum
converges uniformly. Bounding $(H+1)^{3k/2}e^{-c H/2}$ by its
maximum gives at most $C_1^{k+1}(k!)^{3/2}$, using $k!\ge(k/e)^k$
for $k\ge1$. This proves the stated bound in $t$. Analytic
substitution and multiplication on compact subintervals of
$(0,\infty)$ preserve it. Indeed the order-$k$ Taylor coefficient
of a composition uses products of $j\le k$ positive-order inner
coefficients bounded by $C^{k+j}$, in $\binom{k-1}{j-1}$ ways,
times an outer coefficient bounded by $C^{j+1}j!$. The product
rule gives the same conclusion for multiplication. Finally
$(P/\sqrt d)_d=3(\lambda\mu-R)/(2d^{3/2})$ by (D), giving the
claim for $P$ as well.
