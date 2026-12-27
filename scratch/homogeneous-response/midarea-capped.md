### Paying for height above the convex minorant

**Lemma (Paper).** In the notation of §8 set $e=H-S$ and write
$\Pi$ for projection onto the constants on each selected bin.
Suppose the bin lengths are at least $d>0$.
Define
$$
 V_L=\|S'-\Pi S'\|_2^2,\qquad
 A_L=\int K\,d\nu,\qquad
 E_L=\sum_{[l,r]\in\pi}(r-l)(e(l)+e(r)).
$$
For any cutoff $k>0$ and cap $0\le h\le k$, suppose $B_k$ satisfies
$$
 \limsup_{L\to\infty}\frac2L E\sum_{t\in\partial\pi}
         e(t)(e(t)-k)_+\le B_k ,
$$
counting each knot once. For the mean centred score per length
$P_L=E(N-B-2X)/L$ and risk $R_L=E(N+B)/L$ we have
$$
 R_L\ge P_L-\tfrac43 E M_{1/2}+\frac{E A_L}L
 +\frac{d^2}{k+h}\left(P_L-2 E M_{1/2}+\frac{E V_L}L-\frac{B_k}{d}\right)
 +\frac{k}{k+h}\frac{E E_{L,h}}{L}-o(1),
$$
where $E_{L,h}$ replaces $e$ by $\min(e,h)$ in $E_L$.
No human has read this.

Indeed the area identity gives
$R_L=P_L-\tfrac43 E M_{1/2}+E(A_L+E_L)/L$.
A large score forces part of $E_L$ to remain. Put $g_I=\Delta_I S/|I|$,
the values of $\Pi S'$. The uncentred chord energy equals
$$
 \|S'\|_2^2-V_L+2\sum_I g_I\Delta_I e+\sum_I(\Delta_I e)^2/|I|.
$$
The $g_I$ are nondecreasing. Summing by parts, the third term is
at most $2g_{\rm last}e(L)-2g_{\rm first}e(0)$.
Centring the energy subtracts $2\int x\,dH-\int x^2\,dx$.
The first term after this subtraction becomes
$\|S'-x\|^2+2\int e-2Le(L)$, by integration by parts.
The remaining boundary terms are bounded above by
$2(S'_+(L)-L)_+e(L)+2(-S'_-(0))_+e(0)$ by monotonicity.
This is bounded in mean independently of $L$ by Cauchy–Schwarz. To see this, $S'_+(0)$ has the law of $-T_0$:
$S'_+(0)\ge s$ iff $T_s\le0$, up to equality, and
$T_s-s$ has the law of $T_0$. It suffices to use continuity
points, or integrate in $s$. Thus $E(S'_+(x)-x)^2=\tfrac23 E M_{1/2}$
by §7. The heights $e$ are stationary, have mean $\tfrac23 E M_{1/2}$
and have finite second moment by comparison to the supremum over
a parabola tangent at the location in question.

Finally, $x^2\le(k+h)x-k\min(x,h)+x(x-k)_+$ for every $x\ge0$,
by testing $x\le h$, $h\le x\le k$ and $x\ge k$ separately. Thus
$$
 \sum_I(\Delta_I e)^2/|I|
 \le ((k+h)E_L-k E_{L,h})/d^2 + (2/d)\sum_{t\in\partial\pi} e(t)(e(t)-k)_+ .
$$
Taking expectations bounds $P_L$ above by
$2 E M_{1/2}-E V_L/L+E[(k+h)E_L-kE_{L,h}]/(d^2L)+B_k/d+o(1)$.
Substitute in the area identity.

If the widths are at most $2b$, the same layer argument as §8 gives
$\liminf E E_{L,h}/L\ge2d U_h(b)$, where $U_h$ truncates the inner
$r$ integral of $U$ at $h$. For its arithmetic lower bound use the same
upper argument $q$ in the Mills ratio but truncate the integral
$\int_0^t e^{-qy-y^2/2}\,dy$ at $t=h/\sqrt{u/2}$, rounded down.
The omitted tail is at most
$1/((q+t)\sum_{j=0}^{12}(qt+t^2/2)^j/j!)$ by integrating the tangent
exponential and using the positive Taylor sum.

### A two-sided tail bound for the heights

**Lemma (Paper).** Choose a cell length $0<\tau<d$ and a number
$q>0$. Write $U=3q/2$, $a=4q$, $c=2q/3-16\tau/9$ and
$b=(k-U\tau)/(4\tau)$. Assume $c,b>0$ and $k>q^2/2$. Put
$$
 I(p)=k/p+2/p^2,\qquad J(p)=k I(p)+k/p^2+4/p^3.
$$
One can take
$$
 \begin{aligned}
 B_k=\frac4\tau\bigg[&
 4 e^{-2\tau b^2} I(b)+2e^{-ak+q^3/2+\tau a^2/2}I(a)\\
 &+(1+1.6q\sqrt\tau)^2e^{-ak+2q^3+4\tau q^2}
 \left(\frac23\sqrt{\pi/c}\,J(a)+\frac q{3c}I(a)\right)\bigg].
 \end{aligned}
$$
No human has read this.

At most one knot lies in each half-open cell of length $\tau$.
For $r\ge k$, to bound $P(\sup_{[0,\tau]} e>r)$ take a point $t$
of the cell with $e(t)>r$. There is no affine minorant through
$(t,H(t)-r)$. Subtract the tangent of the deterministic parabola at
$t$. It follows that for some $s,s'>0$,
$$
 \frac{W(t)-W(t-s)-s^2/2-r}{s}
 +\frac{W(t)-W(t+s')-(s')^2/2-r}{s'}>0.
$$
Indeed the suprema of the two quotients are the lower and the
negated upper constraint on the slope of a minorant. Unless
the oscillation in the cell exceeds $r-U\tau$, a quotient ending
inside the cell is at most $-U$. The probability of that exceptional
oscillation is at most $4e^{-(r-U\tau)^2/(8\tau)}$ by applying the
reflection principle to $\sup_{[0,\tau]}|W(t)-W(0)|$ at half the
threshold.

Let $F,G$ be the suprema of the left and right quotients over
all $t$ in the cell and opposite endpoints exterior to the cell
on the appropriate side. Outside the exceptional event, it
suffices by reflection to bound twice the probability that $F>U$
or $0<F\le U$ and $G>-F$. These variables are conditionally
independent given the cell increments. Write
$X=\sup_t(W(t)-W(0))$ and $Y=\sup_t(W(t)-W(\tau))$ in the cell.

For $-U<u\le U$ put $p=q+2u/3$. Conditionally on the cell
$$
 P(F>u\mid\text{cell})\le
 f(u,X):=\min\{1,\exp[-2p(r-X-(q-u/3)^2/2)]\}.
$$
Indeed use $s^2/2+us\ge ps-(p-u)^2/2$ and replace $ps$ by
$p$ times the distance exterior to the cell. The supremum of
Brownian motion minus linear drift $p$ has tail $e^{-2px}$ for
$x\ge0$. The analogous bound for $G$ uses $Y$. At $u=-U$ use the trivial bound one.

On $[0,U]$ the bound $f(u,X)$ is nonincreasing. Its negative
derivative where unclipped is
$$
 f(u,X)\left[4(r-X)/3+2u(q-u/3)/3\right].
$$
The corresponding bound for $G>-u$ is nondecreasing as $u$
increases. Thus conditional stochastic domination on $F>0$ bounds
the one-sided probability by
$$
 f(U,X)+\int_0^U(-\partial_u f(u,X))f(-u,Y)\,du.
$$
For example, compare expectations of the increasing function
zero on the nonpositive half-line, $P(G>-u\mid\text{cell})$ on $(0,U]$, and one
above $U$, under the actual law and a law with survival $f(u,X)$
on $[0,U]$.

The first term in expectation is at most
$2e^{-ar+q^3/2+\tau a^2/2}$ by the half-normal law of $X$.
In the integral replace $r-X$ in the derivative factor by $r$ and
drop clipping of the exponentials. Their product is
$$
 \exp[-ar+2q^3-2qu^2/3+(2q+4u/3)X+(2q-4u/3)Y].
$$
As functions of the increments in the cell, $X$ is increasing and
$Y$ decreasing. By the association argument of §10 on increasingly
fine grids, the expectation of the product of the last two
exponentials is at most the product of their expectations.
For $z\ge0$, $E e^{zX}=2\Phi(z\sqrt\tau)e^{z^2\tau/2}$
and similarly for $Y$. Use $2\Phi(x)\le1+0.8x$ and AM–GM on
these prefactors. This bounds the expected integrand by
$$
 (4r/3+2uq/3)(1+1.6q\sqrt\tau)^2 e^{-ar+2q^3+4\tau q^2-cu^2}.
$$
Integrate over $0\le u<\infty$ for an upper bound. Finally integrate
the tail estimates with weight $2r-k$ for $r\ge k$, doubling for
reflection and allowing the exceptional term twice.
For the latter use $(r-U\tau)^2/(8\tau)\ge 2\tau b^2+b(r-k)$.
The two elementary integrals with weight $(2r-k)e^{-p(r-k)}$
and factors $1,r$ are $I(p),J(p)$. Multiply by $2/\tau$ for the
number of cells and the factor two in $B_k$.
