# Compact pilots through local moment expansions

Proposed extension, not reviewed. The aim is a theorem about a class of
linear smoothers. The inputs from [attainment, Theorem 1](attainment.md)
are the count and contents transfer under (P) and (D). For risk use the
projection inequality and the compact oracle risk theorem. All knots are
free, and the fit may have excess pilot loss $\tau_n=o(n^{-7/3})$.

See [general pilots](general-pilots.md) for a common selection argument
and sufficient conditions that also allow splines and beta kernels.

## A sufficient class

Let $f$ be any nonuniform density in $H^1[0,1]$. Write
$g_b(x)=P_n K_b(x,\cdot)$, $a_b=\mathbb E g_b$, and
$\mu_j(x,b)=\int_0^1(t-x)^j K_b(x,t)\,dt$. Kernels are deterministic,
possibly signed. For $0<b\le b_0\le1$ suppose

$$
|\partial_x^j K_b(x,t)|\le C b^{-1-j}e^{-c|x-t|/b},
\quad j=0,1,2,\qquad \mu_0=1,\quad \mu_1=0.
$$

Weak derivatives suffice. These convenient envelopes cover smooth kernels
of bounded support too. They impose no translation invariance or symmetry.
The conditions concern the population operator, not the integral of a
realized pilot. A signed target is legitimate for squared-error projection.
At $x=0$ a nonnegative ordinary kernel of unit mass cannot have zero first
moment. Clipping or normalizing a pilot requires a separate check.

For example, let $k$ be a smooth Gaussian or a smooth compactly supported
density positive near zero. Put $u=(t-x)/b$ and let $s_j$ be the integral
of $u^jk(u)$ over $[-x/b,(1-x)/b]$. Then
$$
K_b(x,t)=\frac{k(u)}b\frac{s_2-s_1u}{s_0s_2-s_1^2}
$$
is one member of the class. The denominator is bounded below since the
integration range contains a fixed interval on at least one side of zero.
Differentiating the moving endpoints costs at most $O(b^{-1})$ per
derivative. This example only illustrates that the class is nonempty.

## Where boundary bias enters

With $\mu_0=1$, put $R_x(t)=f(t)-f(x)-(t-x)f'(x)$. For almost every $x$,

$$
a_b-f=\mu_1 f'+\int K_b(x,t)R_x(t)\,dt,\qquad
a_b'-f'=(\partial_x\mu_1) f'+\int \partial_x K_b(x,t)R_x(t)\,dt.
$$

This differentiates the kernel, never $f'$. More generally, one can replace
$\mu_1=0$ by bounds on the two displayed first-moment terms.
Extend $f'$ by zero and let $\omega(h)=\sup_{|u|\le h}
\|f'(\cdot+u)-f'\|_{L^2(\mathbb R)}$. For $j=0,1$, the remainder norms
are at most

$$
C b^{1-j}\int_{\mathbb R} e^{-c|v|}|v|\,\omega(b|v|)\,dv=o(b^{1-j}).
$$

Indeed integrate $f'(x+u)-f'(x)$ along the segment to $t=x+bv$,
restricting to valid endpoints, then apply Minkowski and dominated
convergence. For $H^2$ the segment stays inside the interval, so the
translation difference there is at most $|u|\|f''\|_2$, giving
$O(b^{2-j}\|f''\|_2)$. Thus the leading slope bias disappears even at
nonzero endpoint slopes. Curvature bias remains.

For comparison, if $\mu_1$ has size $b$ across a strip of width $b$,
its squared contribution can be of order $b^3$ for smooth $f$ with nonzero
endpoint slope. For $H^2$ the sufficient risk condition is simply
$\|\mu_1 f'\|_2+O(b^2)=o(n^{-1/3})$ together with $nb^3\to\infty$.

## Count and contents

For deterministic $b\to0$, $nb^3\to\infty$, the proposed conclusion is
the oracle count constant and Borel contents **in probability**, uniformly
over fits. Put $Z_b=g_b-a_b$ and $h=n^{-1/3}$. The envelope gives
$\mathbb E\|Z_b^{(j)}\|_2^2\le C/(nb^{2j+1})$ for $j=0,1,2$. Hence (P)
holds. For (D) take $r_n=|a_b'-f'|$ and $\nu_n=|Z_b'|$. By the fundamental
theorem of calculus, Cauchy–Schwarz and Fubini,

$$
\mathbb E\int_0^1\sup_{|y-x|\le h}|Z_b'(y)|^2\,dx
\le 2\mathbb E\|Z_b'\|_2^2+8h^2\mathbb E\|Z_b''\|_2^2
\le \frac C{nb^3}(1+h^2/b^2)=o(1).
$$

Here and below neighborhoods are clipped to $[0,1]$. Only
$\|(\partial_x\mu_1) f'\|_2=o(1)$ is needed in place of exact cancellation
for this deterministic count argument.

## Risk and selection on a geometric grid

For deterministic bandwidths the pilot MISE is at most
$\|a_b-f\|_2^2+C/(nb)$. In particular $b\asymp n^{-1/5}$ works for $H^2$
under exact cancellation. For general $H^1$, choose $b$ by minimizing
$\|g_b\|_2^2-2\sum_{i\ne j}K_b(X_i,X_j)/(n(n-1))$ over
$\{2^{-k}:1/n\le 2^{-k}\le n^{-1/6}\}$ for large $n$. The shrinking upper
cutoff avoids any identifiability assumption at fixed bandwidths, since
an affine density can be reproduced at every scale.

Here is the adaptation of [Proposition 5(a)](one-rule.md#2-the-bandwidth).
Set $M_b=\|a_b-f\|_2^2+1/(nb)$ and $L_b=\|g_b-f\|_2^2$.
Symmetrizing the ordered pairs gives

$$
\mathrm{CV}(b)+\|f\|_2^2=L_b-2(P_n-P)f-2R_b,\quad
R_b=(P_n-P)(a_b-f)+W_b,
$$

where $W_b$ is the degenerate part. The other projection
$t\mapsto\int K_b(x,t)f(x)\,dx$ cancels against $\langle g_b,f\rangle$.
Thus $\mathbb E R_b^2\le C_f M_b/n$ by boundedness of $f$ and the envelope.

For $E_b=L_b-\mathbb E L_b$ the same second moment bound holds.
The linear term uses the bounded $L^2$ operator norm from the two absolute
kernel integrals. In $\|Z_b\|^2$ the diagonal variance is $O(1/(n^3b^2))$.
The off-diagonal kernel is the centered version of
$\int K_b(x,t)K_b(x,u)\,dx$, bounded before centering by
$Cb^{-1}e^{-c'|t-u|/b}$, giving variance $O_f(1/(n^2b))$.
Also $\mathbb E L_b\asymp_f M_b$ uniformly for large $n$. For the lower
bound choose an interior interval where $f$ is bounded below. On a smaller
interval in $x$, at least half the signed mass lies within $Ab$ of $x$
for fixed large $A$. Cauchy–Schwarz gives $\int K_b(x,t)^2 f(t)\,dt
\gtrsim_f 1/b$ there, and $\|a_b\|_2$ is bounded.

With $U=\sum_b(R_b^2+E_b^2)/M_b$, each error is bounded by
$\epsilon M_b+U/(4\epsilon)$. Compare the selected score to a minimizer
of $M_b$ and absorb the selected $M_b$ term for small $\epsilon$. This gives

$$
\mathbb E(M_{\hat b}+L_{\hat b})\lesssim_f
\min_b M_b+(\log n)/n=o(n^{-2/3}).
$$

Indeed compare at $b\in[A n^{-1/3},2A n^{-1/3}]$ for fixed $A$, use
$\|a_b-f\|_2=o(b)$, then send $A$ to infinity. The projection inequality
$\sqrt{L_*}\le\|\hat H-f\|_2\le\sqrt{L_*}+2\sqrt{L_{\hat b}}+\sqrt{\tau_n}$
now gives the sharp expected histogram risk.

Finally $\hat b/h\to\infty$ in probability by the variance term of $M_{\hat b}$.
Choose deterministic $A_n\uparrow\infty$ slowly enough that
$\Pr(\hat b<A_n h)\to0$. Sum the noise bounds above over grid points
$b\ge A_n h$ to get $O(A_n^{-3})$. For the deterministic term take
$r_n=\sup_b|a_b'-f'|$ over the shrinking grid. It tends to zero at
Lebesgue points of $f'$ by the segment remainder formula and is dominated
by a constant times $|f'|$ plus the Hardy–Littlewood maximal function of
the zero extension of $|f'|$, in $L^2$. Indeed the segment average is at
most twice that maximal function and the exponential envelope is integrable
against $|v|$. Thus (P) and (D) hold in probability for the selected
pilot. This argument claims neither almost sure convergence nor the
transition law at bounded $nb^3$.
