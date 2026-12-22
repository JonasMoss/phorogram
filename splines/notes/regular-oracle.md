# A sharp regular histogram plug-in theorem on the unit interval

This is a mathematical proof for [regular_plugin](../sim/regular_plugin.R)
in exact arithmetic. See [prior work](regular-prior-art.md) for the
relationship with Scott–Terrell and Wand. All observations are reused.

## Rule and result

Let $X_1,\ldots,X_n$ be iid from a density $f\in H^1(0,1)$, using its
absolutely continuous representative. Write $R=\int_0^1(f')^2$,
$a=(R/6)^{1/3}$ and $r=n^{1/3}$. For each integer $m\ge1$ let $P_m$
denote averaging on the $m$ equal intervals and $H_m$ the histogram
with heights $mN_j/n$ on those intervals. Endpoint conventions do not
matter almost surely. Put $K=2\max(2,\operatorname{round}(2n^{1/5}))$.
For $b=K,K/2$ use heights $F_j=bN_j/n$ and form, for $n\ge2$,
$$
T_b=\frac{n}{(n-1)(b-1)}
\sum_{j=1}^{b-1}\left[b^2(F_{j+1}-F_j)^2-
\frac{b^3}{n}(F_j+F_{j+1})\right].
$$
The coarse heights are exactly the averages of consecutive pairs of
fine heights. Define
$$
A=\tfrac12\sum_{b\in\{K,K/2\}}([T_b]_+/6)^{1/3},\qquad
\widehat m=\max\{1,\operatorname{round}(r[A+n^{-1/6}(1-A)_+])\}.
$$

**Theorem.** For every such fixed density,
$$
\widehat m/r\longrightarrow a,\qquad
r^2\|H_{\widehat m}-f\|_2^2\longrightarrow \tfrac32 a
$$
in every finite $L^p$ for the count ($p\ge1$) and in $L^1$ for
the loss. For nonconstant $f$,
$$
\frac{\mathbb E\|H_{\widehat m}-f\|_2^2}
{\inf_{m\ge1}\mathbb E\|H_m-f\|_2^2}\longrightarrow1.
$$
The denominator optimizes over deterministic equal grids anchored
at zero. For $f=1$ the denominator is zero and instead
$$
\mathbb E\|H_{\widehat m}-1\|_2^2
\sim \mathbb E\widehat m/n\asymp n^{-5/6}.
$$
No extension by zero, endpoint conditions or positive density floor
are required.

## 1. Approximation with a single weak derivative

Write $h=1/b$, $u_j=b\int_{(j-1)h}^{jh} f$ and
$D_b(f)^2=(b-1)^{-1}\sum_{j<b}b^2(u_{j+1}-u_j)^2$.
Each difference slope is the average of $f'(x+t)$ for $x$ uniform
in cell $j$ and $t$ uniform on $[0,h]$, independently. Jensen and
summation over $j$ give $D_b(f)^2\le bR/(b-1)$.
For $C^1$ functions uniform continuity gives $D_b(f)^2\to R$ by
Riemann sums. The seminorm bound and density of smooth functions in
$H^1$ extend this to all $H^1$ functions.

Likewise, for $B_m=\|f-P_m f\|_2^2$,
$$
m^2B_m\longrightarrow R/12.
$$
Indeed, for $C^1$ functions on each cell replace $f$ by its tangent
at the midpoint. The uniform residual is $o(1/m)$ and the centered
linear part has squared integral $f'(\mathrm{mid})^2/(12m^3)$.
The cell Poincaré inequality $m\|f-P_m f\|_2\le\|f'\|_2/\pi$
extends the limit by the same seminorm argument.

## 2. The pilot

With $p_j=\mathbb P(X_1\in I_j)$, the multinomial identity
$$
\mathbb E[(N_{j+1}-N_j)^2-N_j-N_{j+1}]
=n(n-1)(p_{j+1}-p_j)^2
$$
gives $\mathbb E T_b=D_b(f)^2$. Truncation is applied only after pooling.

For every fixed $L>0$, outside an event of probability $O_L(n^{-L})$,
simultaneously at both resolutions, binomial Bernstein and a union
bound give
$$
\max_j |F_j-u_j|
\le C_{f,L}\{\sqrt{b\log n/n}+b\log n/n\},
$$
since $M=\|f\|_\infty<\infty$ and $p_j\le M/b$.
The difference between the empirical and population root mean square
slopes is at most $2b$ times this bound, hence $o(1)$. The subtracted
average is at most $2b^4/((b-1)n)=o(1)$ since $\sum F_j=b$.
Thus $T_b=R+o(1)$ uniformly on these good events. In particular
$\widehat m/r=a+o(1)$ there. Deterministically $F_j\le b$ gives
$\widehat m=O(rK^{4/3})=O(n^{3/5})$. Arbitrarily high polynomial
probability therefore gives the asserted count convergence in moments.
Also $\|H_m\|_2^2\le m$, so bad events cost negligibly at either risk
scale. No rate of deterministic approximation in Step 1 was used.

## 3. Reusing the data

Put $S_m=n\|H_m-P_m f\|_2^2$. Orthogonality gives the pathwise identity
$$
\|H_{\widehat m}-f\|_2^2=B_{\widehat m}+S_{\widehat m}/n.
$$
In particular conditioning on the selected count is unnecessary.
For a fixed $m$, $\mathbb E S_m=m-\|P_m f\|_2^2$.
For completeness the following elementary bound suffices in place of
the more general [uniform sampling theorem](uniform-sampling.md):
$$
\mathbb E\max_{1\le m\le t}|S_m-m|^4\le C_M t^3,\qquad 1\le t\le n.
\tag{1}
$$

To prove it, let $Y_i=\sqrt m(e_{J_i}-p)$ where $J_i$ is the cell index,
$e_j$ is the coordinate vector and $p$ the probability vector.
Then $S_m=n^{-1}\|\sum_iY_i\|^2$. The covariance
$\Sigma=m(\operatorname{diag}p-pp^\top)$ has operator norm at most
$M$ and trace at most $m$. The diagonal average differs from $m$ by
at most $3M$ since $\|Y_i\|^2=m(1-2p_{J_i}+\|p\|^2)$.

Expand the fourth moment of $2n^{-1}\sum_{i<j}Y_i^\top Y_j$.
Each product has four edges between observation indices. Any vertex
of degree one gives zero by centering. For four vertices all degrees
are two, giving either two double edges or a four-cycle. Expectations
are respectively $(\operatorname{tr}\Sigma^2)^2$ and
$\operatorname{tr}\Sigma^4$, both $O_M(m^2)$. For at most three
vertices bound two factors by $4m$ each and use Cauchy–Schwarz on
the other two, each with second moment $\operatorname{tr}\Sigma^2\le Mm$.
There are $O(n^3)$ such terms, so after normalization these cost
$O_M(m^3/n)$. Thus $\mathbb E|S_m-m|^4=O_M(m^2)$ for $m\le n$.
Sum over $m\le t$ to obtain (1).

On the good events $\widehat m\le Cr$. By (1) the expected maximum
sampling discrepancy there is $O(r^{3/4})=o(r)$. For $a>0$, Step 1
also gives $r^2 B_{\widehat m}\to R/(12a^2)$ uniformly there. For
$a=0$ the bias is identically zero. Using Step 2 on the complement
proves the loss limit, since $R/(12a^2)+a=3a/2$ for $a>0$.

## 4. The deterministic benchmark

The exact fixed-grid risk is $B_m+(m-\|P_m f\|_2^2)/n$.
For $a>0$, taking $m$ nearest to $ra$ gives scaled limit $3a/2$.
Any minimizing sequence must have $m\to\infty$ since continuity and
nonconstancy imply $B_m>0$ for every fixed $m$. Step 1 and
$\|P_m f\|_2^2\le M$ then force $m/r$ bounded above and away from zero
for bounded scaled risk. Every subsequential limit $c$ of $m/r$
gives scaled risk $R/(12c^2)+c$, uniquely minimized at $a$.
This proves the ratio and also asymptotic optimality of the count.

## 5. The uniform case

Let $s=n^{1/6}$. For $f=1$ the raw corrected statistic is a degenerate
order-two U-statistic. Write $v(j)$ for column $j$ of the $(b-1)$ by $b$
first-difference matrix. Then
$$
T_b=\frac{b^4}{b-1}\frac{\sum_{i\ne l} v(J_i)^\top v(J_l)}{n(n-1)}.
$$
The columns sum to zero, and the inner product is bounded by two and
vanishes unless the cell indices differ by at most one. Its second
moment is $(6b-8)/b^2$ by summing squares of the entries of the
tridiagonal Gram matrix. Only coincident or reversed ordered pairs
contribute to the variance. Hence $\mathbb E T_b^2=O(b^5/n^2)=O(n^{-1})$.
Taking cube roots in the rule yields $\mathbb E\widehat m^6=O(s^6)$,
while deterministically $\widehat m\ge s-1/2$.

Apply (1) first up to $s$, then on each event
$2^j s<\widehat m\le2^{j+1}s$ for $j\ge0$ with the upper bound capped
at $n$ (Step 2). Hölder and Markov bound each contribution to
$\mathbb E|S_{\widehat m}-\widehat m|$ by
$C(2^{j+1}s)^{3/4}(2^{-6j})^{3/4}$. The sum is $O(s^{3/4})=o(s)$.
Zero projection bias now gives the uniform assertion.
