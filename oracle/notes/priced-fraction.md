# The risk of pruning at a price per bin

The [paper draft](../note/priced-trees.pdf) ([source](../note/priced-trees.tex)) extends this argument to positive scaled widths and no floor. It also narrows the critical Gaussian price to $(4.25,4.45]$. The earlier sufficient condition below uses the simpler tree count.

Research draft, unrefereed and not in Lean. This specializes [allowed bins](allowed-bins.md) to all prunings of **one prescribed hierarchy**. The split fraction is fixed, the decision to keep the split uses the sample. The prediction for a likelihood fit is a constant times $J$ in the nonlattice case. For least squares the local price varies inversely with the density.

## Proposed sample theorem

Take iid observations of density $f\in H^1[0,1]$, $T=n^{1/3}$, and $M=\max f$. Fix $0<p<1$, $q=1-p$, $\eta=\min(p,q)$ and $\mu=-p\log p-q\log q$. Split each node at fraction $p$ from the left. Keep all prunings with widths at least $w_n$, where
$$
nw_n/\log n\longrightarrow\infty,\qquad T w_n\longrightarrow0 .
$$
Use empirical heights $H_P$ and maximize one of the following scores over the prunings, using the smaller subtree at ties. Write $D$ for the number of leaves. Let $t_*>1$ solve $t_*-1-\log t_*=2\log4$.

| Score | Assumptions | Local price $t(x)$ |
|---|---|---|
| $2\sum_I N_I\log H_I-\lambda D$ | $\min f>0$, $\lambda>t_*$ | $\lambda$ |
| $n\|H_P\|^2-\lambda D$ | $\lambda>Mt_*$ | $\lambda/f(x)$ where $f(x)>0$ |

Use $0\log0=0$. The threshold is sufficient, with no claim of necessity. For $\log p/\log q$ irrational the proposed result is
$$
\boxed{\displaystyle
n^{2/3}E\|H_{\hat P}-f\|^2
=\int_0^1 (f|f'|)^{2/3} C_p(t(x))\,dx+o(1).}
$$
The integrand is zero where $ff'=0$. Thus likelihood gives $C_p(\lambda)J(f)$. For instance $p=2/5$ is nonlattice by prime factorization. This allows only $2/5$ at each node. Offering both $2/5$ and $3/5$ is a different optimization.

If $-\log p,-\log q$ have common maximal span $d$, replace $C_p(t)$ by the $d$-periodic profile
$$
P_p\left(t,\log T+\tfrac13\log(f'^2/f)\right).
$$
Periodicity allows a constant profile. We have not proved oscillation for this estimator.

## Gaussian recursion and the constant

Use $dS=u\,du+dW$ on a root of length $h$. For each node of length $h$ draw an independent $Z\sim N(0,1)$, orienting Haar contrasts so the slope is positive. Let $G$ be the best penalized improvement over stopping and $R$ the resulting true cost excluding the squared noise of the root mean. With independent child pairs and $a=pqh^3/4$, compute
$$
B=(Z+\sqrt a)^2-t+G_{ph}+G_{qh},\qquad
(G_h,R_h)=
\begin{cases}
(B,Z^2+R_{ph}+R_{qh}),&B>0,\\
(0,h^3/12),&B\le0 .
\end{cases}
$$
At a forced leaf use the second line. The same $Z$ drives selection and cost. The formula follows by orthogonal projection, since the reduction in bias is $a$. Put $r_t(h)=(1+ER_h)/h$ for the unlimited recursion.

Here is a formula useful for computation in the nonlattice case:
$$
C_p(t)=\lim_{L\to\infty}\frac1\mu
\sum_{s=p,q}s\int_0^{-\log s}r_t(Le^{-v})\,dv . \tag{1}
$$
For the lattice case use the following convention for crossing **at or below** $L$. Put $b=(\log L-y)\bmod d\in[0,d)$. Then
$$
P_p(t,y)=\lim_{L\to\infty}\frac d\mu
\sum_{s=p,q}s\sum_{j=0}^{(-\log s)/d-1} r_t(Le^{-b-jd}). \tag{2}
$$
Sums over $p,q$ count both children even if equal.

### Existence and continuity

For a fixed pruning with $k$ splits the squared Gaussian leaf noises sum to $\chi^2_{k+1}$. There are at most $4^k$ such prunings. Choose $t_*<v<t$. The Chernoff bound at $(1-1/v)/2$ and a union bound give, simultaneously, noise $\le vk+U$ with $\Pr(U>u)\le C e^{-cu}$. The empirical gain before penalty is bounded by $(1+\epsilon)$ times this noise plus $(1+1/\epsilon)h^3/12$. Choose $(1+\epsilon)v<t$. Every winning tree then has $k\le C(h^3+U)$. This proves attainment, finite moments and convergence from finite depth, locally uniformly in $h,t$ away from the price threshold. For fixed parameters distinct finite prunings tie with probability zero by their differing Gaussian coefficients. Finite depth approximation therefore gives continuity of $r_t(h)$.

To see $r_t(h)\le C(1+1/h)$, compare the winning score to forcing every node down to width at most one. The comparator has at most $1+h/\eta$ leaves and squared bias at most $h/12$. In the centered score the deterministic term is minus bias, the leaf noise enters positively, and the cross term is twice a Gaussian integral of the projection residual. For every deterministic pruning of bias $B$ this last term is normal of variance $4B$. By the same counting argument its absolute value is at most $\epsilon B+C_\epsilon(k+U')$ simultaneously. For this comparison one needs slack in the price. A sharper way to handle the cross term is to use the following common refinement.

Refine every leaf longer than one by the prescribed split until all lengths are at most one. This adds at most $h/\eta$ leaves. The part of the residual in the refinement space is orthogonal to the original leaves. Completing the square bounds the centered unpenalized score by the refined leaf noise plus the residual cross term of the refinement minus its bias. For a bound retaining a fraction $\rho>0$ of original bias, use $2ab\le(1-\rho)a^2+b^2/(1-\rho)$ on the orthogonal difference. The refined residual has bias $\le h/12$. Its cross term is bounded simultaneously by $\epsilon k+C_\epsilon(h+U')$ by Gaussian tails and counting, since $\sqrt{h(k+u)}\le c_\epsilon h+\epsilon(k+u)$. Taking $v/(1-\rho)+\epsilon<t$ proves $E(B+k+\text{noise})=O(1+h)$ by comparison. The comparator score is bounded below by $-C(1+h+U')$.

For large $h$ the root can stop only if $(Z+\sqrt a)^2\le t$, of probability $\le C e^{-ch^3}$. On its complement the optimal tree agrees with forcing the first split and optimizing both children. The preceding polynomial second moment bounds and Cauchy–Schwarz give
$$
|r_t(h)-p r_t(ph)-q r_t(qh)|\le C e^{-c'h^3}
$$
for large $h$. Follow a length-uniform point. The decrements of log length are $-\log s$ with probabilities $s=p,q$. Down to the first length $\le L$ the accumulated error is $O(e^{-c''L^3})$, uniformly in the starting length above $L$, by geometric growth backwards. The renewal excess theorem gives (1), since the limiting excess has density $\sum_s s\,1_{0<v<-\log s}/\mu$. On the lattice the discrete excess has masses $(d/\mu)\sum_s s\,1_{jd<-\log s}$, giving (2). Equivalently these follow by summing the renewal measure over possible last steps. On the lattice the renewal masses converge uniformly in the tail, so the approximation holds uniformly in phase. Taking $L$ large proves convergence of $r_t(h)$ as $h\to\infty$ to the constant or the indicated profile evaluated at $\log h$. The lattice profile is continuous as the uniform limit on a period of $r_t(e^{kd+y})$.

## Sample proof

All costs below are multiplied by $n$. For a deterministic node $I$ of width $l$, set
$$
A_I=nl^2\int_I |f'|^2,\quad B_I=n\int_I(f-\bar f_I)^2\le A_I,\quad
Q_I=\frac{(N_I-nP_f(I))^2}{nl}.
$$
For a pruning in $I$ the cost is its squared projection bias times $n$ plus the sum of $Q$ over its leaves.

### 1. A uniform local bound with the stated price

Let $E_n$ require every eligible node to have $|N_I/(nl)-\bar f_I|\le e_n$ where $e_n\to0$ and $nw_ne_n^2/\log n\to\infty$. Bernstein and the $O(1/w_n)$ nodes give a superpolynomially small exceptional probability. Every fitted loss is polynomially bounded by the floor, so below we may discard this event once for the whole fit.

Use $F=M$ for least squares and $F_I=\bar f_I$ for likelihood. Write $Y_I=Q_I/F$ or $Q_I/F_I$ respectively. Under Poissonization the leaf variables are independent. For every $\theta<1/2$ positive,
$$
E[\exp(\theta Y_I)1_{\{|N_I/(nl)-\bar f_I|\le e_n\}}]\le (1-2\theta)^{-1/2}+o(1)
$$
uniformly. Indeed on the indicated event the Poisson Bernstein bound gives a tail $\le2\exp[-x/(2+o(1))]$ at level $Y_I>x$, using $F_I\ge\min f>0$ for likelihood and $M\ge\bar f_I$ otherwise. Along subsequences with $\bar f_I$ converging, the standardized count converges to a normal of variance at most one, or to zero by its variance. This gives the moment bound by uniform integrability.

For any **fixed** root $I$ of length $\le1/2$ whose outside probability is bounded below, conditioning on total $n$ costs only a constant for events involving its interior, by the maximal Poisson mass outside divided by the Poisson mass at $n$. We use this only on shrinking roots, where the outside probability is at least $1/2$ eventually. The preceding Chernoff argument, now using the local good events at the leaves, implies on $E_n$
$$
\sum_{\rm leaves} Y_J\le vk+U_I
$$
for every subtree with $k$ splits in this root, with $\Pr(E_n,U_I>u)\le C e^{-cu}$. Here $t_*<v<\lambda/M$ or $t_*<v<\lambda$, respectively. No simultaneous maximum over roots is needed.

In least squares, improvement over stopping before penalty is the squared empirical projection contrast times $n$. It is at most $(1+\epsilon)\sum Q_J+C_\epsilon B_I$. In likelihood it is twice the count-weighted log likelihood ratio against the parent. Replacing the fitted parent by the true constant $\bar f_I$ increases the Poisson deviance comparison (the linear terms cancel against the fitted parent). Taylor expansion of $2[z\log(z/b)-z+b]$ at $b=\bar f_I$ gives the upper bound $(1+\epsilon)\sum Y_J+C_\epsilon B_I$ on shrinking roots, by uniform continuity and positivity. Choose $\epsilon$ within the price slack. Thus the selected number of splits and true cost in this root are both bounded on $E_n$ by
$$
C(A_I+U_I). \tag{3}
$$
This also gives all fixed moments for bounded $A_I$.

### 2. Force the coarse levels

Force splits down to first widths $l\le L/T$ for fixed large $L$, giving deterministic blocks $\mathcal B$ of widths in $(\eta L/T,L/T]$. Inside blocks use the original optimizer, with consistent ties. Denote the expected scaled loss of this forced rule by $R_{n,L}$ and the ordinary one by $R_n$.

Let $S$ be the union of blocks whose strict ancestor stops in the ordinary fit. Elsewhere the rules agree. On a stopped ancestor the score improvement from refining down to the blocks is at most $\lambda$ times the number of added cuts. On $E_n$ this bounds the squared empirical projection difference times $n$ by a constant times that count. For likelihood use the lower bound on the second derivative of $2z\log z$ for $z\le M+1$. The triangle inequality squared then bounds the ordinary cost there by twice the block histogram cost plus a constant times the block count. Together with (3), summing expected costs on the affected blocks yields
$$
|R_n-R_{n,L}|\le C/L+C L^2\int |f'(x)|^2\Pr(x\in S)\,dx+o(1). \tag{4}
$$
Here $\sum_{I\in\mathcal B}EU_I1_{E_n}=O(T/L)$, and the scaling divides all $n$-costs by $T$.

At almost every $x$ with $f'(x)\ne0$, every sufficiently small ancestor containing $x$ has absolute difference of its two child averages at least $|f'(x)|l/4$ by differentiability. A stop implies its single empirical gain is bounded. On $E_n$ this forces the absolute empirical difference to be $\le C/\sqrt{nl}$ for either score. Bernstein therefore bounds the stop probability on $E_n$ by $C\exp(-c n l^3 |f'(x)|^2)$, increasing $C$ for small exponents. The remaining finitely many larger ancestors have stop probability tending to zero, since a fixed finite refinement detects some nonconstant averages and gains order $n$ by the law of large numbers. Summing the geometric scales and capping by one gives
$$
\limsup_n\Pr(x\in S)\le C\exp(-c' L^3|f'(x)|^2).
$$
Apply reverse Fatou in (4) for fixed $L$, then use $L^2 u^2 e^{-c'L^3u^2}\le C/L$. Thus $\limsup_n|R_n-R_{n,L}|\le C/L$. Flat parts need no stop probability estimate.

### 3. Local limit and integration

Write $s_n(x)=T|I|$ for the block containing $x$. At a differentiability point that is also a Lebesgue point of $|f'|^2$, take any subsequence on which $s_n\to s\in[\eta L,L]$. For $b=f(x)>0$, $a=|f'(x)|>0$, put $h=s(a^2/b)^{1/3}$. The joint multinomial CLT on any fixed depth of the block gives independent Gaussian standardized Haar noises and root noise. Indeed the normalized leaf count covariance tends to $b$ times identity since all cell probabilities vanish, and individual summands vanish after normalization. The linear expansion of $f$ gives split signal squared $b\,pq h^3/4$ at the root and the same formula at child lengths. A reflected sign of the slope changes no law. Twice log likelihood gain equals the least squares gain divided by $b$, up to $o_P(1)$ at each fixed split, by Taylor expansion. All fixed depths are available eventually. Gaussian score ties have probability zero. The limiting expected block cost at fixed depth is therefore $b$ times the corresponding Gaussian cost, using (3) for uniform integrability. The full fit agrees with the depth-truncated fit whenever the full winner has fewer splits than the depth. By (3) and bounded $A_I$ at this point the error vanishes uniformly as depth grows, also for the truncated costs.

Consequently the expected block cost divided by $s_n$ differs by $o(1)$ from
$$
(f|f'|)^{2/3}r_{t(x)}\!\left(s_n(f'^2/f)^{1/3}\right).
$$
At $f'=0$ use the same recursion with all signals and biases zero, giving a bounded expected block cost independently of $L$ by the noise argument. Where $f=0$, $f'=0$ almost everywhere and the least squares block cost tends to zero by the fixed-depth variance bound and truncation.

For fixed $L$, (3) divided by $s_n$ is dominated in expectation on $E_n$ by $C/L+C L^2$ times a local average of $|f'|^2$ with the constant term separate. These block averages converge in $L^1$ by continuous approximation, hence are uniformly integrable. Integrating the block cost divided by $s_n$ gives exactly $R_{n,L}$. In sending $L\to\infty$ one can bound the limiting expected block cost by $C(1+s\,a^{2/3})$ uniformly even near zeros of $b$. Indeed apply the Gaussian unit-scale refinement argument in lengths $s a^{2/3}$, with noise variance $b\le M$ and price $\lambda>Mt_*$ for least squares. For likelihood use the unit-variance result multiplied by $b$. This gives an integrable bound after division by $s$. In the lattice case $\log s_n$ equals $\log T$ modulo $d$. Thus the large-length limits of the Gaussian recursion and (4) prove the formulas (equivalently take subsequences of the phase throughout).

## A second functional at large prices

For nonlattice $p$, as $t\to\infty$,
$$
t^{-2/3}C_p(t)\longrightarrow
A_p=\frac{1-p^3-q^3}{24\mu}\left(\frac4{pq}\right)^{2/3}.
$$
Indeed rescale lengths by writing $h=t^{1/3}l$ and divide all costs and gains by $t$. This gives price one and noise variance $1/t$. The large-root error bound for the renewal approximation is uniform for $t\ge t_0>t_*$ in these new units. The same moment proof works with noise bounded in variance by $1/t_0$, and the probability of stopping at a large root is bounded by $C\exp(-cl^3)$ uniformly. For fixed upper length the finite-depth approximation is uniform by the split count tail. As noise vanishes, the deterministic rule cuts whenever $pq l^3/4>1$, since below that threshold every descendant also has negative gain. Ties occur at a countable set of root lengths, null in the excess integral. Dominated convergence followed by removal of the upper cutoff gives the deterministic limit. At a uniform point the final length is $(4/(pq))^{1/3}e^{-V}$ with $V$ the limiting excess. Its expected square divided by 12 gives $A_p$.

Consequently, taking $n\to\infty$ first and then $\lambda\to\infty$, the expected loss multiplied by $n^{2/3}\lambda^{-2/3}$ tends to
$$
A_p J(f)\quad\text{for likelihood},\qquad
A_p\int |f'|^{2/3}\quad\text{for least squares}.
$$
For the latter use the scalar asymptotic uniformly over $t\ge\lambda/M$. This is an iterated limit, with no assertion about a growing price in the sample theorem.

## Numerical check

[Simulation and raw results](../sim/priced_fraction/README.md) evaluate (1) at finite cutoffs. For $p=0.4$ the estimates are about 1.425, 1.55, 1.84 and 2.40 at prices 6, 8, 12 and 20. These are Brownian estimates, with no rigorous truncation error bars.

At price 6 the independent sample calculation for $f(x)=1/2+x$ and $w_n=n^{-2/3}$ gave scaled losses divided by $J$ of 1.380, 1.403 and 1.420 at $n=10^4,10^5,10^6$ respectively, each with standard error about 0.005.
