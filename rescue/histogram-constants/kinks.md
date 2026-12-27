### A lower bound by charging every change of slope

**Proposition 9 (Paper, unrefereed).** With the normalization of section 1,
$$
 \beta\ \ge\ \frac{2}{3\pi}C^{3/2},\qquad
 c\ \ge\ \frac{4\gamma}{3\pi}C^{3/2}>0.00938 .
$$
This uses the penalized definition of [`kinkLim`](../lean/PhiFinite/ConstDensity.lean) and [`lawC_eq_zeta`](../lean/PhiFinite/ConstZeta.lean). It does not require uniqueness of the ground state or the convergence of the plain kinks in section 2.

**Idea.** A step function can earn a large sum $\sum s_i\Delta W_i$ by changing sign often. Charge it both for the size of the slopes and for the variation. At each positive height of the step function the remaining gain is bounded by the upward moves of a Brownian motion with negative drift, after a fixed charge per move.

**Proof.** Write $X_t=W_t-\mu t$, $\mu>0$. For any $h>0$,
$$
 \mathbb E\sup\sum_j(X_{b_j}-X_{a_j}-h)
 \le \ell\,\frac{\mu}{e^{2\mu h}-1},
$$
where the supremum runs over finite collections of intervals in $[0,\ell]$ with disjoint interiors, including the empty collection. This is a bound on upward truncated variation. Reflect $h+X$ in $[0,h]$, writing $Y=h+X+L-U$ with $L,U$ the increasing pushes at $0,h$ respectively, starting at zero. These can be constructed by alternating one-sided reflections using the running minimum or maximum until the other wall is hit. There are only finitely many such crossings on a compact interval by uniform continuity. Every summand is at most $U_{b_j}-U_{a_j}$. Use Itô's formula with
$$
 f'(y)=\frac{e^{2\mu y}-1}{e^{2\mu h}-1}.
$$
The lower push vanishes, the upper contributes $-U_\ell$, and $f''/2-\mu f'=\mu/(e^{2\mu h}-1)$. Since $f(Y_\ell)\le f(h)$, this calculation gives $\mathbb E U_\ell$ **at least** the displayed rate times $\ell$ when started at the top. For the required upper bound instead start the reflection at **zero**, $Y=X+L-U$. The same increment inequality holds and $f(Y_\ell)\ge f(0)$, giving the stated upper bound.

For a step function $s$ on the partition put $V_0(s)=\sum|\kappa_p|+|s_1|+|s_{\rm last}|$, its variation after extending by zero. For $q,\lambda>0$ consider
$$
 \sum_i s_i\Delta W_i-q\int s^2-\lambda V_0(s).
$$
Integrate over levels $v>0$ of $s$ and $-s$. On each component interval of $\{\pm s>v\}$ the integrand is the increment of $\pm W(t)-2qvt$ minus $2\lambda$, since each component has two ends. The preceding pathwise supremum allows the intervals to depend on the whole path. Thus the expectation of the display is bounded above by
$$
 2\ell\int_0^\infty\frac{2qv}{e^{8q\lambda v}-1}\,dv
 =\frac{\ell\pi^2}{96q\lambda^2}.
$$
This uses only step sums. No stochastic integral with the selected slopes is needed.

Now take $s_i=\Delta W_i/L_i$ on the [penalized chain](phi-law-finite.md) with no forbidden points. Both $\sum s_i\Delta W_i$ and $\int s^2$ equal its noise. For fixed mesh $\delta$ and penalty parameter $e$, the two end charges divided by $\ell$ vanish in mean since $s_i^2\le F/\delta$ and $\mathbb EF=O(\ell)$. In the order $\ell\to\infty$ through even cell counts, $\delta\downarrow0$, $e\downarrow0$, the unpenalized cost per length tends in mean to $C$ by the price bound in Lemma 1 of that note. The noise share therefore tends in mean value to $N=2C/3$ by [scaling](brownian-constant.md). The expected variation per length tends to $\beta$ in the same order by `kinkLim_spec` (eventual bounds suffice throughout). Hence
$$
 (1-q)N\le \lambda\beta+\frac{\pi^2}{96q\lambda^2}.
$$
Choose $q=1/4$, $\lambda=\pi/\sqrt{6N}$. This gives $\beta\ge\sqrt6\,N^{3/2}/(2\pi)$. The decimal uses section 3a of the [Brownian note](brownian-constant.md). For $S_n=\sum_{k=1}^n k^{-1/2}$, convex midpoint and trapezoid bounds on the tail give
$$
 2\sqrt{n+1/2}-S_n\le\sqrt{2\pi}\,\gamma\le 2\sqrt n+1/(2\sqrt n)-S_n.
$$
Indeed $\sqrt{2\pi}\,\gamma=\lim_m(2\sqrt m-S_m)$ by the zeta formula, or by differencing at $m$ and $2m$ in the alternating series. At $n=1024$ these bounds give $0.58259<\gamma<0.58260$. [Arithmetic check](../sim/constc/bound.py). $\square$

**Simulation.** Inserting the lower endpoint $0.2075$ of the earlier [95% interval](brownian-constant.md) gives $c>0.0233$ at the same confidence under the sampling assumptions. This last number is statistical.

