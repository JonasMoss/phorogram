# Hindsight for the weighted spline and local triangle selector

This is a paper argument for the mathematical rule in [regular.py](original/regular.py), in exact arithmetic. It uses the [unit-interval exact-choice theorem](https://github.com/JonasMoss/phorogram/blob/47739f7/oracle/lean/RegularSecond/GoalsFormula.lean) and, for the stronger conclusions, the estimates in [regular-exact.md](https://github.com/JonasMoss/phorogram/blob/47739f7/oracle/notes/regular-exact.md) at the same revision. The new arguments below have not been formalized in Lean or independently refereed.

## Statement

Fix a nonuniform density $f$ on $[0,1]$ in the intrinsic space $B^{3/2}_{2,\infty}$. Equivalently assume $f\in H^1$ and the $L^2$ modulus of $f'$ is $O(\sqrt t)$. Let $P$ and $P_n$ be the population and iid empirical measures. Let $H_m$ be the empirical histogram on $m$ equal cells, $L_m=\|H_m-f\|_2^2$, $M_m=\mathbb E L_m$, and $L_*=\min_{m\ge1}L_m$. Take
$$
\mathcal M_n=\{m\in\mathbb N:n^{1/3}/\log n\le m\le n^{1/3}\log n\}.
$$
The implemented criterion for a pilot $g$ is
$$
Q_m(g)=\|H_m\|^2-2\langle H_m,g\rangle,
$$
which differs from squared distance by a constant in $m$. Use the least count to break ties. Write $\tilde m$ for the global loss minimizer with that convention.

**Proposition.** For the implemented selector, $\Pr(\hat m=\tilde m)\to1$. Using the paper estimates cited above, both with and without the preliminary agreement check we obtain, for some $a>0$,
$$
\Pr(\hat m\ne\tilde m)=O(n^{-a}),\qquad
\mathbb E[L_{\hat m}-L_*]=o(n^{-5/6}).
$$
Consequently, with $m_0=(n\int(f')^2/6)^{1/3}$ and $\gamma_n=\|f\|_2\sqrt{m_0\log m_0}/n$,
$$
\inf_m M_m-\mathbb E L_{\hat m}=\gamma_n(1+o(1)).
$$
The last implication uses the [smooth hindsight formula](https://github.com/JonasMoss/phorogram/blob/47739f7/oracle/notes/regular-formula.md). All limits are pointwise in $f$.

## 1. Short proof for the implementation

The first and last spline fits have respectively $\lceil0.1 n^{1/4}\rceil$ and $\lceil8 n^{1/4}\rceil$ cells. The [proved Lean theorem exact_choice_unit](https://github.com/JonasMoss/phorogram/blob/47739f7/oracle/lean/RegularSecond/Spline/Main.lean) gives, separately for each, an event of probability tending to one on which its menu minimizer equals the unique global loss minimizer. On the intersection, the implementation returns their common answer. The union bound proves exact recovery for any measurable fallback. This reasoning alone gives no second-order expected regret estimate for an arbitrary fallback.

## 2. Why the actual local pilot works independently of the check

The global candidates are the 18 fixed positive spline multipliers in the code. Duplicate resolutions may be merged. For a spline with $k$ cells its log weight is
$$
-[n(\mathrm{CV}_k+1)+2\min(k,2n^{1/4})]/4.
$$
The extra uniform component disappears for $n>10^4$. Each triangle is a fixed bounded Lipschitz function $h$ with integral zero and squared norm one after centering and scaling. Its pilot is $g_h=1+(P_n h)h$. If screened in, its log weight is $-n(\mathrm{CV}_h+1)/4-\log N_h$, with $N_h$ the fixed number of centers at that width. Otherwise its weight is zero. The combined pilot is a convex combination with the same weights for every $m$. No independence between weights and data is used.

Call an event overwhelming if its complement is $O(n^{-D})$ for any prescribed fixed $D$, with constants allowed to depend on $D$ and $f$.

### Misspecified local models

For each fixed triangle let $f_h=1+(Ph)h$, the population projection. The leave-one-out score satisfies
$$
\mathrm{CV}_h+1=\frac{2P_n(h^2)-(n+1)(P_n h)^2}{n-1}.
$$
By Hoeffding and finiteness, simultaneously $\mathrm{CV}_h=-\|f_h\|^2+O(\sqrt{\log n/n})$ with overwhelming probability.

For comparison take just the spline with $k=\lceil n^{1/4}\rceil$. Write $K_k$ for its projection kernel, $g_k$ for its fit and $\Pi_k$ for population projection. Its score is
$$
\mathrm{CV}_k=\frac{2P_n[K_k(x,x)]-(n+1)\|g_k\|^2}{n-1}.
$$
The linear spline inverse inequality gives $\sup_x K_k(x,x)\le Ck$ (bound the squared value on one cell by $Ck$ times the cell integral of the square). Apply Hoeffding to each of the $k+1$ orthonormal basis coefficients, each basis function bounded by $C\sqrt{k}$. A union bound gives $\|g_k-\Pi_k f\|=O(k\sqrt{\log n/n})=o(1)$ overwhelmingly. Since $\Pi_k f\to f$ in $L^2$, the reference score tends to $-\|f\|^2$ on these events and its penalty divided by $n$ vanishes.

Thus every $h$ with $f_h\ne f$ has a fixed positive limiting score disadvantage $\|f-f_h\|^2$. The total normalized weight of these candidates is $O(e^{-bn})$ for some $b=b(f)>0$ overwhelmingly, by comparison with the one spline. If none are misspecified the total is zero. Their contribution to any criterion difference is exponentially small since the triangle fits are uniformly bounded, $\int H_m=1$, and $\|H_m\|^2\le m$.

### Correctly specified local models

If $f_h=f$, then $g_h-f=(P_n-P)h\,h$. Let $B_m$ denote cell averaging. Up to a constant independent of $m$, the difference $Q_m(g_h)-L_m$ is
$$
-2[(P_n-P)h]\,[P_n B_m h-Ph].
$$
Simultaneous Hoeffding bounds over the finite dictionary and polynomial menu give $|(P_n-P)h|+|(P_n-P)B_mh|=O(\sqrt{\log n/n})$ overwhelmingly. Moreover
$$
|P(B_mh-h)|=|\langle f-B_mf,h-B_mh\rangle|\le C m^{-2}
$$
by cellwise Poincaré. Since the smallest menu count has order $n^{1/3}/\log n$, the criterion error after centering is uniformly $O(\log n/n)$. This treats the exceptional case where a true triangle retains substantial weight.

### Combining the estimates

Here we use the quantitative paper argument, beyond the bare exact-choice statement. Put $\eta=1/100$, $\mathcal W=\{m:|m-m_0|\le m_0^{3/4+\eta}\}$ and let $m_1$ be the nearest integer to $m_0$. For each of the finitely many spline multipliers, sections 2.1, 3.4 and 4.1 of regular-exact.md give the following on overwhelming events.

1. The global loss minimizer lies in $\mathcal W$. Outside $\mathcal W$ on the menu, each spline criterion exceeds its value at $m_1$ by at least a constant times $\gamma_n$ for large $n$. Indeed the lower bound in section 4.1 divided by $\gamma_n$ diverges at the edge of the window and the far region has separation of order at least $n^{-2/3}$.
2. On $\mathcal W$, after subtracting a random constant independent of $m$, each spline criterion differs from $L_m$ by $O(n^{-5/6})$ by (9'). Off its deterministic exceptional set $\mathcal J_j$ the stronger bound (8') is $O(n^{-7/8+\eta})$.

Take the finite intersection. The correct triangles satisfy both conclusions by the preceding estimate and section 2.1. Discarding misspecified components and renormalizing changes menu criterion differences by at most an exponentially small quantity (the spline kernel bound also gives $\|g_k\|_\infty\le Ck$). Linearity of $Q_m$ in convex mixtures transfers both conclusions with exceptional set $\mathcal J=\bigcup_j\mathcal J_j$. This also covers the agreement branch by putting all weight on the first spline when it fires.

Thus overwhelmingly the chosen count lies in $\mathcal W$ and
$$
0\le L_{\hat m}-L_*\le Cn^{-5/6}.
$$
By section 4.2 applied separately to each exceptional set and a finite union bound, except with probability $O(n^{-a_1})$, their union lies at loss at least $c\gamma_n$ above the window minimum. Both minimizers therefore avoid the union, and regret is at most $Cn^{-7/8+\eta}$. A mismatch now requires a loss gap that small. Theorem A gives probability $O(n^{-1/24+\eta}\sqrt{\log n}+n^{-1/7})$ for this gap. This proves the claimed polynomial failure bound.

Finally regret is zero on agreement with hindsight. On the overwhelming event use the $Cn^{-5/6}$ bound times the failure probability. On its complement use $L_{\hat m}\le2\max\mathcal M_n+2\|f\|^2$ and take $D=3$. This proves the expectation claim. The finiteness and fixed geometry of the local dictionary matter in this argument. The proof does not cover widths shrinking arbitrarily with $n$, numerical roundoff, or a change of domain.
