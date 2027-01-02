# Stability of exact histogram selection under pilot aggregation

This paper argument uses the quantitative estimates of [regular-exact.md](https://github.com/JonasMoss/phorogram/blob/47739f7/oracle/notes/regular-exact.md) at 47739f7, called E below. It goes beyond the Lean proof of [exact_choice_unit](https://github.com/JonasMoss/phorogram/blob/47739f7/oracle/lean/RegularSecond/Spline/Main.lean). We work in exact arithmetic.

For the frozen single-feature rule, [exact_empirical_unit](../../../lean/RegularSecond/Aggregate/Empirical.lean) now proves exact recovery in probability. Its [proof](../../../lean/RegularSecond/Aggregate/README.md) uses fourth moments and a uniform margin of 1/(240n). [Gain.lean](../../../lean/RegularSecond/Aggregate/Gain.lean) proves expected regret $o(\gamma_n)$ and a limiting gain ratio of one for the smallest minimizer. The stronger polynomial rates below are paper results.

## Setting

Take iid observations on $[0,1]$ from a fixed nonuniform density $f\in H^1$ with
$\sup_{0<t\le h}\|f'(\cdot+t)-f'\|_{L^2(0,1-t)}=O(\sqrt h)$.
This is the intrinsic $B^{3/2}_{2,\infty}$ assumption. Write $P,P_n$ for the population and empirical laws, $B_m$ for cell averaging and $H_m$ for the empirical histogram on $m$ equal cells. Define
$$
L_m=\|H_m-f\|^2,\quad M_m=\mathbb E L_m,\quad
L_*=\min_{m\ge1}L_m,\quad
\mathcal M_n=\{m\in\mathbb N:n^{1/3}/\log n\le m\le n^{1/3}\log n\}.
$$
Let $\tilde m$ be the smallest global minimizer. Choose $\hat m$ minimizing $Q_m(g)=\|H_m\|^2-2\langle H_m,g\rangle$ on $\mathcal M_n$, breaking ties downward. Norms are Lebesgue $L^2$ norms. Put
$$
m_0=(n\|f'\|^2/6)^{1/3},\qquad s_n=n^{-5/6},\qquad
\gamma_n=\|f\|\sqrt{m_0\log m_0}/n\asymp s_n\sqrt{\log n}.
$$
Overwhelming probability means failure at most $O(n^{-D})$ for any prescribed fixed $D$, with constants allowed to depend on $D$. All claims are pointwise in $f$.

## Theorem 1. Stability under perturbations

Let $g_{jn}$ be the empirical least-squares continuous linear spline fits on $\lceil c_j n^{1/4}\rceil$ equal cells for a fixed finite list of positive constants. Consider
$$
g_n=\sum_j w_{jn}g_{jn}+\sum_l v_{ln}u_{ln},
\qquad r_n=\sum_l v_{ln}(u_{ln}-f).
$$
The auxiliary $L^2$ pilots may form a growing finite list. All pilots and weights may be measurable functions of the entire sample. Weights are nonnegative, sum to one across both lists and are shared across counts. No positive lower bound on the total spline weight is required.

Suppose for some fixed $b>0$, overwhelmingly,
$$
\max_{m,k\in\mathcal M_n}|\langle H_m-H_k,r_n\rangle|\le Cs_n n^{-b}. \tag{1}
$$
Then for some $a>0$,
$$
\Pr(\hat m\ne\tilde m)=O(n^{-a}),\qquad
\mathbb E[L_{\hat m}-L_*]=O(n^{-5/6-a}).
$$
Consequently $\inf_m M_m-\mathbb E L_{\hat m}=\gamma_n(1+o(1))$ by the [smooth hindsight formula](https://github.com/JonasMoss/phorogram/blob/47739f7/oracle/notes/regular-formula.md). No agreement check is assumed.

### Proof

Take $\eta=1/100$, $\mathcal W=\{m:|m-m_0|\le m_0^{3/4+\eta}\}$ and $m_1$ nearest to $m_0$. Eventually $\mathcal W\subset\mathcal M_n$. We use the following inputs from E.

1. Overwhelmingly, $L_m-L_{m_1}\ge\gamma_n$ outside $\mathcal W$ (E §2.1). For counts below the menu use $L_m\ge\|f-B_mf\|^2\ge c/m^2\gg n^{-2/3}$, by the bias limit and the fact that a continuous nonconstant density cannot be constant on every cell of any finite grid. This bypasses the small-count noise bound in E, which needs an additional $O(\log n/n)$ term. Each spline criterion also exceeds its value at $m_1$ by at least $c\gamma_n$ outside $\mathcal W$ on the menu. In E §4.1 the quadratic term at the edge dominates both $\gamma_n$ and the linear error, and the far-region separation is at least of order $n^{-2/3}$.
2. On $\mathcal W$, each $Q_m(g_{jn})-L_m$, after subtracting an $m$-independent random constant, is overwhelmingly bounded in absolute value by $Cs_n$ by E (9'), since $n^{-9/8}m_0^{3/4+\eta}=O(s_n)$. Off a deterministic exceptional subset $J_j\subset\mathcal W$, the bound improves to $Cs_n n^{-(1/24-\eta)}$ by E (8'). The squared-distance criterion of E differs from $Q$ by an $m$-independent term.
3. Except with probability $O(n^{-a_0})$ for some $a_0>0$, every count in $J=\bigcup_j J_j$ has loss at least $c\gamma_n$ above the window minimum, by E §4.2 and a finite union bound. E Theorem A bounds the probability of a global loss gap at most $t s_n/\sqrt{\log n}$ by $Ct+Cn^{-1/7}$, counting ties with multiplicity.

Use the identity
$$
Q_m(g_n)=\sum_j w_{jn} Q_m(g_{jn})+
\big(\sum_l v_{ln}\big)Q_m(f)-2\langle H_m,r_n\rangle .
$$
The last term varies by at most $2Cs_n n^{-b}$ by (1). Since $Q_m(f)=L_m-\|f\|^2$, convexity and step 1 localize both minimizers in $\mathcal W$ overwhelmingly. By step 2, centering the last term at $m_1$ and combining the individual constants gives error at most $Cs_n$ there and $Cs_n n^{-d}$ off $J$, with $d=\min(b,1/24-\eta)>0$.

Hence regret is at most $2Cs_n$ on this overwhelming event. Intersecting with the separation event of step 3, both minimizers avoid $J$ since $s_n=o(\gamma_n)$. Regret there is at most $2Cs_n n^{-d}$. A mismatch requires a gap this small. Apply step 3 with $t=2Cn^{-d}\sqrt{\log n}$ to obtain the probability claim for any $0<a<\min(a_0,d,1/7)$.

On the overwhelming event the $2Cs_n$ regret bound contributes at most $2Cs_n\Pr(\hat m\ne\tilde m)$ in expectation. On its complement use $L_{\hat m}\le 2\max\mathcal M_n+2\|f\|^2$ and $D=3$. This proves the expectation bound. $\square$

## Corollary 2. A derivative condition

A sufficient condition for (1) is $r_n\in H^1$ with $\|r_n'\|\le Cn^{-1/6-\delta}$ overwhelmingly for some $\delta>0$. By the triangle inequality it suffices to bound the weighted sum of individual auxiliary derivative errors at this rate.

**Proof.** Write $\xi=P_n-P$. For every $r\in H^1$,
$$
\langle H_m,r\rangle-P_n r
=-\langle f-B_m f,r-B_m r\rangle+\xi(B_m r-r).
$$
The first term is bounded by $Cm^{-2}\|f'\|\|r'\|$ by Poincaré. On each cell $I=[a,b)$ use absolute continuity to write
$$
\int_I (B_m r-r)\,d\xi
=\int_a^b r'(t)\left[\frac{b-t}{b-a}\xi(I)-\xi([t,b))\right]dt .
$$
No grid endpoint is observed almost surely. Overwhelmingly every interval of length at most $h_{\max}=1/\min\mathcal M_n$ has $|\xi(I)|\le C(\sqrt{h_{\max}\log n/n}+\log n/n)$. Use Bernstein and a union bound for intervals with endpoints on a mesh of spacing $n^{-2}$ and length at most $h_{\max}+2n^{-2}$, then bracket arbitrary intervals from inside and outside. The population cost of bracketing is $O(n^{-2})$ since $f$ is bounded. Summing the cell bounds and using $\|r'\|_1\le\|r'\|$ yields simultaneously for every $r$,
$$
\max_{m\in\mathcal M_n}|\langle H_m,r\rangle-P_n r|
\le Cn^{-2/3}\log^2 n\,\|r'\|.
$$
Apply this pathwise to $r_n$ and subtract at two counts to prove (1) for every $0<b<\delta$. $\square$

## Corollary 3. Fixed projection models with exponential weights

Add any fixed finite dictionary of fixed finite-dimensional subspaces $V_l\subset H^1[0,1]$, using the continuous representatives. Fit each by empirical least squares, $u_{ln}=\sum_i(P_n\phi_{li})\phi_{li}$ in any fixed orthonormal basis of $V_l$. Include at least one of the spline candidates from Theorem 1. Write $\mathrm{CV}_V$ for the squared norm of the fit minus twice the average of its leave-one-out predictions at the omitted observations, calculated for the fixed space $V$.

Suppose each retained model receives weight proportional to
$$
\exp\{-\lambda n\,\mathrm{CV}_V+A_{Vn}\}
$$
with fixed $\lambda>0$. Allow arbitrary data-dependent screening and offsets, provided one fixed-multiplier spline is always retained and the maximum absolute retained offset is $o(n)$ overwhelmingly (bounded by a deterministic $o(n)$ sequence on the stated events). A common additive offset can always be dropped. Then Theorem 1 holds.

**Proof.** For the projection kernel $K_V$, expanding the leave-one-out sum gives
$$
\mathrm{CV}_V=\frac{2P_n[K_V(x,x)]-(n+1)\|u_{Vn}\|^2}{n-1}.
$$
On each fixed space the finitely many basis functions are bounded. Hoeffding gives $\|u_{Vn}-\Pi_V f\|_{H^1}=O(\sqrt{\log n/n})$ overwhelmingly, where $\Pi_V$ denotes population projection. Thus $\mathrm{CV}_V=-\|\Pi_V f\|^2+o(1)$ overwhelmingly, simultaneously before any screening.

For the retained reference spline with $k\asymp n^{1/4}$ cells, $\sup_x K_V(x,x)\le Ck$ since point evaluation squared on a linear piece is bounded by $Ck$ times its cell integral of the square. Each of its $k+1$ orthonormal basis functions is bounded by $C\sqrt{k}$. Hoeffding and a union bound give $\|u_{Vn}-\Pi_V f\|=O(k\sqrt{\log n/n})=o(1)$ overwhelmingly. Uniform convergence of the linear interpolant to $f$ implies convergence of the projection in $L^2$. The reference score is therefore $-\|f\|^2+o(1)$ overwhelmingly.

For $f\notin V_l$, the limiting score disadvantage is $\|f-\Pi_{V_l}f\|^2>0$. Comparing to the reference spline, the total weight on all such models is $O(e^{-cn})$ overwhelmingly for some $c=c(f)>0$ by finiteness. Their derivative errors are uniformly bounded there. The remaining fixed models satisfy $f\in V_l$, so their derivative errors are $O(\sqrt{\log n/n})$ overwhelmingly. Hence $\|r_n'\|=O(\sqrt{\log n/n})$ overwhelmingly. Apply Corollary 2 with any $0<\delta<1/3$. $\square$

## The practical rule

In [regular.py](regular.py) the 18 spline multipliers are fixed. For each centered unit-norm triangle $h$ the fixed space is $\operatorname{span}(1,h)$, with fit $1+(P_nh)h$. Its score satisfies
$$
n(\mathrm{CV}_V+1)=n[2P_n(h^2)-(n+1)(P_n h)^2]/(n-1).
$$
Dropping the common $-n/4$ term gives $\lambda=1/4$, spline offset $-\min(k,2n^{1/4})/2$ and triangle offset $-\log N_h$ where $N_h$ counts the centers at that width. The screen $\sqrt n P_n h\ge4$ is permitted. The revised rule retains the uniform candidate permanently with its constant offset $1/2$ after common centering. Duplicate spline resolutions may be merged. This proves exact recovery and the expected-regret rate for the aggregate itself.
For the [two-feature variant](hats.py) the top-24 screen chooses from a fixed dictionary of spaces $\operatorname{span}(1,h_i,h_j)$ with disjoint raw hat supports. Put $d_i=-\min h_i$. Then $(h_i+d_i)(h_j+d_j)=0$, giving $\rho=\langle h_i,h_j\rangle=-d_id_j$ and $P_n(h_ih_j)=\rho-d_iP_n h_j-d_jP_n h_i$. The two centered features are linearly independent since their raw supports are disjoint and leave an interval uncovered. Inverting their Gram matrix with diagonal one and off-diagonal $\rho$ gives the fitted coefficients and the diagonal-kernel contribution in the pair score. Its offset is $-\log(N_i N_j)$. Thus the fixed-space formula applies also after this data-dependent screening.

The revised rule uses no agreement check. If an earlier version returns an endpoint spline's choice when the two endpoints agree, view this as switching all weight to that spline on this event. Theorem 1 still applies since the residual becomes zero there. For an arbitrary fallback the two-spline agreement argument alone gives exact recovery in probability but no such expected-regret conclusion. The proof does not certify floating-point computations, unbounded domains, or a growing feature dictionary without a separate check of (1) or Corollary 2.
