# Exact recovery on the eight-phase integer menu on the line

**Status.** [Phases.joint_recovery_rate](../lean/RegularSecond/Aggregate/PhaseExcess.lean) proves the joint theorem below for the frozen ten-pilot rule in real arithmetic, against all positive integer counts at all eight phases. The separate mean bound is stronger. Under (S) alone, expected regret is $O(s(n^{-\alpha}+r_n))=o(s)$ for some $\alpha>0$. Exact recovery follows when $r_n\sqrt{\log n}\to0$, including under $f'\in L^1$ or a half-log moment. The general weight choices and off-diagonal variant remain paper results. See the [formal proof](#formal-rate-reduction) below. A second AI reviewer checked the rates and phase comparisons. The paper proof awaits human review.

## Result

Sample independently from a fixed density $f\in H^1(\mathbb R)$. For positive integers $m$ and $p=0,\ldots,7$, write $G=(m,b)$ with $b=p/8$. The edges are $(j+b)/m$ for $j\in\mathbb Z$. Let $H_G$ be the empirical histogram, $f_G$ the bin averages, $L_G=\|H_G-f\|_2^2$, $M_G=\mathbb E L_G$. Use the menu
$$
\mathcal A_n=\{(m,p/8):m,p\in\mathbb Z,\ n^{1/3}/\log n\le m\le n^{1/3}\log n,\ 0\le p<8\}.
$$
Let $G_*$ minimize loss on this menu. Use lexicographic tie breaking throughout. Put
$$
m_0=(n\|f'\|_2^2/6)^{1/3},\quad s=\sqrt{m_0}/n,\quad
\gamma=\|f\|_2s\sqrt{\log m_0},\quad
r_n=\sup_{G\in\mathcal A_n,\ |m-m_0|\le m_0/2}\|f-f_G\|_1 .
$$
The derivative norm is positive since a constant cannot be a density on the line.

For a fixed finite nonempty list of positive $a$, fit empirical least-squares continuous linear splines $g_a$ with knot spacing $a^{-1}n^{-1/4}$ and a knot at zero. Let $\hat G$ minimize $\sum_a w_a\|H_G-g_a\|_2^2$ on $\mathcal A_n$, with arbitrary sample-measurable nonnegative weights summing to one and shared by all counts and phases. This includes the ten [lineMultipliers](../lean/RegularSecond/Aggregate/FrozenLine.lean) with [cvWeight](../lean/RegularSecond/Aggregate/Line.lean) divided by their positive sum. Normalization preserves every comparison. The [pick_spec and phase_spec](../lean/RegularSecond/Aggregate/Phases.lean) tie rules give exactly the stated joint minimizer.

**Theorem.** Assume (S), $\|f'(\cdot+t)-f'\|_2=O(\sqrt t)$ as $t\downarrow0$. There exist $c,C>0$ such that for large $n$
$$
\Pr(\hat G\ne G_*)+s^{-1}\mathbb E[L_{\hat G}-L_{G_*}]
\le C(n^{-c}+r_n\sqrt{\log n}).
$$
Thus $r_n=o(1/\sqrt{\log n})$ gives exact recovery in probability and expected regret $o(s)$. This holds if $f'\in L^1$ or $\int(\log^+|x|)^{1/2}f(x)\,dx<\infty$. There is a polynomial rate if $f'\in L^1$ or any positive absolute moment exists. For the off-diagonal criteria $\mathcal C^\circ$ of [regular-exact-line](regular-exact-line.md) the same theorem holds with the $r_n$ term deleted. This last variant changes the score, even if the weights stay the same.

Below E denotes [regular-exact-line](regular-exact-line.md), Q denotes [regular-second-order-line](regular-second-order-line.md), and overwhelming probability means failure $O(n^{-D})$ for any preassigned fixed $D$, with constants depending on $D$ and the fixed model. We give the quantitative details because a qualitative result for one anchored phase cannot justify comparing eight phase winners.

## 1. Localization and a joint gap estimate

Let $\mathcal W$ be the menu restricted to $|m-m_0|\le m_0^{3/4+1/100}$ and $G_1$ the nearest integer to $m_0$ with phase zero. Write $D_G=L_G-M_G$. By Q1 and Q2, overwhelmingly on the menu $D_G=o(m/n+m^{-2})$ uniformly, and $|D_G|\le C\gamma$ for $|m-m_0|\le m_0/2$. These bounds apply to the full polynomial list. In the central range
$$
M_G=F(m)+O(s),\qquad F(m)=m/n+\|f'\|_2^2/(12m^2),
\qquad F(m)-F(m_0)\asymp(m-m_0)^2/(nm_0).
$$
Elsewhere on the menu the leading risk separates from $F(m_0)$ by at least a fixed fraction of $m/n+m^{-2}$, by the unique minimum of $u+1/(2u^2)$ at one and the uniform bias expansion. Consequently outside $\mathcal W$, $L_G-L_{G_1}\ge\gamma$ overwhelmingly. This uses the divergence of $m_0^{2/100}/\sqrt{\log n}$ at the window edge.

Let $\Delta$ be the second loss minus the first on $\mathcal A_n$, counting ties. For $0<t\le1$,
$$
\Pr(\Delta\le t s/\sqrt{\log n})\le C(t+n^{-1/7}). \tag{1}
$$
Qualitatively E Theorem 1 applies directly with $\epsilon=1/8$. The Lean [gap_line](../lean/RegularSecond/LineGap/Main.lean) quantifies over [lineFamilies](../lean/RegularSecond/GoalsLine.lean), which does not list this menu. Here is the finite-list proof with a rate.

Fix a compact interval $I$ of positive probability. Condition on the observations outside $I$ and their count. Given this information the $N$ inside observations are iid from $f1_I/P(I)$ up to ordering. Use E §§3.2–3.3 directly on $\mathcal W$, without rounding. On a common coupling,
$$
L_G=\nu_G+w^TA_Gw+O(n^{-1}\log^{3/2}n)
$$
uniformly with overwhelming probability. Here $\nu_G$ is determined by the conditioning, $w$ is conditionally standard Gaussian on the common finite refinement, and $A_G$ are conditional bridge matrices. Indeed the at most two boundary bins contribute $O(\log n/n)$ by Bernstein. For inner bins expand $N_B-nP(B)=(N_B-Nq_B)+(N-nP(I))q_B$, $q_B=P(B)/P(I)$. The cross term is $O(\log n/n)$ by Bernstein since $m q_B$ is bounded. The remaining inner random squares admit the KMT coupling of E §3.3 over $O_I(m_0)$ bins per grid. These error events need only have small unconditional probability. In particular boundary-bin errors need not be small for every possible exterior configuration.

With $\sigma_I^2=2s^2\int_I f^2$ and $B_G=-A_G/\sigma_I$, E (6) gives $\mathrm{tr}(B_G^2)=1/2+o(1)$ and $\|B_G\|_{op}=O(m_0^{-1/2})$ whenever $|N-nP(I)|\le C\sqrt{n\log n}$. For $G\ne H=(k,b')$, E (4) and (6) give
$$
2\mathrm{tr}(B_G^2)-2\mathrm{tr}(B_G B_H)
\ge \frac{\int_I f^2(x)\,\|(k-m)x-(b'-b)\|_{\mathbb R/\mathbb Z}\,dx}{\int_I f^2}-o(1).
$$
The error is uniform since $|k-m|=o(m_0)$. **At the same width** the ratio is the circular phase distance, at least $1/8$. At different widths E Lemma 2 gives a fixed positive lower bound since $|k-m|\ge1$. Thus E Lemma 1 applies conditionally to the negative losses in units $\sigma_I$, with singleton cells and only self-closeness. The shifts of the forms may be arbitrary given the exterior. The approximation increases the normalized gap parameter by $O(n^{-1/6}\log^2 n)$, including the factor two for two order statistics. Integrate the conditional bound, add the localization and coupling failures and use $n^{-1/6}\log^2 n=O(n^{-1/7})$. This proves (1).

## 2. Uniform score control and a common exceptional set

Subtract the constant $\|g_a\|_2^2$ from each squared distance. E §§4.1–4.4 apply to the whole list for each spline. After a further random centering independent of **both** indices, the discrepancy from $L_G$ is overwhelmingly
$$
O(n^{-9/8}|m-m_0|+s)\qquad (|m-m_0|\le m_0/2),
$$
and $o(m/n+m^{-2})$ on the rest of the menu. The same bounds hold for the off-diagonal rule. Taking their convex combination preserves the bounds pathwise. Outside the window the central quadratic increase dominates the linear error since $m_0 n^{-1/8}=o(m_0^{3/4+1/100})$. Therefore both minimizers belong to $\mathcal W$ overwhelmingly, and on that event $L_{\hat G}-L_{G_*}\le Cs$.

For the sharper bound extend E §4.5. In its notation $u=f'$, $v=(\Pi f-f)'$, $u_*$ the dyadic averages at scale comparable to the knot spacing. The integral in E (10) is
$$
\int_0^1 \bar\psi(x)\,\mathsf b(mx-b)\,dx+O(n^{-1/4}),
\qquad \bar\psi(x)=\sum_{i\in\mathbb Z}(u_*v)(x+i),
\qquad \|\bar\psi\|_2^2\le C n^{-1/4}\log^2 n .
$$
Indeed $\mathsf b$ has zero mean on each shifted cell, the replacement errors use $\|u-u_G\|_2=O(m^{-1/2})$, $\|u-u_*\|_2+\|v\|_2=O(n^{-1/8})$, and folding uses $m i\in\mathbb Z$. The norm estimate is exactly the dyadic telescoping bound of E §4.5. Since the Fourier coefficients of $\mathsf b$ are $O(j^{-2})$ and its constant coefficient vanishes,
$$
\sum_{m\ge1}\sup_b\left|\int_0^1\bar\psi(x)\mathsf b(mx-b)\,dx\right|^2
\le C\sum_{j\ne0}j^{-2}\sum_{m\ge1}|\widehat{\bar\psi}(jm)|^2
\le C\|\bar\psi\|_2^2 .
$$
The shift contributes only a unit-modulus Fourier factor before Cauchy–Schwarz. At threshold $n^{-5/24}$ there are at most $Cn^{1/6}\log^2 n$ exceptional integers. Take all eight phases at these integers and union over the fixed pilots to obtain a deterministic set $J\subset\mathcal W$ of size at most $m_0^{0.51}$ eventually.

Off $J$ in the window the centered error is bounded by
$$
C s(n^{-1/24+1/100}+r_n). \tag{2}
$$
Indeed $m^{-2}n^{-5/24}=O(n^{-7/8})$, the linear drift is $O(n^{-7/8+1/300})$, and the stochastic terms of E §4.2 are smaller. The diagonal estimate E (8) contributes $O(n^{-11/12}+s r_n)$ plus smaller fluctuations. Only this diagonal needs $r_n$. The bound holds with the same centering as the coarse estimate. E (9) is uniform in phase, giving the claimed moment implications by $r_n\le C n^{-1/6}+2P(|X|>n^{1/3}/2)$. For integrable derivative use $r_n\le C m_0^{-1}\|f'\|_1$.

## 3. Exceptional counts lose by a fixed fraction of the gain

For some $c_0,c_1>0$,
$$
\Pr\left(\min_J L\le\min_{\mathcal W}L+c_0\gamma\right)=O(n^{-c_1}), \tag{3}
$$
with an empty minimum interpreted as infinity. For convergence alone E §§5.1–5.3 suffice, since the good comparison list can have zero phase throughout. We give rate details to avoid assuming a rate in Q7.

Use a new fixed compact interval $I=[-R,R]$. Split $D_G$ into centered sums of squared count deviations from bins wholly inside $I$ and all remaining bins. By Q2 with failure $O(n^{-3})$, the latter sums are uniformly at most $0.005\gamma$ in absolute value for large enough fixed $R$. Indeed these bins lie outside $[-R+1,R-1]$ eventually, and the leading constant of Q2 is independent of $R$. Also arrange $F_I=(\int_I f^2)^{1/2}\ge0.99\|f\|_2$. Unlike the conditioning in §1, use the unconditional KMT bridge of the full sample now. On inner bins the centered sums are jointly approximated by centered Gaussian quadratic forms $Z_G$ with uniform error $O_R(n^{-1}\log^{3/2}n)$ overwhelmingly. This follows by differencing the empirical CDF approximation over each bin as in E §3.3. The expectations of the squared increments agree exactly since both use $P(B)(1-P(B))$. Thus
$$
\sup_{\mathcal W}|D_G-Z_G|\le0.01\gamma
$$
except with probability $O(n^{-3})$.

Write $V_I=2F_I^2s^2$. The matrices have operator norm $O(1/n)$ and
$$
\mathrm{Cov}(Z_G,Z_H)/V_I
= F_I^{-2}\int_I f^2(x)\,v((k-m)x-(b'-b))\,dx+o(1),
$$
where $v(t)=\{t\}^2+(1-\{t\})^2$. To see this, the bridge trace calculation of E (6) now has prefactor $mk/n^2$ without the conditional count ratio. In each $m$-cell compare the $k$-grid to a grid of spacing $1/m$ matching its phase at the left edge. In units of that cell, its cuts move by $O(|k/m-1|)$, changing the sum of squared sublengths by that order, including cuts entering or leaving at endpoints. The equal-spacing sum is $v$ of the phase difference there. This periodic function is Lipschitz and the phase difference varies by $O(|k/m-1|)$ across a cell. Replacing $f^2$ by its cell value costs $O_I(m^{-1/2})$, and discarded boundary cells cost $O_I(m^{-1})$ after normalization. This proves the uniform formula, also giving variance $V_I(1+o(1))$.

For $|k-m|\ge T=\lceil\log n\rceil$ the covariance ratio tends uniformly to $2/3$ by Riemann–Lebesgue and uniform trigonometric approximation. Subtract the common average $\bar Z$ over $\mathcal W$ and set $X_G=-(Z_G-\bar Z)/\sqrt{V_I/3}$. Each row has only $O(T)$ nearby entries, so the normalized forms have variance $1+o(1)$ uniformly and covariance $o(1)$ for counts at distance at least $T$. Their operator norms are $O(m_0^{-1/2})$.

Put $\gamma_I=F_Is\sqrt{\log m_0}$. Apply the proof of [regular-ranking](regular-ranking.md) §3 Lemma 1 as in [regular-exact](regular-exact.md) §4.2.

* The one-variable exponential estimate and a union bound give $\max_J(-Z_G+\bar Z)\le0.87\gamma_I$ except with polynomially small probability, since $0.75(0.87)^2>0.51$.
* Take zero phase and every $T$th integer within $m_0^{0.74}$ of $m_0$. The list size is $N=m_0^{0.74+o(1)}$. The second-moment and Lipschitz-extension steps of that lemma give a 3-Lipschitz extension of the maximum of the $X_G$ on a set of overwhelming probability, with median at least $(1-0.01-o(1))\sqrt{2\log N}$. The lower tail at $0.01\sqrt{\log N}$ below this median is at most $N^{-0.01^2/18}$. Thus on this list $\max(-Z_G+\bar Z)\ge0.95\gamma_I$ except with polynomially small probability, since $(0.99-0.01/\sqrt2)\sqrt{0.74/0.75}>0.95$.

The comparison list has $M_G\le F(m_0)+O(s)$ by §1 and all window risks are at least $F(m_0)-O(s)$. Cancel $\bar Z$ and allow $0.02\gamma$ for the two approximation errors. This proves (3), for instance with $c_0=0.04$.

## 4. Conclusion and limits

By the coarse regret bound and $s=o(\gamma)$, (3) excludes both winners from $J$ except with polynomially small probability. Then (2) bounds regret by twice its right side. A different pair requires a loss gap at most this large, even for tied scores. Apply (1) with $t=C(n^{-1/24+1/100}+r_n)\sqrt{\log n}$, using the trivial probability bound when $t>1$. Absorb the logarithm on the polynomial term by decreasing the exponent. On the overwhelming event the expected regret contribution is at most $Cs\Pr(\hat G\ne G_*)$. On its complement $L_{\hat G}\le 2n^{1/3}\log n+2\|f\|_2^2$ by the empirical bin masses, so choosing $D=3$ suffices. This proves the theorem.

The loss minimizer over **all positive integer counts at these eight phases** also lies on the menu overwhelmingly by Q4, since $L_{G_1}=(1+o(1))F(m_0)$ there. The minimum exists since $\|H_G\|_2^2\ge m/n$. The same probability and expectation conclusions therefore hold with this enlarged discrete benchmark. They do not imply exact equality to continuous hindsight.

**Remaining question.** For the plain empirical pilot, a quarter-log moment alone does not give the required rate via E (9). E Proposition 3 warns that phase-independent centering of the diagonal can fail at the gap scale even on the anchored sublist for an individual spline. This is not a counterexample to exact recovery of the weighted eight-phase winner. A proof at that generality would need further control of the diagonal near competing minima or a different argument. No claim here covers kernel truncation or floating-point weights.

## Formal rate reduction

For the frozen rule in real arithmetic let $L_*$ be the infimum over **all** positive integer counts and the eight phases. Put $D_n=L_{\hat G}-L_*$ and let $F_n$ mean that the selected pair fails to be the unique loss minimizer. This counts ties as failures.

[PhaseRate](../lean/RegularSecond/Aggregate/PhaseRate.lean) proves under $H^1$ that the probability of two distinct pairs within $\eta s/\sqrt{\log n}$ of $L_*$ is at most $K(\eta+n^{-1/400})$, simultaneously for $0\le\eta\le1$ for all sufficiently large $n$. The exponent is weaker than in (1) and suffices for a polynomial remainder. The proof budgets a factor $n^{1/200}$ for the coupling constants. [PhaseMargin](../lean/RegularSecond/Aggregate/PhaseMargin.lean) compares the rounded anchor to the [uniform lower bound for distant grids](../lean/RegularSecond/LineFormula/Far.lean).

Write $p_n(t)$ for the outer probability that **no** pair on the search menu both attains $L_*$ and satisfies the following comparison for every pilot. For each pilot its score error at that pair minus its score error at the selected pair must be at most $t$. Here the score error is the squared distance to the pilot minus realized loss, up to a common additive term. These are [accurate and pilotTail](../lean/RegularSecond/Aggregate/PhaseJoint.lean).

Under (S), [pilot_polynomial](../lean/RegularSecond/Aggregate/PhasePilotRate.lean) gives $L,\beta>0$ such that eventually
$$
t_n=2n^{-(5/6+1/200)}+L n^{-5/6}r_n,\qquad p_n(t_n)\le n^{-\beta}.
$$
[Recovery](../lean/RegularSecond/Aggregate/PhasePaper.lean) and [mean regret](../lean/RegularSecond/Aggregate/PhaseExcess.lean) satisfy the following bounds for some $K,\alpha>0$ and all sufficiently large $n$, decreasing the exponent and increasing the constant if necessary.
$$
\begin{aligned}
\Pr^*(F_n)&\le K(n^{-\alpha}+r_n\sqrt{\log n}),\\
\mathbb E D_n/s&\le K(n^{-\alpha}+r_n).
\end{aligned}
$$
The first line requires resolving near ties. For the second, the pilot comparison directly bounds the size of the loss difference. The [spread estimate](../lean/RegularSecond/Aggregate/PhaseSpread.lean) gives $r_n\to0$ without a tail moment, so the second line implies $\mathbb E D_n=o(s)$ even when the first line does not imply recovery.

**Exceptional counts.** [exceptional_probability](../lean/RegularSecond/Aggregate/PhaseExceptional.lean) proves (3) under (S) with $c_0=1/100$ for any deterministic list of at most $m_0^{13/20}$ counts in $\mathcal W$, testing all eight phases. The proof uses a phase-zero witness with loss at most $F(m_0)-0.99\gamma$. Except with polynomially small probability each listed grid has loss at least its risk minus $0.96\gamma$, and its risk is at least $F(m_0)-0.01\gamma$ eventually. The proof uses the heavy and light bin estimates from the line formula.

[exceptional_rate](../lean/RegularSecond/Aggregate/PhaseExceptional.lean) also discharges the list conditions for the formal selector's own exceptional sets, taking a finite union over the ten pilots and all detecting phases. [PhaseFew](../lean/RegularSecond/Aggregate/PhaseFew.lean) uses a wider window of radius $m_0^{3/4+1/20}$ and a Fourier threshold proportional to $n^{-(1/6+1/100)}$. The sharper Fourier count in §2 remains a paper estimate.

**Quantitative localization.** [localization_rate](../lean/RegularSecond/Aggregate/PhaseLocalizationRate.lean) proves under (S) that for each fixed $0<\eta<1/4$, eventually
$$
\Pr^*\left(\exists G\in\mathcal A_n:\ L_G\le L_{\hat G}+\gamma,\quad
|m-m_0|>m_0^{3/4+\eta}\right)\le n^{-\eta/4}.
$$
This covers the selected grid and every menu minimizer simultaneously. In particular [pick_localization](../lean/RegularSecond/Aggregate/PhaseLocalizationRate.lean) gives $n^{-1/400}$ for $\mathcal W$. The curvature bound gives a common envelope for the deterministic risk gaps of these grids with mean $O(\gamma)$, using the existing expected regret theorem. Outside the window each gap exceeds a constant times $m_0^{1/2+2\eta}/n$. Markov's inequality then suffices. This polynomial estimate is weaker than the overwhelming probability in §1.

**Unrestricted attainment.** Let $L_\infty$ denote the infimum over all positive integer counts and the eight phases, and let $g_n=s/\sqrt{\log n}$. Under $H^1$ alone, [attainment_rate](../lean/RegularSecond/Aggregate/PhaseAttainment.lean) proves that except on an event of outer probability at most $2n^{-1/400}$ eventually, the menu attains $L_\infty$ and contains every grid with $L_G\le L_\infty+g_n$. Indeed, the rounded phase-zero reference puts $L_\infty+g_n$ below the distant-grid threshold. All counts within $m_0/2$ of $m_0$ belong to the menu eventually. The positive margin confines an approximating sequence to a finite set, so the infimum is attained.

Under (S), [window_attainment_rate](../lean/RegularSecond/Aggregate/PhaseAttainment.lean) puts all these grids inside $\mathcal W$ with failure probability at most $3n^{-1/400}$ eventually. This follows from the menu localization estimate since $g_n\le\gamma$ eventually and $L_\infty\le L_{\hat G}$.

**Local pilot errors.** [window_error_rate](../lean/RegularSecond/Aggregate/PhasePilotRate.lean) bounds differences of pilot errors simultaneously for the ten frozen pilots. Throughout $\mathcal W$ they are at most $\gamma/100$, and between unflagged counts they are at most $t_n$, except on an event of polynomially small outer probability. [split_rate](../lean/RegularSecond/Aggregate/PhaseSplit.lean) uses the same center for all eight phases of each pilot. The derivative estimate has failure $O(n^{-1/200})$ and the stochastic residual estimate has failure $O(n^{-7/100})$ before combining events. The uniform Fourier bound costs $O(s)$, absorbed by $\gamma/100$ eventually. Away from exceptional counts the sharper Fourier bound leaves the diagonal spread term in $t_n$. Combining these comparisons with [localization](../lean/RegularSecond/Aggregate/PhaseLocalizationRate.lean) and [attainment](../lean/RegularSecond/Aggregate/PhaseAttainment.lean) gives the stated bound on $p_n(t_n)$.

**Integrating the excess.** The Lean proof avoids the $2n^2 p_n(As)$ term of the earlier [worst-case bound](../lean/RegularSecond/Aggregate/PhasePaper.lean). Write $u=n^{-5/6}$, $d=n^{-1/1000}$, and $g(m)=F(m)-F(m_0)$. The following estimates hold for the frozen rule.

1. [PhaseCompetitor](../lean/RegularSecond/Aggregate/PhaseCompetitor.lean) gives a nonnegative integrable $Z$ with $\mathbb E Z=O(1/n)$ such that a menu grid $J$ has $L_J-L_*\le Z$. Distant grids stay above $T=(3/2+\rho)m_0/n$ except on an event of probability $O(1/n)$. On its complement, if $L_*<T$ the menu attains $L_*$. Otherwise use the rounded phase-zero reference, whose mean loss is below $T$ by at least $c m_0/n$. Its excess over $T$ is bounded by its squared deviation from its mean divided by $c m_0/n$. The variance is $O(m_0/n^2)$. On the exceptional event add $T$ to this bound and use the reference again.
2. [PhaseCost](../lean/RegularSecond/Aggregate/PhaseCost.lean) bounds every pilot's centered score error on the whole menu by $A u+d(2g(m)+Y)$, simultaneously, with $Y\ge0$ and $\mathbb E Y=O(u)$. Keeping the spare powers in the drift and diagonal estimates allows the factor $d$ on curvature. The off-diagonal fourth-moment tail gives an integrable envelope at the smaller scale.
3. [Curvature](../lean/RegularSecond/Aggregate/PhaseCurvature.lean) gives $g(m)\le 2(L_G-L_*)+B$ on the menu with $\mathbb E B=O(\gamma)$ as an upper bound. Comparing the selected grid to $J$ and using $d\le1$ gives
$$
(D_n-2A u)_+\le 5Z+d(4D_n+4B+2Y).
$$
The earlier [expected gain theorem](../lean/RegularSecond/Aggregate/PhaseNoMoment.lean) gives $\mathbb E D_n=o(\gamma)$. Since $u$ is a fixed multiple of $s$, [excess_rate](../lean/RegularSecond/Aggregate/PhaseExcess.lean) yields $\mathbb E(D_n-A' s)_+\le K s n^{-1/2000}$ for a fixed $A'\ge0$.

Finally $D_n\le t_n$ on the fine comparison event. On its complement charge $A's$ plus the excess. Thus $\mathbb E D_n\le t_n+A's p_n(t_n)+K s n^{-1/2000}$. This proves the separate mean bound. The exponent $1/2000$ applies to the excess, while the final exponent also depends on the fine comparison.
