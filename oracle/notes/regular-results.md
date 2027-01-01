# Regular histograms: which selector recovers which oracle?

For the **anchored integer search**, all three domains have an empirical rule with full leading expected gain under the same intrinsic smoothness condition (S). The full-line eight-phase rule also achieves this gain against all positive integer counts and eight phases. No tail moment is required. **Exact recovery** asks a finer question. On the unbounded domains the Lean proof for the plain empirical rule also assumes an integrable derivative or a half-log moment. The separate off-diagonal spline rule drops this extra assumption.

**Lean** links to a formal theorem in real arithmetic. **Paper** identifies an argument outside that formal guarantee. **Conditional** means a selector still has to satisfy the stated input bound. These are pointwise limits for fixed densities. They do not certify floating-point evaluation, kernel truncation, learned rescaling or a finite-sample advantage.

For the separate forward KL problem on $[0,1]$, see the [classical AIC share and empty-cell convention](regular-ranking.md#13-classical-aic-and-forward-kl) and the [smoothness boundary and counting formula](regular-ranking.md#14-how-much-smoothness-does-aic-need). The [joint proposition](regular-ranking.md#15-the-second-order-cost-of-correcting-expected-optimism) compares AIC and LSCV to perfect correction for both losses, with [the expected likelihood cost](regular-ranking.md#1515-the-expected-likelihood-cost-over-all-counts-in-lean) and [the squared-error cost](regular-ranking.md#154-unconditional-squared-error-comparison-in-lean) in **Lean**. The benchmarks below use squared error.

## The benchmarks

Take iid data, a known domain and fixed units. A grid has width $h$ and edges $(j+b)h$. The usual search has $b=0$ and
$$
m=1/h\in\mathbb N,\qquad n^{1/3}/\log n\le m\le n^{1/3}\log n .
$$
On $[0,1]$, $m$ counts bins. On $[0,\infty)$ and $\mathbb R$ it counts bins per unit length. The integer oracle ranges over **all** positive integers. Continuous widths are allowed on the unbounded domains, with an edge at zero on the half-line. On the full line the origin can be fixed at zero or optimized. The eight-phase search uses $b=p/8$ for $p=0,\ldots,7$ at each menu count.

For a benchmark family $\mathcal G$, empirical histogram $H_G$ and density $f$, put
$$
L_G=\|H_G-f\|_2^2,\quad R^*=\inf_{G\in\mathcal G}\mathbb E L_G,\quad
L_*=\inf_{G\in\mathcal G} L_G,\quad \Gamma_n=R^*-\mathbb E L_*.
$$
With $A=\|f'\|_2^2>0$, set $m_0=(nA/6)^{1/3}$, $s_n=\sqrt{m_0}/n$ and $\gamma_n=\|f\|_2s_n\sqrt{\log m_0}\asymp n^{-5/6}\sqrt{\log n}$.

* **Hindsight value** concerns $\Gamma_n$, even if no selector is given.
* **Full leading expected gain** means $(R^*-\mathbb E L_{\hat G})/\gamma_n\to1$. Expected regret equals $\Gamma_n-(R^*-\mathbb E L_{\hat G})$. Thus full gain implies $o(\gamma_n)$ expected regret when $\Gamma_n/\gamma_n\to1$ for that benchmark.
* **Share** is the probability limit of $(R^*-L_{\hat G})/\gamma_n$. Passing to expectations requires a separate argument.
* **Exact recovery** means agreement with the hindsight grid with probability tending to one. The anchored Lean results give unique winners with high probability. The eight-phase theorem identifies the selected pair with the unique loss minimizer. It allows ties in the empirical score. The relevant gap scale is $s_n/\sqrt{\log n}$. Regret of $o_p(\gamma_n)$ alone cannot resolve a gap this small. Conversely rare large losses can spoil an expectation despite exact recovery.

## Reading the assumptions

All selector rows assume a density in $H^1(\Omega)$, nonuniform on the unit interval. Use the locally absolutely continuous representative with $f,f'\in L^2(\Omega)$. On the unit interval the uniform density has $A=0$ and a perfect single bin. The search eventually excludes that bin. On the half-line $f(0)>0$ is allowed. Smoothness is measured **inside** the domain, even where Lean stores functions with zero values outside it.

Write $\omega(h)=\sup_{0<t\le h}\|f'(\cdot+t)-f'\|_{L^2(\Omega\cap(\Omega-t))}$.

* **(S)** means $\omega(h)=O(\sqrt h)$. This is intrinsic $B^{3/2}_{2,\infty}$ smoothness, encoded by [UnitDensity](../lean/RegularSecond/GoalsUnit.lean) or [LineH1 and HalfSmooth](../lean/RegularSecond/GoalsLine.lean).
* **$H^{3/2}$** requires the integral of $|f'(x)-f'(y)|^2/|x-y|^2$ over $\Omega^2$ to be finite as well. [The intrinsic translation bound](../lean/RegularSecond/Modulus/Basic.lean) gives (S). A piecewise linear tent density has slope jumps, so its squared translation error is $O(t)$ but the integral diverges logarithmically across a jump. Thus (S) is strictly weaker. It implies $H^\sigma$ for $1\le\sigma<3/2$ by integrating the squared translation bound with weight $t^{-1-2(\sigma-1)}$ for $\sigma>1$.
* **$T_q$** means $\mathbb E[(\log^+|X|)^q]<\infty$. Any positive absolute moment suffices. **D** below means $f'\in L^1$ **or** $T_{1/2}$. Integrable derivative by itself places no such moment requirement on $X$.

## Selector map

Assume (S). Unless indicated otherwise, compare with the anchored integer oracle. A plain spline is the least-squares fit from the same sample, with knot spacing $c n^{-1/4}$ on the line or half-line, or $\lceil c n^{1/4}\rceil$ cells on the unit interval, with fixed $c>0$. Its score is squared distance from the histogram. For an ensemble the weights are common to all competing grids. Weighted squared distances and squared distance to the weighted pilot give the same ordering after normalization.

| Domain and rule | Exact recovery | Expected gain and regret |
|---|---|---|
| $[0,1]$, one spline | Lean [exact_choice_unit_rate](../lean/RegularSecond/Other/Recovery.lean), failure probability at most $n^{-c}$ for some $c>0$ | Paper [stability](../sim/regular/aggregate/stability.md), full gain and $O(n^{-5/6-a})$ regret for some $a>0$ |
| $[0,1]$, frozen [single-feature selector](../sim/regular/aggregate/regular.py) | Lean [exact_empirical_unit](../lean/RegularSecond/Aggregate/Empirical.lean) | Lean [gain_empirical_unit and second_order_regret](../lean/RegularSecond/Aggregate/Gain.lean), full gain and $o(\gamma_n)$ regret. Paper gives the stronger polynomial bound above |
| $[0,1]$, [paired features](../sim/regular/aggregate/selector.py) | Paper [fixed projection models](../sim/regular/aggregate/stability.md) | Same polynomial paper bound and full gain |
| Half-line or line, one spline | Lean [exact_choice_line](../lean/RegularSecond/LineSpline/Main.lean), plain with D, off-diagonal with no extra assumption | Plain singleton follows from [LineGain](../lean/RegularSecond/Aggregate/LineGain.lean), full gain and $o(\gamma_n)$ regret |
| Half-line or line, [ten empirical splines](../sim/regular/aggregate/unbounded/line.py), anchored | Lean [exact_empirical_line and exact_cross_line](../lean/RegularSecond/Aggregate/Main.lean) with D | Lean [frozen_line_gain and frozen_line_regret](../lean/RegularSecond/Aggregate/FrozenLine.lean), full gain and $o(\gamma_n)$ regret without D |
| Same anchored selector against continuous widths and, on the line, also free origin | No equality claim with a continuous optimum | Lean [FreeGain](../lean/RegularSecond/Aggregate/FreeGain.lean), full gain without extra assumptions, $o(\gamma_n)$ regret under $T_{1/4}$ |
| Full line, ten empirical splines, joint count and phase | Lean [Phases.exact_eight_phase](../lean/RegularSecond/Aggregate/PhaseExact.lean) under D, or [exact_eight_of_spread](../lean/RegularSecond/Aggregate/PhaseSpread.lean) under $r_n\sqrt{\log n}\to0$, for all positive integer counts and eight phases. Lean [recovery_rate](../lean/RegularSecond/Aggregate/PhasePaper.lean) bounds failure by $K(n^{-\alpha}+r_n\sqrt{\log n})$ | Lean [Phases.eight_phase_discrete](../lean/RegularSecond/Aggregate/PhaseNoMoment.lean) gives full gain and $o(\gamma_n)$ regret against every positive integer count and eight phases without a tail assumption. Lean [mean_regret_rate and mean_regret_small](../lean/RegularSecond/Aggregate/PhaseExcess.lean) give $O(s_n(n^{-\alpha}+r_n))=o(s_n)$ expected regret without a tail assumption. Lean [Phases.eight_phase](../lean/RegularSecond/Aggregate/PhaseGain.lean) under $T_{1/4}$ gives full gain and $o(\gamma_n)$ regret against all widths and origins |

The eight-phase gain holds for any fixed finite number of origins per count, zero among them, Lean [finite_origins](../lean/RegularSecond/Origins/Main.lean). See the [finite-phase argument](regular-finite-phase.md), [paired simulations and reproducibility checks](../sim/regular/aggregate/validation/README.md) and [floating-point verification issue](https://github.com/JonasMoss/phorogram/issues/17).

**Which implementation?** The [bounded specification](../lean/RegularSecond/Aggregate/Unit.lean) includes 18 multipliers, deduplicated resolutions, an always-present uniform component and screened centered triangles. The frozen rule has no preliminary agreement check. The pair extension screens a fixed collection of joint spaces. The [unbounded specification](../lean/RegularSecond/Aggregate/FrozenLine.lean) uses ten multipliers, projection CV and a capped empirical kernel-trace penalty. The full-line implementation defaults to eight phases. See the [bounded](../sim/regular/aggregate/README.md) and [unbounded](../sim/regular/aggregate/unbounded/README.md) experiment guides for numerical differences.

**Which diagonal?** Using leave-one-out CV to weight a pilot still uses all observations in its final distance score. The [off-diagonal score](../lean/RegularSecond/GoalsLineExact.lean) removes $i=j$ from the final kernel sum with denominator $n^2$. The theorem named **exact_cross_line** merely drops the pilot-squared constant. It retains the diagonal. The [paper estimate](regular-exact-line.md) for the plain score only needs $\sup_{|m-m_0|\le m_0/2}\|f-f_G\|_1=o(1/\sqrt{\log n})$ over the relevant grids. D implies this.

### Other selectors and conditional results

* A finite collection of exact splines recovers the same unique integer winner simultaneously by a union bound. Any common nonnegative weighting with positive total preserves this on that event. See [Core](../lean/RegularSecond/Aggregate/Core.lean). The [bounded stability argument](../sim/regular/aggregate/stability.md) allows other pilots if their weighted residual has sufficiently small inner products against histogram differences. Arbitrary data-dependent weights on arbitrary pilots are not covered.
* **Conditional, in Lean.** Minimize squared distance to any same-sample $H^1$ pilot with $\|g'-f'\|_2=o_p(n^{-1/6}\sqrt{\log n})$ over the usual menu. For $f\in H^1$ alone, every minimizer has $o_p(\gamma_n)$ regret against all anchored integers. Under (S), its share is one against the best deterministic risk, including continuous widths and free origin on the line, with no tail condition. Under (S) and $T_{1/4}$ it also has $o_p(\gamma_n)$ regret against continuous hindsight. See [unit](../lean/RegularSecond/Pilot/Unit.lean), [line and half-line](../lean/RegularSecond/Pilot/Line.lean) and [continuous_regret](../lean/RegularSecond/Pilot/Main.lean). These probability bounds give neither exact recovery nor expected regret for an arbitrary pilot.
* In [regular-ranking](regular-ranking.md), biased CV has share $3/\sqrt{10}$ and least-squares CV has share $-(1+3r)^{-1/2}$ with $r=\int f(f')^2/(A\|f\|_2^2)$. The bounded [ranking_unit](../lean/RegularSecond/Noise/Main.lean) theorem concerns the specified fixed-lag scores without an estimated energy term. Its least-squares score is the leading equivalent. [`cv_share`](../lean/RegularSecond/Share/Rows.lean) has the exact leave-one-out criterion, as a case of the general theorem [`share_law`](../lean/RegularSecond/Share/Main.lean). The paper treats the three domains, growing lags and expectations under Theorem 7's hypotheses. On the unit interval [`exact_failure_lag`](../lean/RegularSecond/Noise/Share.lean) proves that the probability that **any** minimizer of such a fixed-lag score attains the hindsight loss tends to zero. This includes biased CV despite its share of $3/\sqrt{10}$.
* Fitting a spline **to each histogram** is a separate criterion. [Ranking Theorem 5](regular-ranking.md) gives share one at spacing $\asymp n^{-1/4}$. [Theorem C in Lean](../lean/RegularSecond/Other/Recovery.lean) gives exact recovery on the unit interval with polynomial failure probability at $\asymp n^{-1/4+\alpha}$ for $0<\alpha\le1/200$. Its endpoint $\alpha=0$ remains outside that proof.

### Choosing a grid against continuous hindsight

On the line and half-line, minimize either [spline score](../lean/RegularSecond/Continuous/Score.lean) over the [finite mesh](../lean/RegularSecond/Continuous/Menu.lean) with spacing $n^{-2}$ in inverse width and, when free, phase. The benchmark is the infimum of realized loss over **all** continuous grids of that family. Assume (S) and spline knot spacing $c n^{-1/4}$ with fixed $c>0$. The [Lean proof](../lean/RegularSecond/Continuous/Main.lean) covers every minimizer, including data-dependent choices between the two scores.

| Log moment | Regret in probability | Agreement with hindsight |
|---|---|---|
| $T_{3/4}$ | $o_p(s_n)$ | Loss guarantee only |
| $T_2$ | $o_p(s_n/\sqrt{\log n})$ | Differences in inverse width and circular phase tend to zero in probability. After aligning bin labels, the fraction of observations in different bins also tends to zero in probability |

Here $s_n=\sqrt{m_0}/n$. The comparison allows any random grid within $o_p(s_n/\sqrt{\log n})$ of the infimum, so it also applies when an exact minimizer does not exist. The [paper proof](regular-exact-line.md) gives further rates for other log moments and for positive absolute moments.

## Hindsight value and sharpness

**What holds in $H^1$ alone?** The [unit formula](../lean/RegularSecond/Formula/Main.lean) and [line formula](../lean/RegularSecond/LineFormula/Main.lean) describe the normalized gain by a deterministic quantity $\Phi_n$. Count the unit intervals $[j,j+1)$ of inverse widths containing a grid with risk at most $R^*+t\gamma_n$, giving $N_n(t)$. Then
$$
\Phi_n=\sup_{t\ge0}\left[\sqrt{\frac43\frac{\log^+N_n(t)}{\log m_0}}-t\right]
$$
with zero contribution from an empty level to the logarithm. For the anchored integer families $(R^*-L_*)/\gamma_n-\Phi_n\to0$ in $L^1$ without tail assumptions. For continuous families Lean uses $T_{1/4}$ for this two-sided result. The lower comparison uses no tail assumption. Under (S) the corresponding expected gain ratio tends to one by [hindsight_unit](../lean/RegularSecond/Noise/Main.lean) and [hindsight_line](../lean/RegularSecond/LineFormula/Hindsight.lean). The [paper formula](regular-formula-line.md) also handles more general families with its coverage and measurability conditions.

**Does the realized gain concentrate without tails?** Yes. On [the unit interval](../lean/RegularSecond/Variance/Unit.lean) and [both unbounded domains](../lean/RegularSecond/Variance/Line.lean), $\mathrm{Var}(L_*)=O(s_n^2)$. Hence $(R^*-L_*-\Gamma_n)/\gamma_n\to0$ in $L^2$ even when $\Gamma_n/\gamma_n$ diverges. [The general bound](../lean/RegularSecond/Variance/Family.lean) allows nonempty deterministic families varying with $n$, provided $L_*$ is measurable up to null sets and $R^*=O(m_0/n)$.

**How does fractional smoothness change the bound?** For $\omega(h)=O(h^\alpha)$, $0<\alpha\le1/2$, [Lean](../lean/RegularSecond/Modulus/Main.lean) gives
$$
\limsup_n \Gamma_n/\gamma_n\le\sqrt{\tfrac43(1-\alpha/2)}.
$$
In $H^s$, $1<s\le3/2$, this gives $\sqrt{\frac23(3-s)}$. The gain bound uses $T_{1/4}$ for continuous widths and no tail condition for integer counts. The same [bound for $\Phi_n$](../lean/RegularSecond/Modulus/Menus.lean) needs no tail condition even for varying allowed families with first-order optimal risk. Attainment of the intermediate constants remains open.

**What does restricting the search cost?** On the line and half-line under (S), [`integer_menu_cost`](../lean/RegularSecond/LineFormula/Menus.lean) gives an $o(\gamma_n)$ difference in best deterministic risk between the anchored menu $h=1/m$ for positive integers $m$ and all allowed continuous grids. With $T_{1/4}$, `integer_menu_hindsight` gives the same comparison for the expected least losses. The winning grids need not coincide.

[Split.separation](../lean/RegularSecond/Split/Main.lean) gives a single compactly supported $H^1$ density on both unbounded domains for which these comparisons fail. Entries are limits of the normalized value of hindsight within each family.

| Sample sizes | Anchored integers | All widths, fixed origin | All widths and origins on $\mathbb R$ |
|---|---:|---:|---:|
| First subsequence | 1 | 0 | 0 |
| Second subsequence | 0 | 1 | No claim |

Each family measures its gain from its own best deterministic risk. In every comparison shown, restricting to integers increases **both** the best deterministic risk and the expected least loss by amounts whose ratios to $\gamma_n$ tend to infinity. The integer family can have a larger gain because it starts from a worse risk.

For compactly supported $H^1$ densities on either unbounded domain, [Mesh.hindsight](../lean/RegularSecond/Mesh/Main.lean) compares continuous hindsight with an $n^{-1/6}$ mesh in inverse width and, when free, phase $b$. The expected least losses differ by $o(\gamma_n)$ without (S). This is a countably infinite grid family and the comparison concerns the oracle on that family.

For each $0<\theta<1/6$ there is a single $H^{3/2}$ density satisfying $T_\theta$ and a $c>0$ such that even the best choice from any deterministic list of at most $n^d$ grids suffers expected regret at least $n^{-5/6+c}$ against continuous hindsight, eventually for each fixed $d$. [`polynomial_lists_half` and `polynomial_lists`](../lean/RegularSecond/Sharp/Lists.lean) cover fixed and free origins and give the analogous $H^1$ example for $0<\theta<1/4$. The densities vanish on the negative half-line. The selector may use the sample to choose within the list. The theorem leaves open what a sample-dependent list can do.

**Why smoothness matters.** On each domain, one density belongs to every $H^s$ with $1\le s<3/2$ and fails (S). For this density $\Gamma_n/\gamma_n$ tends to **zero** along a subsequence. Lean proves this on [the unit interval](../lean/RegularSecond/Counter/Unit.lean) and with a [single compactly supported example for both unbounded domains](../lean/RegularSecond/Counter/Line.lean). The latter works for anchored integers, continuous widths with fixed origin, and free origin on the line. Each family has a subsequence. This rules out a guarantee of the constant one throughout any of these Sobolev classes. Individual densities outside (S) may still have that limit.

Separate $H^1$ examples have the full interval $[0,2/\sqrt3]$ of subsequential limits on [the unit interval](../lean/RegularSecond/Values/Main.lean) and for [continuous widths on the line and half-line](../lean/RegularSecond/LineValues/Main.lean).

**What happens to the plain spline?** For each fixed multiplier $c>0$, [Theorem E in Lean](../lean/RegularSecond/Counter/Failure.lean) gives one unit-interval density with $f\ge 1/2$ and $\omega(h)=O(\sqrt h\log(1/h))$. Along the **same subsequence**, the normalized expected gain tends to zero, the unique deterministic best count is also the unique hindsight winner with probability tending to one, and the plain spline's regret divided by $\gamma_n$ diverges in probability. Even the most favorable tie-breaking fails. The example leaves open what other selectors, including the empirical ensemble, can achieve below (S).

**Which tail exponents are sharp?** These thresholds concern the size of continuous hindsight. Faraway mass can change phase under a tiny width adjustment. A finite integer menu cannot realize all these choices.

| Class | Sharp moment for a class-wide $O(\gamma_n)$ upper bound | Scope |
|---|---|---|
| $H^1$ | $T_{1/4}$ | Lean [upper](../lean/RegularSecond/Upper/Threshold.lean) and [sharpness](../lean/RegularSecond/Sharp/Moment.lean) on $\mathbb R$ |
| $H^{3/2}$ | $T_{1/6}$ | Lean [upper](../lean/RegularSecond/Half/Main.lean) and [sharpness](../lean/RegularSecond/Sharp/Half.lean) on $\mathbb R$ |
| $H^\sigma$, $\sigma\ge1$ | $T_{1/(4\sigma)}$ | Paper [tail theorems A and B](regular-second-order-tails.md) on the line and half-line |

For each smaller positive exponent there exists a density in the specified class satisfying that weaker moment with $\Gamma_n\ge n^{-5/6+c}$ eventually for some $c>0$. This is class-wide sharpness. The full-line Lean examples vanish on the negative half-line, so the anchored comparisons also transfer to the half-line. The full-line upper theorems alone do not justify zero-extending an arbitrary half-line density with $f(0)>0$ into $H^1(\mathbb R)$.

[Sharpness also holds in probability](../lean/RegularSecond/Variance/Sharp.lean). For each $0<\theta<1/4$ in $H^1$, or $0<\theta<1/6$ in $H^{3/2}$, one density satisfying $T_\theta$ has $(R^*-L_*)/\gamma_n\to\infty$ in probability while $\limsup\Phi_n\le2/\sqrt3$. It works for continuous widths at fixed and free origin on the line and fixed origin on the half-line.

The paper tail theorem gives the **constant one** at its endpoint under the additional (S), automatic for $\sigma\ge3/2$. With only (S) it yields sufficiency of $T_q$ for every $q>1/6$ by taking $\sigma<3/2$ close enough. This deduction does not settle $q=1/6$ for the entire Besov class. [Proposition 5](regular-exact-line.md) gives another lower bound for $q<1/6$ against continuous hindsight for rules confined to deterministic polynomial-size lists.

**Is D necessary for exact selection?** The cited results do not establish necessity. [Proposition 3 in Lean](../lean/RegularSecond/Parity/RestSample.lean) exhibits a density satisfying (S) and every $T_q$ for $0<q<1/2$ where the diagonal discrepancy of a plain pilot can exceed the gap scale. Along one subsequence the observed plain score minus loss separates even from odd counts by at least $c\log\log n$ gap units outside a small exceptional set, with probability tending to one. That obstructs the uniform approximation argument. The proposition does not prove failure of the actual winner. Neither continuous-hindsight tail sharpness nor the off-diagonal theorem settles this question for the plain score.

## Reading the earlier Lean overview

The [earlier guide](regular-second-order-lean.md) groups results by proof project. Read its abbreviated rows with the [line goals](../lean/RegularSecond/GoalsLine.lean) and [exact-choice goals](../lean/RegularSecond/GoalsLineExact.lean).

* The continuous **HindsightLine** and **LimitPointsLine** upper conclusions use $T_{1/4}$. The anchored integer branch has no such condition. The existence part of **LimitPointsLine** names continuous families.
* **ExactChoiceLine** distinguishes the plain and off-diagonal scores as above. **GapLine** uses fixed tolerances and the listed grid families. [LineGap.uniform_gap](../lean/RegularSecond/LineRate/Main.lean) also allows moving families containing a first-order reference grid, with near-tie probability at most $C(\eta/\epsilon+n^{-1/400})$ for $0<\eta\le1$ and $n^{-1/8}\le\epsilon\le1/2$. The [eight-phase extension](../lean/RegularSecond/Aggregate/PhaseTie.lean) uses a countable family containing every anchored integer grid.
* The $H^{3/2}$ threshold theorem at $T_{1/6}$ gives an order bound in Lean. The endpoint constant there is a paper result. The omissions listed under the ranking theorem apply to that theorem's scope. Later [aggregation results](../lean/RegularSecond/Aggregate/README.md) separately prove spline recovery and expected gains.

## Where the proofs are

| Step | Lean | Text |
|:--|:--|:--|
| The formula | [Formula](../lean/RegularSecond/Formula/Main.lean) | [unit interval](../notes/regular-formula.md), [line](../notes/regular-formula-line.md) |
| The value under (S), shares | [Noise](../lean/RegularSecond/Noise/Main.lean), [Share](../lean/RegularSecond/Share/Main.lean) | [second order](../notes/regular-second-order.md), [ranking](../notes/regular-ranking.md) |
| AIC and cross-validation in mean | [LogCosts](../lean/RegularSecond/AIC/LogCosts.lean), [Squared](../lean/RegularSecond/AIC/Squared.lean) | [the four steps](../notes/regular-ranking.md#1515-the-expected-likelihood-cost-over-all-counts-in-lean) |
| Exact recovery | [Recovery](../lean/RegularSecond/Other/Recovery.lean) | [unit interval](../notes/regular-exact.md), [line](../notes/regular-exact-line.md), [eight origins](../notes/regular-eight-exact.md) |
| Tails | [Threshold](../lean/RegularSecond/Upper/Threshold.lean) | [tails](../notes/regular-second-order-tails.md) |

The [paper](../note/regular-grid.pdf) has the first results on width and origin.
