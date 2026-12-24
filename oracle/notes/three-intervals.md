# The core theorems on $[0,1]$, $[0,\infty)$ and $\mathbb R$

*By an AI agent. Not the greatest generality. All rows are now in Lean.*

$I$ is one of $[0,1]$, $[0,\infty)$, $\mathbb R$, and $f\in H^1(I)$ is a density: absolutely continuous on bounded parts of $I$, with $f,f'\in L^2(I)$. $f(0)>0$ is allowed on $[0,\infty)$. A histogram has finitely many bounded bins inside $I$ that contain all observations, and is zero elsewhere. $L_*$ is the least loss $\int_I(H-f)^2$ at the sample.

**Tame tails.** On $[0,1]$ no condition. On $[0,\infty)$ and $\mathbb R$: $f$ is monotone for large $|x|$ and $\mathbb E|X|^\delta<\infty$ for some $\delta>0$. This covers the normal, the Cauchy, Student's $t$, Pareto and gamma tails.

| | Statement | $[0,1]$ | $\mathbb R$ | $[0,\infty)$ |
|---|---|---|---|---|
| 1a | Loss: $n^{2/3}\,\mathbb EL_*\to C\int_I(f\lvert f'\rvert)^{2/3}$ for every $f\in H^1(I)$ | Lean | Lean (`line_sharp_risk`) | Lean (`half_sharp_risk`) |
| 1b | Count: $m/n^{2/3}\to\kappa\int_I(f\lvert f'\rvert)^{1/3}$ in probability, tame tails | Lean | Lean (`line_count_law`, `line_counts`) | Lean (`half_law`, `half_law_counts`) |
| 1c | Contents: the Borel law in probability, tame tails | Lean | Lean (`line_count_law`) | Lean (`half_law`) |
| 2a | Any pilot with risk $o(n^{-2/3})$ gives 1a | Lean | Lean (`line_any_knots`) | Lean (`half_pilot_risk`, `half_any_knots`) |
| 2b | One rule computed from the sample gives 1a for every $f\in H^1(I)$ | Lean | Lean (`line_cv_rule`) | Lean (`half_cv_rule`) |
| 3 | $n^{1/3}$ is the threshold for the number of bins, monotone tails | Lean | Lean (`line_threshold_iff`) | Lean (`half_threshold_iff`) |

**Examples in Lean**, with all conditions checked: the normal densities, the standard Cauchy density, the exponential densities. $\int(f|f'|)^{1/3}$ does not change with location and scale. It is $\frac32$ for the exponential (Lean), $(9/2\pi)^{1/3}\Gamma(2/3)\approx1.526$ for the normal and $(2/\pi^2)^{1/3}\,2\pi/\sqrt3\approx2.131$ for the Cauchy (by hand).

**Row 3.** *$\lambda n^{1/3}$ bins are not enough* holds for every $f\in H^1(I)$, without a condition on the tails. *$\omega_nn^{1/3}$ bins are enough*, $\omega_n\to\infty$, needs monotone tails only, no moment. Proof in [Plan.md](../lean/LineThreshold/Plan.md): in a tail put the edges where $x^{-1/4}+f(x)^{1/4}$ falls by about $n^{-1/3}$. Some condition is needed. If $\int|f'|^{2/3}=\infty$, for example for bumps of unit width and height of order $k^{-5/4}$, then the squared error of the best $K$ bins times $K^2$ is unbounded, and some $K_n$ with $K_n/n^{1/3}\to\infty$ is not enough (by hand, not refereed). Whether $\int|f'|^{2/3}<\infty$ suffices is open.

On $[0,1]$ 1b and 1c hold almost surely as well. For the other two intervals convergence in probability is enough here. On $[0,1]$ the histograms in 1b and 1c may be within $o(n^{-7/3})$ of $L_*$. On the other two they are those with loss close enough to $L_*$, how close may depend on the sample.

A rule with the oracle's count on $\mathbb R$ needs more than 2b, since the pilot is noisy far out ([theorems.md](theorems.md), Theorem D). It is not a target now. Neither are poles, jumps inside $I$, tails without a moment, the normal limit of the count, or uniformity in $f$.
