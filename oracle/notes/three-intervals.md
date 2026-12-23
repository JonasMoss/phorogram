# The core theorems on $[0,1]$, $[0,\infty)$ and $\mathbb R$

*Plan by an AI agent. Target statements, not the greatest generality.*

$I$ is one of $[0,1]$, $[0,\infty)$, $\mathbb R$, and $f\in H^1(I)$ is a density: absolutely continuous on bounded parts of $I$, with $f,f'\in L^2(I)$. $f(0)>0$ is allowed on $[0,\infty)$. A histogram has finitely many bounded bins inside $I$ that contain all observations, and is zero elsewhere. $L_*$ is the least loss $\int_I(H-f)^2$ at the sample.

**Tame tails.** On $[0,1]$ no condition. On $[0,\infty)$ and $\mathbb R$: $f$ is monotone for large $|x|$ and $\mathbb E|X|^\delta<\infty$ for some $\delta>0$. This covers the normal, the Cauchy, Student's $t$, Pareto and gamma tails.

| | Statement | $[0,1]$ | $\mathbb R$ | $[0,\infty)$ |
|---|---|---|---|---|
| 1a | Loss: $n^{2/3}\,\mathbb EL_*\to C\int_I(f\lvert f'\rvert)^{2/3}$ for every $f\in H^1(I)$ | Lean | Lean (`line_sharp_risk`) | Lean (`half_sharp_risk`) |
| 1b | Count: $m/n^{2/3}\to\kappa\int_I(f\lvert f'\rvert)^{1/3}$ in probability, tame tails | Lean | paper, **track 3** | paper, not refereed, **track 3** |
| 1c | Contents: the Borel law in probability, tame tails | Lean | paper, **track 3** | paper, not refereed, **track 3** |
| 2a | Any pilot with risk $o(n^{-2/3})$ gives 1a | Lean | Lean (`line_any_knots`) | Lean (`half_pilot_risk`, `half_any_knots`) |
| 2b | One rule computed from the sample gives 1a for every $f\in H^1(I)$ | Lean | Lean (`line_cv_rule`) | Lean (`half_cv_rule`) |
| 3 | $n^{1/3}$ is the threshold for the number of bins, tame tails | Lean | **track 4** | **track 4** |

**Row 3, sketch.** *$\lambda n^{1/3}$ bins are not enough*, for every $f\in H^1(I)$: this is local, as on $[0,1]$. *$\omega_nn^{1/3}$ bins are enough*, $\omega_n\to\infty$, for tame tails: use the result on a window $[-R,R]$ and dyadic shells $S_j$ outside, with $f_j=\sup_{S_j}f$, $w_j=|S_j|f_j$ and $\sum_jw_j^{2/3}<\infty$. By Hölder $\int_{S_j}|f'|^{2/3}\le|S_j|^{1/3}(\operatorname{Var}_{S_j}f)^{2/3}$, so $m_j$ well placed bins have squared bias of order at most $|S_j|f_j^2/m_j^2$ and noise of order at most $f_jm_j/n$. With $m_j\approx w_j^{2/3}n^{1/3}$ the bias is $n^{-2/3}w_j^{2/3}/|S_j|$, the noise $n^{-2/3}f_jw_j^{2/3}$, and the number of bins $n^{1/3}w_j^{2/3}$. All three sums over the shells far out are small. Beyond the shell with $m_j<1$ a few long bins do. Not refereed.

On $[0,1]$ 1b and 1c hold almost surely as well. For the other two intervals convergence in probability is enough here.

A rule with the oracle's count on $\mathbb R$ needs more than 2b, since the pilot is noisy far out ([theorems.md](theorems.md), Theorem D). It is not a target now. Neither are poles, jumps inside $I$, tails without a moment, the normal limit of the count, or uniformity in $f$.
