# The core theorems on $[0,1]$, $[0,\infty)$ and $\mathbb R$

*Plan by an AI agent. Target statements, not the greatest generality.*

$I$ is one of $[0,1]$, $[0,\infty)$, $\mathbb R$, and $f\in H^1(I)$ is a density: absolutely continuous on bounded parts of $I$, with $f,f'\in L^2(I)$. $f(0)>0$ is allowed on $[0,\infty)$. A histogram has finitely many bounded bins inside $I$ that contain all observations, and is zero elsewhere. $L_*$ is the least loss $\int_I(H-f)^2$ at the sample.

**Tame tails.** On $[0,1]$ no condition. On $[0,\infty)$ and $\mathbb R$: $f$ is monotone for large $|x|$ and $\mathbb E|X|^\delta<\infty$ for some $\delta>0$. This covers the normal, the Cauchy, Student's $t$, Pareto and gamma tails.

| | Statement | $[0,1]$ | $\mathbb R$ | $[0,\infty)$ |
|---|---|---|---|---|
| 1a | Loss: $n^{2/3}\,\mathbb EL_*\to C\int_I(f\lvert f'\rvert)^{2/3}$ for every $f\in H^1(I)$ | Lean | Lean (`line_sharp_risk`) | **Track 1** |
| 1b | Count: $m/n^{2/3}\to\kappa\int_I(f\lvert f'\rvert)^{1/3}$ in probability, tame tails | Lean | paper, **track 3** | paper, not refereed, **track 3** |
| 1c | Contents: the Borel law in probability, tame tails | Lean | paper, **track 3** | paper, not refereed, **track 3** |
| 2a | Any pilot with risk $o(n^{-2/3})$ gives 1a | Lean | Lean (`line_any_knots`) | **Track 1** |
| 2b | One rule computed from the sample gives 1a for every $f\in H^1(I)$ | Lean | Lean (`line_cv_rule`) | Estimate in Lean (`half_cv_pilot`), the histogram follows with 2a |
| 3 | $n^{1/3}$ is the threshold for the number of bins, tame tails | Lean | later | later |

On $[0,1]$ 1b and 1c hold almost surely as well. For the other two intervals convergence in probability is enough here.

A rule with the oracle's count on $\mathbb R$ needs more than 2b, since the pilot is noisy far out ([theorems.md](theorems.md), Theorem D). It is not a target now. Neither are poles, jumps inside $I$, tails without a moment, the normal limit of the count, or uniformity in $f$.
