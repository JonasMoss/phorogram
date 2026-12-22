# Oracle histogram research handoff

## Start here

The pilot tail proof has been [reviewed](../reviews/pilot-tail-referee.md) and is correct. Its statements are now corollaries of [one rule for every $H^1$ density](one-rule.md), refereed in reports [A](../reviews/one-rule-referee-a.md) and [B](../reviews/one-rule-referee-b.md).

* **One rule without tuning.** Fit the histogram to a Gaussian kernel estimate with cross-validated bandwidth. For every nonuniform $f\in H^1[0,1]$ it has the oracle's risk, count and contents. For every $f\in H^1(\mathbb R)$ it has the oracle's risk. The conditions $s>1$ and $b=n^{-1/3}\log(en)$ are gone.
* **The exact tail condition is $\int\sqrt f<\infty$.** With eventually monotone tails it decides whether every bandwidth with $b\to0$, $nb^3\to\infty$ gives the oracle's count.
* **One formula for every bandwidth, on all three kinds of interval.** The main theorem of [limit-law.md](limit-law.md) gives the count and contents on $[0,1]$, $[0,\infty)$ and $\mathbb R$ for all $b\to0$ with $b\ge n^{-1+\delta}$ (monotone tails, $\int\sqrt f<\infty$). **Lead with this. Applications and illustrations on $\mathbb R$ only.**
* **Heavier tails.** A data-driven cap restores all three under $\mathbb E\log(1+|X|)<\infty$ and monotone tails.

## Results worth leading with

Every bin has its empirical probability mass. Minimize realized integrated squared error against the true density, or against a pilot computed from the same sample. Count occupied bins. For arbitrary real knots the infimum can fail to be attained. At fixed sample size take the smallest and largest counts among fits within tolerance of the infimum, then let the tolerance decrease to zero to define $m_n^\pm$.

The [count and contents proof](limit-theorem.md) gives, for nonuniform $H^1[0,1]$ densities and for $H^1(\mathbb R)$ densities with eventually monotone tails and $\mathbb E\log(1+|X|)<\infty$,

$$
n^{-2/3}m_n^\pm\longrightarrow\kappa\int(f|f'|)^{1/3}
$$

almost surely and in every finite $L^p$. The empirical distribution of occupied bin sizes tends in total variation almost surely to Borel(1), with probabilities $e^{-k}k^{k-1}/k!$. Fixed consecutive patterns have the corresponding product limits. The general hypothesis is (T). For arbitrary whole-line $H^1$ densities the lower bound persists, but expected counts can approach linear growth arbitrarily closely. Finiteness of the integral alone is insufficient in general.

The [risk paper](../note/histograms.tex) gives sharp oracle MISE and pilot transfer. Sharp risk alone does not imply the count or contents laws. See [optimization tolerance](tolerance.md) and [the extension](tolerance-extension.md). The [formal proof guide](../COUNT-LEAN.md) describes the Lean results. These include the compact $H^1$ count order and linear-density grid results. The general sharp count limit is a written proof. The reviews in this repository are internal agent reviews.

## Priorities

0. **The paper.** Theorem `feasible` in [histograms.tex](../note/histograms.tex) can now cover every $f\in H^1(\mathbb R)$ with a cross-validated bandwidth. Its proof is half a page. The study uses Sheather–Jones, which no theorem here covers.
1. **The implemented grid.** Prove or refute order $n^{7/20}$ for the same-sample KDE fit on the normal example in the paper. A heuristic in one-rule.md, section 7, says it holds. [Grid law, Proposition 4](grid-law.md) establishes this for the true-density oracle. Start with deterministic bandwidth and check the actual simulation bandwidth separately. The paper uses $G=\lceil4n^{5/12}\rceil$ cells per unit on a core of radius $\lceil2n^{1/12}\rceil$ and fixed exterior widths $n^{-1/3}$. Its Cauchy example has a leading exterior count of $2n^{2/3}$, a different mechanism from the unrestricted pilot above.
2. **Consolidate the count manuscript.** Present the count and Borel laws together. Audit the proof chain from [the local constant](mean-constant.md) through [the limit theorem](limit-theorem.md), including uniformity over optimizing fits. The proposed division of papers is risk and implementation, then counts and contents, then fluctuations and discretization.
3. **The limit law at $nb^3\to K$ is written and refereed** ([limit-law.md](limit-law.md)): $m\sim\sqrt{n/b}\int\sqrt f\,\Phi(nb^3f'^2/f)$ for every bandwidth, with the $\int\sqrt f$ criterion as a corollary. Left: a second reading of the repairs in [asymmetric-kernels.md](asymmetric-kernels.md) (beta kernel on $[0,1]$, gamma kernel on $[0,\infty)$: same $\Phi$, new weights), whether $\Phi(s)>\kappa s^{1/6}$ for all $s$ (then $nb^3\to\infty$ is necessary for the oracle's count; **open**, true in simulations, partial results in [strict-excess.md](strict-excess.md)), and a certified table of $\Phi$. Simulated values are in [phi-values.md](phi-values.md): $\Phi(0)\approx0.8$, the formula fits for $b\le0.1$, and **$\Phi$ is not monotone** (a dip of about 6% near $s=0.1$). For figures at realistic $n$ use the finite $N$ values there.
4. **Further questions.** The linear-grid lower bound is open for $n^{3/4}\ll G\ll n^2$. A crossover law near $G\asymp n^2$ would be valuable. [Local simulations](local-model.md) give $\kappa\approx0.52$ with statistical error about $0.01$ and extrapolation uncertainty about $0.04$. Understanding the second-order mean would help assess both extrapolation and CLT centering. The [fluctuation proofs](variance-h1.md) center at $\mathbb E m_n$. The full generality of Theorem C in the inventory remains a target.

Run Lake at the repository root, simulations from `oracle/` and TeX from `oracle/note/`. The [project README](../README.md) has the manuscript and replication links.
