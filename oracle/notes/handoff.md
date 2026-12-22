# Oracle histogram research handoff

## Start here

The first task is an independent review of [the new pilot tail proof](pilot-tail-upper.md). Read [attainment.md](attainment.md), especially (5.1), §§6–8 and questions 2–3 in §10, alongside the [earlier kernel review](../reviews/attainment-referee-b.md). That review predates the new argument. The [theorem inventory](theorems.md) still lists these questions as open. Keep them open until the proof has been checked.

The new argument puts the variation of the deterministic KDE bias into the subdivision rule and controls the stochastic error on dyadic shells. Check the simultaneous bound for all limiting fits, conditioning on the sample size, the shell variance in (3), and the passage from local results to the count and contents limits on expanding intervals. Record any gap and the strongest justified statement in a separate review under `oracle/reviews/`.

For the ordinary Gaussian KDE with $b=n^{-1/3}\log^a(en)$, the proposed conclusions include the following.

* For unrestricted knots the normal has the oracle count constant and Borel contents for every fixed $a>0$.
* For the Cauchy the same count limit holds exactly for $a>2$. At $a=1$ the proposed upper bound and the existing lower bound give order $n^{2/3}\sqrt{\log n}$. At $a=2$ the count has order $n^{2/3}$ with a strictly positive excess on that scale.
* At $a=1$, optimizing freely inside $\pm\lceil\log(en)\rceil$ with the finite exterior rule of §8, Remark 1, should attain count and contents for $H^1(\mathbb R)$ densities with eventually monotone tails and some positive moment. For $H^s$, $s>1$, it should also attain the sharp risk. This replaces a density-dependent choice of core.

## Results worth leading with

Every bin has its empirical probability mass. Minimize realized integrated squared error against the true density, or against a pilot computed from the same sample. Count occupied bins. For arbitrary real knots the infimum can fail to be attained. At fixed sample size take the smallest and largest counts among fits within tolerance of the infimum, then let the tolerance decrease to zero to define $m_n^\pm$.

The [count and contents proof](limit-theorem.md) gives, for nonuniform $H^1[0,1]$ densities and for $H^1(\mathbb R)$ densities with eventually monotone tails and some positive moment,

$$
n^{-2/3}m_n^\pm\longrightarrow\kappa\int(f|f'|)^{1/3}
$$

almost surely and in every finite $L^p$. The empirical distribution of occupied bin sizes tends in total variation almost surely to Borel(1), with probabilities $e^{-k}k^{k-1}/k!$. Fixed consecutive patterns have the corresponding product limits. The general hypothesis is (T). For arbitrary whole-line $H^1$ densities the lower bound persists, but expected counts can approach linear growth arbitrarily closely. Finiteness of the integral alone is insufficient in general.

The [risk paper](../note/histograms.tex) gives sharp oracle MISE and pilot transfer. Sharp risk alone does not imply the count or contents laws. See [optimization tolerance](tolerance.md) and [the extension](tolerance-extension.md). The [formal proof guide](../COUNT-LEAN.md) describes the Lean results. These include the compact $H^1$ count order and linear-density grid results. The general sharp count limit is a written proof. The reviews in this repository are internal agent reviews.

## Priorities after the review

1. **The implemented grid.** Prove or refute order $n^{7/20}$ for the same-sample KDE fit on the normal example in the paper. [Grid law, Proposition 4](grid-law.md) establishes this for the true-density oracle. Start with deterministic bandwidth and check the actual simulation bandwidth separately. The paper uses $G=\lceil4n^{5/12}\rceil$ cells per unit on a core of radius $\lceil2n^{1/12}\rceil$ and fixed exterior widths $n^{-1/3}$. Its Cauchy example has a leading exterior count of $2n^{2/3}$, a different mechanism from the unrestricted pilot above.
2. **Consolidate the count manuscript.** Present the count and Borel laws together. Audit the proof chain from [the local constant](mean-constant.md) through [the limit theorem](limit-theorem.md), including uniformity over optimizing fits. The proposed division of papers is risk and implementation, then counts and contents, then fluctuations and discretization.
3. **Further questions.** The linear-grid lower bound is open for $n^{3/4}\ll G\ll n^2$. A crossover law near $G\asymp n^2$ would be valuable. [Local simulations](local-model.md) give $\kappa\approx0.52$ with statistical error about $0.01$ and extrapolation uncertainty about $0.04$. Understanding the second-order mean would help assess both extrapolation and CLT centering. The [fluctuation proofs](variance-h1.md) center at $\mathbb E m_n$. The full generality of Theorem C in the inventory remains a target.

Run Lake at the repository root, simulations from `oracle/` and TeX from `oracle/note/`. The [project README](../README.md) has the manuscript and replication links.
