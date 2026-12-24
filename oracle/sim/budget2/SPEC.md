# Specification of the second budget benchmark, frozen before the samples were drawn

The [first benchmark](../budget/README.md) ended without a winner. Afterwards a cosine series with $x$ and $x^2$ added
[met its criteria](../budget/README.md#exploratory-a-cosine-series-with-x-and-x2) on the same samples. The change was
made after seeing which law failed, so it is a hypothesis. This is the test on new densities. The commit that adds
this file has all the code and no results.

**Question.** Can the slope of the cosine series with $x$ and $x^2$, alone or averaged with the string slope, replace
the spline pilot for histograms with at most $B=\lfloor n^{1/3}\rfloor$ bins?

**Laws.** 16 densities in $H^1[0,1]$, formulas and windows in [laws.R](laws.R). A density on the line is restricted to a
window, which is mapped to $[0,1]$. No poles and no jumps, since the theorems are for $H^1$. $\int f'^2$ was checked
to be stable from $2^{13}$ to $2^{17}$ cells.

* *Interior, 1 to 8.* Skewed unimodal, strongly skewed, kurtotic unimodal, separated bimodal, skewed bimodal, claw (Marron
  and Wand), smooth comb and triangle (Berlinet and Devroye). The windows hold nearly all the mass, so $f$ is small at the ends.
* *Ends, 9 to 16.* Rayleigh, gamma(2,1), Beta(1,10), logit-normal, lognormal, beta prime(1,3), a valley (the separated
  bimodal cut inside its modes), the Gumbel density cut to the right of its mode. Steep at an end, or a peak close to it.

Half of the laws are of the second kind because a set that is flat at the ends could not show what the extra terms do.
None of the 16 was used in [slope/duel](../slope/duel/README.md) or in the first benchmark. Left out of the set for this reason: normal,
exponential, Laplace, uniform. A sawtooth with ten teeth was on the first list and was replaced by the valley before any
fit, since no histogram with 12 bins can follow it.

**Settings.** As in the first benchmark: $n=100,500,2000$, 500 draws, common grid of 128 cells, empirical heights, bins of at
most $\max(3n^{-1/3},2/B)$ for the slope rules, spline by leaving one out as the reference, oracle on the same grid.
Only $\lambda=1$. Seed $20261224+100000k+n$ for law $k$. The extra terms are those of [ends.cpp](../slope/duel/ends.cpp): least squares in the span of
$1,x,x^2$ and the cosines, number of cosines by cross-validation. Nothing was tuned.

**Candidates.** `cosine+x+x2` and `mixed+x+x2`. For reference: string, cosine and mixed slope as before.

**Decision.** $R$ is the mean loss over that of the spline histogram. A candidate passes if at both $n=500$ and $n=2000$
the median of $R$ over the laws is at most 1.10, at least 14 of 16 laws have $R\le1.25$ (it was 10 of 12), and none has
$R>1.50$. $n=100$ is a stress test. If the estimates pass but a 95% bootstrap interval (4000 paired samples within
settings) crosses a cutoff the result is inconclusive.

**Second question.** Do the extra terms help? The geometric mean over laws of the ratio of mean losses, with against
without, for the two groups of laws separately. No cutoff.

**Checks.** The solver against exhaustive search on 3000 small problems. In every fit: the bin limit and a loss at least that of the oracle.

**Seen before the freeze.** One run with 3 draws per setting and seed 888, to see that it finishes. Its tables were deleted
without being read.
