# Specification of the third budget benchmark, frozen before the samples were drawn

In the [second benchmark](../budget2/README.md) the slope of a cosine series with $x$ and $x^2$ failed on narrow peaks. With up to
$4n^{1/3}$ cosines instead of $n^{1/3}$ it met the criteria, but this was found on the same samples. This is the test on new densities. The commit that adds
this file has all the code and no results.

**Question.** Can this slope replace the spline pilot for histograms with at most $B=\lfloor n^{1/3}\rfloor$ bins?

**One candidate.** `4 cosine`: least squares in the span of $1,x,x^2$ and at most $\lfloor4n^{1/3}\rfloor$ cosines, their number by cross-validation. For
reference, without a verdict that counts: at most $1$, $2$ and $6$ times $n^{1/3}$ cosines, the string slope, and the mean of the string slope and the candidate.

**Laws.** 16 densities in $H^1[0,1]$, formulas and windows in [laws.R](laws.R). No poles and no jumps. $\int f'^2$ was checked to be stable from $2^{13}$ to $2^{17}$ cells.

* *Narrow peaks and several modes, 1 to 8.* Outlier, trimodal, asymmetric claw, discrete comb (Marron and Wand), Student $t$ with 3 and 2 degrees of freedom,
  a spike on a hill, a narrow and a wide mode.
* *Ends, 9 to 16.* Lognormal with $\sigma=1/2$, inverse gamma(2,1), beta prime(2,3), a mixture of two exponentials, exponentials at both ends, a triangle with
  its peak at 0.1, a uniform density with a bump near an end, a chirp.

The set leans towards narrow peaks because the last rule failed there. The narrowest are the asymmetric claw, with a peak of standard deviation 0.6 cells of the grid and 1.6% of the mass, and
the discrete comb, with three of 1.1 cells. None of the 16 was used for a cosine series in an earlier benchmark. Outlier and trimodal were used on the whole
line with [other slopes](../slope/line/README.md). Lognormal and beta prime occurred in the second benchmark with other parameters.

**Settings.** As before: $n=100,500,2000$, 500 draws, common grid of 128 cells, empirical heights, bins of at most $\max(3n^{-1/3},2/B)$ for the slope rules,
spline by leaving one out as the reference, oracle on the same grid. Seed $20270101+100000k+n$ for law $k$. Samples and fits are made by the programs of the second benchmark,
[data.R](../budget2/data.R) and [cap.cpp](../budget2/cap.cpp).

**Decision.** That of the second benchmark. $R$ is the mean loss over that of the spline histogram. The candidate passes if at both $n=500$ and $n=2000$ the median of $R$ is
at most 1.10, at least 14 of 16 laws have $R\le1.25$, and none has $R>1.50$. $n=100$ is a stress test. If the estimates pass but a 95% bootstrap interval (4000
paired samples within settings) crosses a cutoff the result is inconclusive.

**Seen before the freeze.** One run with 3 draws per setting and seed 888, to see that it finishes. Its tables were deleted without being read.
