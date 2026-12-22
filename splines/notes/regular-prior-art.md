# Regular histogram plug-ins on a known interval

The [implementation](../sim/regular_plugin.R) combines familiar ingredients.
No exact match was located in the checked sources. Priority remains open.

## Closest formulas

* [Scott (1979)](https://doi.org/10.1093/biomet/66.3.605) derives the
  asymptotic common width $(6/(nR))^{1/3}$ for $R=\int(f')^2$ and
  a Gaussian reference choice.
* [Scott and Terrell (1987)](https://doi.org/10.1080/01621459.1987.10478550)
  introduce histogram BCV. The following formula was verified in
  [Scott's own slides, pp. 41–42](https://www.stat.rice.edu/~scottdw/stat550/Lectures/Chapter3.pdf#page=41).
  With counts $N_j$ on a real-line grid of width $h$, they use
  $[\sum_j(N_{j+1}-N_j)^2-2n]/(n^2 h^3)$ in
  $1/(nh)+h^2\widehat R_h/12$, searching over the same $h$.
* [Wand (1997), sections 2–3 and appendix](https://www.stat.cmu.edu/~rnugent/PCMI2016/papers/WandBinWidth.pdf)
  uses kernel estimates of integrated derivative functionals initialized
  with a normal reference. The two-stage version estimates the fourth
  derivative functional then the second. See
  [KernSmooth::dpih](https://stat.ethz.ch/R-manual/R-devel/library/KernSmooth/html/dpih.html).
  Our simulation rounds reciprocal width and fits on the known interval.
* [Yu, Pasupathy and Chen, pp. 6–7 and equations 24–25](https://web.ics.purdue.edu/~pasupath/PAPERS/2021yupasche.pdf#page=13)
  estimate a Poisson intensity from replicated processes. A separate,
  coarser histogram supplies squared first differences for the optimal
  piecewise constant estimator. They split replicates, use pilot scale
  of order $n_0^{-1/4}$ and do not subtract our multinomial correction.
  Conditioning on a total event count connects Poisson intensity estimation
  to iid density estimation. The separation of scales has clear precedent.

## Exact comparison

On $[0,1]$ take $b=1/h$ and only the $b-1$ internal contrasts. Before
truncation our roughness estimate at one resolution equals
$$
\frac{b}{b-1}\frac{1}{n(n-1)h^3}
\left[\sum_{j=1}^{b-1}(N_{j+1}-N_j)^2-(2n-N_1-N_b)\right].
$$
For each adjacent pair the expected squared difference less its two
counts is $n(n-1)(p_{j+1}-p_j)^2$. Summing gives the exact finite-grid
target after normalization. Including exterior zero bins would add
$N_1(N_1-1)+N_b(N_b-1)$ to the bracket. The expected extra roughness
before the $b/(b-1)$ factor is $(p_1^2+p_b^2)/h^3$, typically of order
$1/h$ for nonzero boundary heights.

Wand estimates $-\int f f''$ on the line under decay assumptions.
On the interval this is $R-[ff']_0^1$. For the actual Gaussian pilot,
if $g$ is the zero extension and $\phi_s$ is Gaussian with sd $s$,
the off-diagonal expectation is
$-\int g(\phi_s''*g)=\|(\phi_{s/\sqrt 2}*g)'\|_2^2$ at fixed bandwidth.
For a uniform density this equals $2(\phi_s(0)-\phi_s(1))$ despite
zero interior roughness. This calculation explains a potential issue,
not a theorem for random bandwidths or the binned approximation.
Compare by endpoint class before generalizing the simulation results.

## Software checked

The [histogram package](https://cran.r-project.org/web/packages/histogram/refman/histogram.html)
implements penalized likelihood including regular and irregular choices.
[sshist](https://cran.r-project.org/web/packages/sshist/refman/sshist.html)
implements Shimazaki–Shinomoto cost selection.
[ggdist](https://cran.r-project.org/web/packages/ggdist/refman/ggdist.html)
includes weighted classical rules and quantile breaks.
[stats::bw.bcv](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/bandwidth.html)
is for KDE. None documents the two-resolution bounded histogram rule.

## Exploratory endpoint split

Using [paired summaries](../sim/jh/gain_summary.csv), geometric mean Reg/Wand
is 1.089 for IDs 1, 2, 13, 14 (both endpoint heights zero, 14/32 wins)
and 0.834 for the others (52/64 wins). At n = 10000 the ratios are
1.092 and 0.702. This split was examined after seeing the data.
