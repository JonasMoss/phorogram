# Adding Legendre pilots

After the main [comparison](RESULTS.md) we examined the pooled winner
on beta prime. Of 500 draws at n = 500 it chose Legendre 496 times.
Removing our width charge made essentially no difference there. We tried
adding shifted orthonormal Legendre projections to the average on the
first 100 original draws of each setting. This reduced geometric mean
error by about 2%, 5% and 7%. This check was exploratory.

The follow-up fixes `legendre=True`, adding degrees 1, 2, 4, ... through
the largest power of two at most $\min(64,\lceil6n^{1/3}\rceil)$.
Scores use the unrounded sample and the same LOO rule and temperature.
The grid, price and empirical heights stay as in the default procedure.
Use **200 fresh paired samples** for each of the same 20 laws at each
size with seed 846371 + 100000 times law number + n. No new densities.
Compare to the original default, both smooth splines, the CV spline
histogram, the four-family pool, and the new pilot with free edges or
a matched bin cap. Report the same mean ratios and uncertainty as before.
Keep the controls and the new results separate from the initial benchmark.

## Result on the fresh samples

[Draws](followup.csv.gz) · [All ratios and intervals](followup_summary.csv) ·
[Analysis](followup_report.py) · [Run script](followup.sh)

**For practical use on a known interval, I would start with
`fit(x, legendre=True)`.** The optional pilot improved the geometric
mean error by 2.0%, 5.4% and 6.9% on new samples. The width price stays
at 0.1/n. The no-argument default retains the original two-family rule
so the [main experiment](RESULTS.md) is easy to reproduce.

Each entry divides the extended fit's mean integrated squared error
by a comparator's, then takes the geometric mean over the same 16
difficult densities. Brackets give paired 95% Monte Carlo intervals.

| Comparator | 100 | 500 | 2,000 |
|---|---:|---:|---:|
| Original pseudo-regular fit | .980 [.974, .985] | .946 [.941, .951] | .931 [.926, .936] |
| Same extended pilot, matched bin cap | .930 [.925, .935] | .898 [.893, .902] | .862 [.858, .866] |
| Same extended pilot, free edges | 1.022 [1.019, 1.024] | 1.022 [1.020, 1.025] | 1.029 [1.028, 1.031] |
| CV spline histogram | .798 [.783, .813] | .837 [.827, .846] | .855 [.848, .862] |
| Four-family pooled histogram | 1.016 [1.005, 1.027] | 1.013 [1.002, 1.024] | .810 [.802, .818] |
| Smooth CV linear spline | .847 [.828, .866] | .950 [.935, .966] | 1.020 [1.007, 1.033] |
| Sliding linear spline | .653 [.639, .667] | .634 [.622, .646] | .985 [.968, 1.003] |

Mean runs / bins were 9.6 / 22.5, 16.9 / 38.4 and 26.8 / 60.3.
The extended estimator took about 3.0, 4.5 and 7.2 ms with the C search
in a separate run of the [timing protocol](timings.py) using
`measure(lambda x: fit(x, legendre=True), samples)`. Timings vary with load.

At 500 observations, the extended estimator beat the spline histogram
on all 16 densities and the smooth CV spline on 11. Against the pool
it won on only 6. The arithmetic mean of the 16 errors favored the
extension (.0584 vs .0616 for pooled), while the geometric mean ratio
slightly favored the pool. At 2,000 it won on 8 against the pool.
Large gains on selected densities can drive these comparisons.

On beta prime at 500, MISE fell from .11665 to .07612. The pool was
still better at .05350. On the four controls, errors at 500 were .00454
(uniform), .01087 (2x), .01489 (3x²) and .16191 (RMG16). The sliding
linear spline was much better on the two polynomials, at .00629 and
.00576. The experiment used fresh draws following a design change
motivated by this catalogue. Performance on new laws is still open.
