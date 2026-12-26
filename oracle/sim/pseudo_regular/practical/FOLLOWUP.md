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
