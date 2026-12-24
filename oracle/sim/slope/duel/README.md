# Rules against each other on eight densities

All rules get the same samples and empirical heights. Entries in [result.txt](result.txt) are mean loss divided by mean loss of the oracle, with standard errors in parentheses, then the geometric mean and the worst case over the densities. 200, 100 and 40 samples for $n=10^3,10^4,10^5$. Bins of at most $12n^{-1/3}$ unless the rule has its own bound.

* `cosine pilot (level)`: cosine series, number of terms by cross-validation. `(slope)`: number of terms by an unbiased estimate of the error of the slope.
* `spline`: continuous linear spline, equal pieces, number by cross-validation. `slope x1.15`: the same with all slopes 15% steeper. The 15% and both variants were fixed before the runs.
* `penalized`: Theorem 3 of `penalized-sharp.md` on `claude/optimistic-brown-l8xkws`, by an alternating algorithm that may miss the minimum.
* `Theorem 2 literally`: the earlier version of the rule of Theorem 2 in [knot-density-slope.md](../../../notes/knot-density-slope.md), described after its proof.
* `residual (main)`: [relaxed.py](../../penalized/relaxed.py) with bin budget $\lambda n^{1/3}$. Its target is the best loss with that budget, not the oracle here. **Some runs timed out:** 62 of 100 for cosine, $n=10^4$, $\lambda=4$. At $n=10^5$ it has 10 samples at most, 3 for cosine and 2 for exponential. Its ratio uses the oracle on the samples that finished.

[menu.txt](menu.txt): $n=10^4$, $\lambda=2$, mean loss for the best histogram in the menu of the rule on `main`, its own choice, and the spline target on the same menu. 60 samples, 20 for linear and cosine.

Run: `mkdir dat; ./duel wave 10000 4096 100 dat; python3 main_rule.py wave 10000 100 2 > dat/wave_10000.main; python3 tab.py` (all settings are needed for the table). The Python scripts need `sim/penalized` on the path and its `width` executable.
