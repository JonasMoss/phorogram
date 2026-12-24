# Rules against each other on eight densities

All rules get the same samples and empirical heights. Entries in [result.txt](result.txt) are mean loss divided by mean loss of the oracle, with standard errors in parentheses, then the geometric mean and the worst case over the densities. 200, 100 and 40 samples for $n=10^3,10^4,10^5$. Bins of at most $12n^{-1/3}$ unless the rule has its own bound.

* `cosine pilot (level)`: cosine series, number of terms by cross-validation. `(slope)`: number of terms by an unbiased estimate of the error of the slope.
* `spline`: continuous linear spline, equal pieces, number by cross-validation. `slope x1.15`: the same with all slopes 15% steeper. The 15% and both variants were fixed before the runs.
* `penalized`: Theorem 3 of `penalized-sharp.md` on `claude/optimistic-brown-l8xkws`, by an alternating algorithm that may miss the minimum.
* `Theorem 2 literally`: the earlier version of the rule of Theorem 2 in [knot-density-slope.md](../../../notes/knot-density-slope.md), described after its proof.
* `residual (main)`: [relaxed.py](../../penalized/relaxed.py) with bin budget $\lambda n^{1/3}$. Its target is the best loss with that budget, not the oracle here. **Some runs timed out:** 62 of 100 for cosine, $n=10^4$, $\lambda=4$. At $n=10^5$ it has 10 samples at most, 3 for cosine and 2 for exponential. Its ratio uses the oracle on the samples that finished.

[menu.txt](menu.txt): $n=10^4$, $\lambda=2$, mean loss for the best histogram in the menu of the rule on `main`, its own choice, and the spline target on the same menu. 60 samples, 20 for linear and cosine.

Run: `mkdir dat; ./duel wave 10000 4096 100 dat; python3 main_rule.py wave 10000 100 2 > dat/wave_10000.main; python3 tab.py` (all settings are needed for the table). The Python scripts need `sim/penalized` on the path and its `width` executable.

## A taut string with a finite slope

[string_slope.cpp](string_slope.cpp), results in [string_slope.txt](string_slope.txt). The string of radius $r\,n^{-1/2}$ cuts $[0,1]$ into monotone stretches at the middles of its extreme pieces. On each piece the size of the slope is a least squares slope over $2k+1$ neighbouring pieces, moved inside the stretch at its ends. It is taken from the string (`string`) or from the sample (`data`). A wrong sign gives zero, then $z$ standard errors $(12\hat q/n)^{1/2}/w^2$ are added ($w$ the length of the window, $\hat q$ its mass). Then $K_{\hat s}$ is minimized, bins of at most $12n^{-1/3}$. Entry names are `source+z`.

The exploration tried $k\in\{3,5,8,12,20\}$, $z\in\{0,1\}$ and $k$ by cross-validation of the final histogram. After it $k=\operatorname{round}(n^{1/6})$ was fixed and run on fresh samples, also for $n=10^5$. `data+1`, $r=\frac12$, against the cosine pilot on the same samples (geometric mean, worst case):

| $n$ | String slope | Cosine pilot | Taut string alone |
|---|---|---|---|
| $10^3$ | 2.07, 3.76 | 1.90, 2.92 | 4.03, 4.79 |
| $10^4$ | 1.50, 1.79 | 1.46, 2.21 | 3.29, 4.06 |
| $10^5$ | 1.27, 1.48 | 1.25, 1.59 | 3.00, 3.36 |

* One standard error helps in the mean over the densities for both sources, both radii and all three $n$. At $n=10^3$ the mean goes from 5.31 to 2.07, at $n=10^5$ from 1.38 to 1.27.
* Short windows without the standard error fail badly ($k=3$, $n=10^4$: loss up to 25 times the oracle's): some slopes come out near zero and long bins follow.
* Cross-validation of $k$ did not beat the best fixed $k$.
* For smooth and wavy densities the cosine pilot is better, for linear, exponential, Laplace and kinks the string slope (from $n=10^4$ on).

The slope is [consistent](../../../notes/string-slope.md) for every $f\in H^1[0,1]$ (verified in [Lean](../../../lean/StringSlope.lean)).

Run: `./string_slope wave 10000 4096 100 dat 1` for all settings, then `tab.py` without `main` files.
