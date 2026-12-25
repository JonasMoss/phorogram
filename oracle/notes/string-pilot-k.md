# Choosing $k$ from the data

*Simulations only. Nothing here is proved.*

[string-pilot-samples.md](string-pilot-samples.md) shows that averages over $k$ bins of the string reach the oracle's constant for some slowly growing $k$. It does not say which. Here are rules that choose $k$ from $1,2,3,4,6,8,12,16,24,32$ with the sample itself.

* **Ten-fold cross-validation.** The string is computed from nine tenths of the sample and the pilot is scored on the rest, by $\int g^2-2\int g\,dF_{\rm held}$.
* **Leave-one-out shortcut.** Keep the bins of the string from the full sample and take out only the observation's own contribution to the slopes. This is not a true leave-one-out score, since the bins depend on the sample. It needs one string.
* **$k=n^{2/15}$**, rounded. This is 3, 3 and 5.

Runs stop at the peaks and dips of the string. Loss of the final histogram, scaled as in [string-pilot.md](string-pilot.md), for $n=10^3,10^4,10^5$. Standard errors are mostly near $0.01$ (0.06 for one entry marked *). Code: [choose.cpp](../sim/stringpilot/choose.cpp), results: [choose.csv](../sim/stringpilot/choose.csv).

| | one peak | two peaks | uneven peaks |
|---|---|---|---|
| String | 0.87, 0.79, 0.76 | 1.11, 0.97, 0.88 | 1.02, 0.89, 0.83 |
| $k=1$ | 0.44, 0.49, 0.51 | 0.63, 0.55, 0.56 | 0.70, 0.57, 0.58 |
| $k=n^{2/15}$ | 0.37, 0.39, 0.37 | 0.63, 0.48, 0.43 | 1.07*, 0.50, 0.47 |
| $k$ by ten-fold | 0.39, 0.40, 0.40 | 0.61, 0.52, 0.49 | 0.69, 0.54, 0.54 |
| **$k$ by the shortcut** | **0.36, 0.35, 0.36** | **0.62, 0.47, 0.43** | **0.69, 0.49, 0.48** |
| Best fixed $k$ in hindsight | 0.35, 0.35, 0.35 | 0.61, 0.46, 0.42 | 0.70, 0.50, 0.46 |
| $k$ with the smallest pilot error | 0.36, 0.37, 0.37 | 0.57, 0.50, 0.48 | 0.66, 0.53, 0.53 |
| Kernel, leave-one-out | 0.35, 0.30, 0.31 | 0.37, 0.32, 0.33 | 0.49, 0.39, 0.37 |

1. **The shortcut works.** It is within about $0.015$ of the best fixed $k$ in all nine cases. (The best fixed $k$ is from [chords.csv](../sim/stringpilot/chords.csv), same samples.) We have no proof that it does so in general, or that its $k$ tends to infinity.
2. **Ten-fold cross-validation finds the pilot with the smallest error, and that is the wrong target.** It picks smaller $k$ and is close to the row for the smallest pilot error. For $n\ge10^4$ and the two densities with two peaks, that row is itself worse than the shortcut.

*These numbers are for the tube $n^{-1/2}$. A narrower one is better, see the last section.*

## Why the pilot error is the wrong target

Two peaks, $n=10^5$, 50 samples. "Near turns" is within $0.05$ of a peak, a dip or an end. Code: [zones.cpp](../sim/stringpilot/zones.cpp).

| $k$ | pilot error near turns | pilot error elsewhere | final loss near turns | final loss elsewhere |
|---|---|---|---|---|
| 1 | 0.37 | 0.33 | 0.13 | 0.43 |
| 2 | 0.40 | 0.27 | 0.12 | 0.38 |
| 4 | 0.49 | 0.19 | 0.12 | 0.33 |
| 8 | 0.73 | 0.16 | 0.13 | 0.30 |
| 16 | 1.23 | 0.52 | 0.12 | 0.33 |

Near the turns the error of the pilot grows with $k$, but the final histogram does not get worse there. Elsewhere larger $k$ helps both. So the error of the pilot is dominated by places where it does little harm, and a criterion that aims at it chooses $k$ too small. The bound $\sqrt{\text{loss}}\le\sqrt{\text{oracle}}+2\sqrt{\text{pilot error}}$ is far from tight there.

This is a warning for the choice of widths too, but for the kernel the effect is small in these simulations.

## Scores that aim at the right target

Two repairs of cross-validation, on the same samples. Code: [score.cpp](../sim/stringpilot/score.cpp), results: [score.csv](../sim/stringpilot/score.csv).

* **Without turns.** The score leaves out the bins of the string that are a peak, a dip or an end.
* **Final histogram.** Five-fold cross-validation of the histogram that is fitted to the pilot, in place of the pilot.

| $n=10^3,10^4,10^5$ | one peak | two peaks | uneven peaks |
|---|---|---|---|
| Ten-fold | 0.39, 0.40, 0.40 | 0.61, 0.52, 0.49 | 0.69, 0.54, 0.54 |
| Ten-fold without turns | 0.38, 0.37, 0.36 | 0.69, 0.47, 0.43 | 0.98, 0.51, 0.47 |
| Final histogram, five-fold | 0.39, 0.40, 0.38 | 0.61, 0.48, 0.44 | 0.70, 0.51, 0.49 |
| Shortcut | 0.36, 0.35, 0.36 | 0.62, 0.47, 0.43 | 0.69, 0.49, 0.48 |
| Shortcut without turns | 0.37, 0.35, 0.35 | 0.71, 0.46, 0.42 | 1.24, 0.52, 0.46 |
| Best fixed $k$ in hindsight | 0.35, 0.35, 0.35 | 0.61, 0.46, 0.42 | 0.70, 0.50, 0.46 |

* Leaving out the turns brings ten-fold cross-validation from 0.40, 0.49, 0.54 to 0.36, 0.43, 0.47 at $n=10^5$, which is close to the best fixed $k$. This supports the explanation above.
* At $n=10^3$ it is harmful for two peaks and much worse for uneven peaks. There the bins at the turns cover much of the density, and what is left does not show that a large $k$ is bad. Leaving out two or four more bins on each side is no better, and mostly worse.
* Cross-validation of the final histogram needs no choice of what to leave out and never fails badly. At $n=10^5$ it is about 0.02 worse than the shortcut on average.
* The shortcut on the whole interval is still the best choice over all nine cases.

**The choice of $k$ is no longer what limits the method.** The best fixed $k$ itself is at 0.35, 0.42, 0.46 for $n=10^5$, against 0.31, 0.33, 0.37 for the kernel and 0.27, 0.28, 0.30 for the oracle on the grid. A better score cannot close that gap.

## Against the kernel

The kernel with cross-validated width is better in nearly all of the nine cases. A fourth density in `choose.csv` has one wide peak and a very narrow one, with a ratio of 12 between their widths. A single width should suffer there. The string with the shortcut has 0.67, 0.58, 0.64 and the kernel 0.71, 0.58, 0.58. So the string is slightly ahead only at $n=10^3$. For $n\ge10^4$ this comparison is not reliable: the kernel takes the smallest width allowed, and the grid for the cuts is coarse for the narrow peak.

## Against the string slope rule

[string-slope.md](string-slope.md) has an earlier rule with a Lean theorem. It takes a least squares slope of the sample over $2k+1$ bins of the string, $k=\operatorname{round}(n^{1/6})$, adds one standard error, and minimizes the loss that this slope predicts, with bins of at most $n^{-1/3}$. Its tube is $\frac12n^{-1/2}$. A fit to a pilot $g$ depends on $g$ only through $g'$, so both rules do the same thing with a different estimate of $f'$. Same samples, code [versus.cpp](../sim/stringpilot/versus.cpp), results [versus.csv](../sim/stringpilot/versus.csv), for $n=10^3,10^4,10^5$:

| | one peak | two peaks | uneven peaks |
|---|---|---|---|
| Averages, $k$ by the shortcut, tube $n^{-1/2}$ | 0.36, 0.35, 0.36 | 0.62, 0.47, 0.43 | 0.69, 0.49, 0.48 |
| **Averages, $k$ by the shortcut, tube $\frac12n^{-1/2}$** | 0.37, 0.33, 0.34 | 0.45, 0.39, 0.38 | 0.50, 0.41, 0.40 |
| String slope rule | 0.39, 0.36, 0.35 | 0.42, 0.41, 0.38 | 1.05, 0.48, 0.42 |
| **String slope and cosine slope, mean of the two** | 0.29, 0.29, 0.32 | 0.31, 0.32, 0.33 | 0.75, 0.35, 0.36 |
| Kernel, leave-one-out | 0.35, 0.30, 0.31 | 0.37, 0.32, 0.33 | 0.49, 0.39, 0.37 |
| Oracle on the grid | 0.19, 0.23, 0.27 | 0.22, 0.25, 0.28 | 0.25, 0.26, 0.30 |

* **The tube matters more than the choice of $k$.** Half the radius improves the averages in eight of the nine cases, for the uneven peaks at $n=10^3$ from 0.69 to 0.50. The radius $\frac12$ was taken from the earlier rule and not tuned here. All other tables in this note and in string-pilot.md use the wider tube.
* With the same tube the averages are about as good as the string slope rule, and much better for the uneven peaks at $n=10^3$, where a fixed $k$ is too large. At $n=10^5$ the differences are at most $0.02$.
* The mean with a cosine slope, which is also in Lean (`mix_program`, in probability), is the best rule from the string in eight of the nine cases, and about as good as the kernel for $n\ge10^4$.

