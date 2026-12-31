# Can a histogram with few bins do without a pilot density?

*By an AI agent. The benchmark of [issue 10](https://github.com/JonasMoss/phorogram/issues/10): histograms with at
most $B=\lfloor\lambda n^{1/3}\rfloor$ bins, compared with the projection of a spline pilot with the same budget.
The rules, laws and cutoffs were [frozen](SPEC.md) before the samples were drawn. All numbers are in
[results.md](results.md), the losses of every draw in `draws.csv.gz`.*

## Decision

**No candidate passes. The spline pilot stays the recommendation.**

$R$ is the mean loss divided by that of the spline histogram, $\lambda=1$, over 12 Jones and Henderson laws with
500 draws each. To pass, a rule needs median at most 1.10, at least 10 laws with $R\le1.25$ and no $R>1.50$, at
both sample sizes. Brackets are 95% bootstrap intervals.

| Candidate | $n$ | Median $R$ | Laws with $R\le1.25$ | Largest $R$ | |
|---|---|---|---|---|---|
| Adaptive residual | 500 | 1.51 | 5 | 8.67 (8.36, 9.00), law 12 | fails |
| | 2000 | 1.34 | 5 | 4.21 (4.13, 4.28), law 13 | fails |
| String slope | 500 | 0.98 | 11 | 4.22 (3.96, 4.50), law 12 | fails |
| | 2000 | 1.01 | 10 | 3.07 (2.88, 3.27), law 12 | fails |
| Mixed slope | 500 | 0.87 | 12 | 1.21 (1.19, 1.25), law 13 | meets the criteria |
| | 2000 | 0.93 | 11 | 1.95 (1.91, 1.99), law 13 | fails |

![Ratios by law](ratios.png)

* **Cost of having no pilot.** For the string slope it is nothing on a typical law and a factor 3 to 4 on law 12.
  It fails only on the largest ratio.
* **The mixed slope is the closest.** It beats the spline on average on 10 of 12 laws at both sizes and fails on one
  law at $n=2000$. It is a hybrid, since half of it comes from a cosine pilot.
* **Supported sample sizes.** None. The mixed slope meets the criteria at $n=500$, but the rule was to meet them at
  both sizes. At $n=100$ no candidate without a pilot meets them. The mixed slope does.
* **Other budgets, $\lambda=\frac12$ and 2.** The same picture ([budget.png](budget.png), [excess.png](excess.png)).

## Why they fail

![Four failures](fits.png)

*Each panel is the draw where the failing rule has its median loss.*

**Adaptive residual: the criterion cannot see the error.** The rule penalizes the distance from the histogram to
piecewise affine trends. A histogram that is constant on each trend piece has distance zero, whatever its heights,
as [adaptive-trends.md](../../notes/adaptive-trends.md) points out. At $n=500$ the width bound is $1/4$, the length of the shortest
trend pieces. On laws 2 and 14 the four trend pieces are quarters, and in all of the first 100 draws the fit is these
four bins and nothing else, although 7 are allowed. On law 12 there are typically two trend pieces, and an affine
trend on half the interval does not follow the bump. The safeguard did not act in any draw at $\lambda=1$.
At $n=2000$ the bins are shorter, but on law 14 a third of the trend pieces are still a single bin.

**String slope: it cannot tell flat from rising.** Law 12 is a bump on a flat floor. The string goes up from the floor
to the top as one monotone stretch, and the slope is an average over neighbouring pieces plus one standard error. So
at $n=500$ the mean slope is about 3 on the flat part, where the truth is 0, and 3.5 at $x=0.32$, where it is 9. A
long bin then covers the foot of the bump. The loss is also very variable: its 5% and 95% points are 0.04 and 0.28.

**Mixed slope: the cosine half.** Law 13 rises from near 0 to 5.6 within $0.05$ of the left end. A cosine series has slope 0
at the ends and at most $n^{1/3}=12$ terms here. At $x=0.008$ its mean slope is 5, the string's 117, the true one 216. The
cosine slope alone has $R=3.43$ on this law, the string slope 1.28. The two slopes fail on different laws, and
their mean halves both errors.

These are not forced partitions: the width bound of the slope rules never forced (nearly) equal bins.

## Is the residual histogram worth more work?

Not in this form. Its median is above 1.10 at both sizes and its worst cases are structural. The proofs need
trend pieces much longer than the bins, and at these $n$ there is no room for that. It is good where the density is nearly affine:
$R=0.18$ on the uniform and 0.69 on $2x$ at $n=500$ (diagnostics, not part of the decision). On its own dyadic grid the
median and largest $R$ are much the same.

## Exploratory: a cosine series with $x$ and $x^2$

*Computed after the results, on the same samples, so it is not part of the decision.* The mixed slope fails because a
cosine series is flat at the ends. Adding $x$ and $x^2$ to the series
[was tried earlier](../slope/duel/README.md#extra-terms-for-the-ends) on other densities and helped where they are
steep at the ends. It should have been a candidate here and was left out. [extra.cpp](extra.cpp), all laws in
[extra.txt](extra.txt), nothing tuned:

| Slope | Median $R$, $n=500$ / $2000$ | Laws with $R\le1.25$ | Largest $R$ |
|---|---|---|---|
| Cosine | 0.92 / 0.96 | 11 / 11 | 1.63 / 3.43 |
| Cosine $+x+x^2$ | 0.84 / 0.87 | 12 / 12 | 1.14 / 0.96 |
| Mean of string and cosine | 0.87 / 0.93 | 12 / 11 | 1.21 / 1.95 |
| Mean of string and cosine $+x+x^2$ | 0.84 / 0.86 | 12 / 12 | 1.20 / 1.14 |
| Gaussian kernel without boundary correction | 1.14 / 1.32 | 7 / 5 | 1.60 / 2.05 |

With the extra terms both rules would have met the criteria. These twelve laws had been seen, so this needed a frozen test on new
densities. **[Both failed it](../budget2/README.md)**, on narrow peaks. With up to $4n^{1/3}$ cosines the first one [passed a third test](../budget3/README.md). Such a rule has a pilot, a series in place of a spline, and there is no Lean proof for the extra terms.
The kernel is what one would use on the whole line. It fails on $[0,1]$ where the density does not go to zero at the ends.
For the string slope, detecting flat stretches inside a monotone one has not been tried.

## Theory

* The slope rules, with the count cap and the bound on the bins used here, attain the whole
  [budget curve](../../notes/slope-budget.md) $G_f(\lambda)$ for every $f\in H^1$, in probability and in mean, with a Lean proof. The
  grid must grow faster than $n^{1/3}$. Here it is fixed at 128 cells.
* The residual rules have [paper proofs](../../notes/relaxed-cuts.md), see also [adaptive trends](../../notes/adaptive-trends.md)
  and [the price of a knot](../../notes/knot-price.md). The [pinned rule](../../INTRINSIC-LEAN.md#pilot-free-budget-theorem) has a Lean proof.

So both kinds are sharp in the limit and neither is safe at $n=2000$. The theorems say nothing about when the limit sets in.

## What the design costs

* **128 cells.** With 256 cells the slope rules and the spline lose 0 to 2% less on average, and no conclusion changes.
  The residual rules were too slow for 256.
* **Time**, median at $n=2000$, $\lambda=1$: 0.5 ms for the slope rules, 3.5 ms for the spline, 34 ms for the adaptive residual.
* **Without a limit on the number of bins** all three slope rules are better than the taut string and Freedman and Diaconis on
  average. The last table but one in [results.md](results.md) has the numbers.

## Run

```sh
RESEARCH_DIR=/path/to/research OUT=/path/to/scratch ./run.sh
```

About 70 minutes on 4 cores and 300 MB of disk. `RESEARCH_DIR` is a checkout of JonasMoss/research with the corrected generator, whose hash
is checked. Finished jobs in `OUT` are kept if the script is restarted.

**Added after the freeze.** The figures (`plot.py`, `fits.py`), an option in `slopes.cpp` that prints the edges of one draw,
their calls in `run.sh`, the exploratory section, and this note. No fit, table or cutoff was changed. The explanations of the failures were made
after the results were seen.
