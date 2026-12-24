# When a pilot inherits oracle risk, and what averaging buys

For squared-error risk the sufficient condition is
$\mathbb E\|q_n-f\|_2^2=o(n^{-2/3})$. This is a statement about
**absolute error**. Knowing which of two pilots has smaller error
leaves the size of both errors open.

## The results for estimated oracles

Throughout, $f$ is a fixed $H^1[0,1]$ density. A fitted histogram
minimizes squared distance to the pilot subject to using the empirical
mass of every selected bin. The data can be reused throughout. Write

$$
A(f)=C_{\rm hist}\int_0^1(f|f'|)^{2/3}.
$$

The statements below are proved in Lean, including the uniform case
$A(f)=0$. Sharpness means $n^{2/3}$ times expected integrated squared
error tends to $A(f)$.

| Result | What suffices |
|---|---|
| [True oracle](../lean/SharpRisk/Main.lean) | The expected infimum over all finite empirical histograms, with real knots, has this limit. |
| [Free knots](../lean/SharpRisk/Pilot.lean) | A measurable fit to a pilot of MISE $o(n^{-2/3})$, within $\tau_n=o(n^{-2/3})$ of the best squared fitting loss, is sharp. |
| [Grid knots](../lean/SharpRisk/FewBins.lean) | The same pilot condition and an exact measurable fit on $G_n$ equal cells with $G_n/n^{1/3}\to\infty$ suffice. |
| [Five-family selection](pooled-pilot-sharp.md) | Choose one pilot by pooled least-squares leave-one-out CV. The specified menu and grid give sharp risk. |
| [Five-family averaging](../lean/LinearStudy/Averaging.lean) | Average those pilots with exponential weights at any fixed $\beta>0$, then fit once. The same conclusion holds. |

For example, let $R_G$ be expected oracle loss on the grid for the
realized data. In [grid_root_bound](../lean/SharpRisk/PooledFinite.lean)
the finite-sample comparison is

$$
0\le\sqrt{R(\widehat H)}-\sqrt{R_G}\le2\sqrt{R(q)}.
$$

This follows by comparing the fit to the oracle through the pilot twice,
then applying Minkowski. The free-knot version adds $\sqrt{\tau_n}$.
The upper bound depends on the pilot error through

$$
R(q)=\|\mathbb E q-f\|_2^2+\int_0^1{\rm Var}(q(u))\,du.
$$

So the $L^2$ bias norm should be $o(n^{-1/3})$ and the integrated
variance $o(n^{-2/3})$ to apply this criterion. No derivative condition
on the pilot appears in that risk comparison. Stronger results about
[occupied bins and their contents](sharp-count-lean.md) use additional
hypotheses. For all near fits with real knots, the sharp count and
contents in probability use the local slope condition, the pilot
$L^2$ error $o_P(n^{-1/3})$, and tolerance $o(n^{-7/3})$. The contents
result assumes a nonuniform density.

### Why the A/B example is consistent with these theorems

In the [two-pilot construction](pilot-ranking.md#a-diverging-penalty-with-two-consistent-density-pilots)
let $x$ be the raw grid histogram, $M=(1+x)/2$, $r$ an accurate
density pilot, and $\delta=n^{-1/4}$. The judge sees only $A=x$ and
$B=(1-\delta)r+\delta M$.

* $A$ misses the condition on variance. Its squared bias is
  $O(G^{-2})$ while the integrated variance is asymptotic to
  $G/n\asymp n^{-2/3}\log n$. Fitting returns $A$ itself.
* $B$ misses the condition on bias at any nonuniform $f$.
  Its squared bias is asymptotic to $\delta^2\|1-f\|^2/4$. Its
  integrated variance is $o(n^{-2/3})$ by the bound for $r$ and
  $\delta^2 G/n=o(n^{-2/3})$. The sphere identity puts $B$ on the
  ray from $M$ through $r$, preserving all decisions of $r$.

If the judge can also choose $r$, the minimum pilot MISE is at most
$R(r)=o(n^{-2/3})$. The same is true of expected minimum realized
pilot ISE, since the minimum is inside the expectation. Both versions
of that judge are then guaranteed sharp. Any two pilots meeting the
condition have histogram risk difference $o(n^{-2/3})$. The theorems
leave room for finite-sample gains.

**Why the little $o$ matters.** Here is a direct calculation. At
$f(u)=1/2+u$, take $n=m^3$ for $m=2^k$, $k\ge1$. Use the empirical $m$-cell histogram as pilot.
It is feasible on the finer theorem grid, which has $m$ as a divisor
for offset zero. Fitting returns its heights. For $j$ equal cells the
squared approximation error is $1/(12j^2)$ and the projected squared
norm is $13/12-1/(12j^2)$. Thus the exact histogram risk is

$$
R_j=\frac{1}{12j^2}+\frac{j-13/12+1/(12j^2)}{n}.
$$

Both squared bias and variance are of order $n^{-2/3}$ for $j=m$,
yet $m^2R_m\to13/12$. Even the feasible $j=m/2$ gives
$m^2R_{m/2}\to5/6$. Hence a big-$O$ condition alone cannot guarantee
the sharp constant. This calculation and the bias breakdown above are
paper arguments.

## A single fit to averaged contrasts

Keep the [same pilots and scores](pooled-pilot-sharp.md). Given $m$
candidates with scores $S_j$, define

$$
 w_j=\frac{\exp[-n(S_j-\min S)/\beta]}
 {\sum_i\exp[-n(S_i-\min S)/\beta]},\qquad
 \bar q=\sum_j w_j q_j .
$$

Run the grid dynamic program once using the weighted average of the
pilot CDFs at the grid boundaries. At $\beta=2$, a score disadvantage
of $2/n$ reduces a pilot's relative weight by a factor $e$.
All weights are computed from the observed sample.

For any two feasible histograms the difference of squared fitting
losses is linear in the pilot up to a constant. Therefore

$$
L_{\bar q}(h)-L_{\bar q}(k)=
\sum_j w_j\{L_{q_j}(h)-L_{q_j}(k)\}.
$$

This simultaneously averages every split gain and every comparison
between complete partitions, preserving the magnitudes of the gains.
The chosen histogram can differ from every individual fit. It retains
empirical bin masses. Sampling one pilot at random would do something
different.

### Guarantee

[Averaging.lean](../lean/LinearStudy/Averaging.lean) uses the
existing `MenuOK` hypotheses. The theorem `finite` compares the new
pilot with a judge who can select any member after seeing the sample
and the truth. For fixed $\beta>0$ there is a constant $C$ independent
of $n$ with

$$
\sqrt{R(\bar q)}\le
\sqrt{\mathbb E\min_j\|q_j-f\|^2}+C\sqrt{m/n}.
$$

The same theorem applies the grid root bound above. This compares
against the best *pilot* in hindsight. There is no guarantee of
finite-sample improvement over hard selection.

1. `score_gap` proves $\sum_jw_j(S_j-S_k)\le\beta\log(m)/n$ for
   every candidate $k$. Apply $1+u\le e^u$ with
   $u=n(S_j-S_k)/\beta-\log m$, then weight and sum.
2. `compare_one` keeps the signed score difference in the original
   loss comparison. Sum against the realized weights. The common
   random score shift cancels. `avg_loss` applies convexity of
   squared distance to the resulting pilot.
3. `oracle_bound` integrates using the existing simultaneous CV
   error estimate. The proof uses $\log m\le m$, sufficient since
   $m=o(n^{1/3})$. `risk` transfers any accurate benchmark in the menu.
4. `five_sharp` uses the previous five-family selector as that benchmark.
   It constructs a measurable histogram rule before quantifying over
   densities. It gives the same sharp limit for all fixed offsets and
   all fixed positive temperatures.

## Paired experiment

We screened several temperatures and mixing rules on the previous
six-law test draws, then fixed $\beta=2$ for the primary fresh run.
We also added a uniform density, a linear density $1/2+u$ and Waves
shifted modulo one by $1/16$. The principal experiment has 5,000 new
paired samples per law at $n=500$ with 20 pilots and 32 grid cells.
The last column is the conditional mean risk of selecting one index
with probabilities $w$, averaged across samples. We evaluated every
candidate to calculate that diagnostic. Changes are relative to the
ordinary pooled CV winner. Errors are paired Monte Carlo standard
errors in percentage points.

| Law | CV winner | Averaged | Change ± SE | Random choice |
|---|---:|---:|---:|---:|
| Gentle | .010808 | .008414 | −22.15 ± .54% | −2.69% |
| Waves | .049137 | .048618 | −1.05 ± .08% | +.57% |
| Ramp | .028873 | .027274 | −5.54 ± .24% | +.25% |
| Bowl | .038061 | .036618 | −3.79 ± .17% | +.54% |
| Peak | .037593 | .036864 | −1.94 ± .20% | +2.05% |
| Modes | .080461 | .080345 | −.14 ± .05% | +.68% |
| Flat | .005293 | .003902 | −26.27 ± 1.02% | −.47% |
| Shift | .056693 | .055820 | −1.54 ± .09% | −.31% |
| Linear | .009401 | .007613 | −19.02 ± .62% | +1.69% |

For Linear, about 75% of the improvement is in empirical mass error
and 25% in approximation on the chosen partitions. On Flat, the
averaged pilot lost on 68.7% of individual samples yet reduced mean
loss by 26.3%. Occasional large losses matter. On Modes the largest
pilot weight averaged 0.954 and the change was small.

Additional experiments used 1,000 fresh paired draws per law at
$n=128$ and $2,000$, holding the menu and grid fixed. At 128 the
point estimates all improved. At 2,000 the change on Shift was
$+0.074\%\pm0.032\%$, on Peak $+0.024\%\pm0.134\%$ and on Modes
zero to numerical precision. The largest gains remained on Flat,
Gentle and Linear. These three sample sizes correspond to grid offsets
1, 1 and 0 in increasing order. A fixed 32-cell implementation should
not be extrapolated to arbitrarily large $n$. In the
[sensitivity experiment](../sim/pilot_average/sensitivity.csv) a
temperature of 8 hurt Peak by 4.56% at 500. There is no claim of
a globally optimal temperature.

### Code and checks

[estimate.py](../sim/pilot_average/estimate.py) exposes `fit(sample, beta=2)`
for the fixed benchmark, returning edges, empirical heights and weights.
It expects observations in the open unit interval. Numerical ties use
the leftmost predecessor within $2\cdot10^{-14}$ of the best score.
Cell boundaries go to the right in the simulation. This detail has
probability zero under the stated densities. No linear time claim
for the full pilot menu is made here.

Run from the repository root with the project toolchain, NumPy, SciPy
and base R. The last command regenerates [results.csv](../sim/pilot_average/results.csv)
and the sensitivity table, using 63,000 samples in total.

```sh
lake build SharpRisk.FivePilots:olean SharpRisk.PooledFinite:olean Mathlib.Tactic:olean
lake env lean oracle/lean/LinearStudy/Averaging.lean
cd oracle
export OPENBLAS_NUM_THREADS=1
python3 -B sim/pilot_average/check.py
python3 -B sim/pilot_average/experiment.py
```

The seven Lean reports use only `propext`, `Classical.choice` and
`Quot.sound`. [check.py](../sim/pilot_average/check.py) matches all
six archived CV baselines, checks direct deleted-observation scores
and weights and enumerates every partition on eight cells in 48
examples. It also checks the returned bin masses and losses against
the batch solver. The temperature screen is exploratory. The
[generator](../sim/pilot_average/samples.R) records separate seeds
for the fresh experiments.
