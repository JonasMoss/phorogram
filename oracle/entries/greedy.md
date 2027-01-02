# Greedy splitting when the density is known

*Written by an AI agent. No human has read this. The literature check was a limited search, so nothing here is claimed to be new.*

## The answer

Suppose the density $f$ and the sample are both known. Build a histogram by splitting. Start with one bin, make the cut that lowers
the true squared error most, and go on in the two parts. Stop where no cut helps. The heights are the usual ones, computed from the counts.
How much is lost against the best histogram for the same sample?

**A constant factor, not the rate.** For continuous densities with finitely many well-behaved pieces, the loss has the best possible rate $n^{-2/3}$. In simulations it is about 1.3 times that of the best partition.

Greedy splitting only lowers the loss, and it never moves a cut. So two things decide how well it does: **where it starts, and which cuts are on offer.**

* **Stuck.** If a wide bin has no useful cut on offer, splitting stops there and the rate is lost.
* **The rate.** With all cuts on offer and a Lipschitz density, it is enough that in every bin some cut removes a fixed share of the bias. It is also enough to start from the best number of equal bins, since splitting can only improve them.
* **The best constant.** One start is not enough, since early cuts stay in the wrong places. Combining the cuts from more and more different starts is enough.

| Start | Cuts on offer | Result | For which $f$ | Status |
|:--|:--|:--|:--|:--|
| One bin | All | The rate | Finitely many regular pieces | Lean, [Theorem 1](#1-the-rate-from-one-bin) |
| Best number of equal bins | Any | The rate | $H^1[0,1]$, not uniform | Lean, [safe start](#1-the-rate-from-one-bin) |
| Many equal bins | $M$ random ones per bin | One constant $C_M$ | $H^1[0,1]$ | Lean, [Theorem 5](#5-random-candidate-cuts) |
| One bin | $M$ random ones per bin | The same $C_M$, or stuck | Depends on $f$ and $M$ | [Theorem 5](#5-random-candidate-cuts) and below it |
| One bin, or a few different starts, cuts pooled | All | A fixed share is lost | Linear, not uniform | Lean, [Theorem 4](#4-several-starts-together) |
| More and more different starts, cuts pooled | All | The best constant | Linear, not uniform | Lean, [Theorem 4](#4-several-starts-together) |
| The same inside many blocks | All | The best constant, without knowing $f$ | $H^1[0,1]$ | Lean, [rule](#4-several-starts-together) |

This is a benchmark, not an estimator, because it uses $f$. CART grows the same kind of tree from the sample alone, and then more choice does harm. The two are compared in [fitted trees](fitted-trees.md#4-cart-and-greedy-splitting).

## Setting

The setting is that of [the best partition](oracle-loss.md#setting). Names after *short:* are readable restatements of the theorems in Lean, collected in [one folder](../lean/Survey/README.md).

* We have $n$ independent observations from a density $f$ on $[0,1]$. A histogram $H$ has on each bin the height count$/(n\cdot$width$)$. Its loss is $L=\int(H-f)^2$.
* $f\in H^1[0,1]$ means that $f$ is absolutely continuous with $\int f'^2<\infty$. Put $J=\int_0^1(f|f'|)^{2/3}$.
* The **bias** of a bin is $\int(f-\bar f)^2$ over the bin, where $\bar f$ is the mean of $f$ there. The rest of its loss is the **noise**, which comes from the count.
* $L_*$ is the least loss over all partitions. For $f\in H^1[0,1]$, $n^{2/3}\mathbb E L_*\to CJ$ with $C\approx0.22$ ([Theorem 1 there](oracle-loss.md#1-the-least-loss)).
* $L_{\rm greedy}$ is the loss of greedy splitting from the single bin $[0,1]$. Cuts can be anywhere, and an observation at a cut may go to either side.
  Splitting can go on for ever, but the loss falls at each cut. So $L_{\rm greedy}$ is defined as the limit.
* The **constant** of a rule is the limit of $n^{2/3}\mathbb E L/J$, if there is one.

**The local model** is the one [there](oracle-loss.md#why): a line plus Brownian motion $W$, with length measured in [natural lengths](oracle-loss.md#natural-lengths). A bin $I$ costs $\frac{|I|^3}{12}+\frac{(\Delta_I W)^2}{|I|}$, where $\Delta_IW$ is the increment of $W$ over $I$.
The constant is the cost per natural length from a long starting bin. For linear $f$ the formula is exact for samples too, with the centred counts in place of $W$ (Lean, [`scaled_binLoss`](../lean/Greedy/Affine.lean)).

## 1. The rate from one bin

**Finitely many regular pieces.** We say that $f$ has finitely many regular pieces if it is continuous and $[0,1]$ splits into finitely many pieces, on each of which one of two things holds. Either $f$ is constant, or
$f$ is $C^1$ inside with $f'\ne0$, and at each end $e$ of the piece $|f'(x)|$ behaves like $a|x-e|^{\alpha-1}$ with some $a>0$ and $\alpha\ge1$. The two exponents at a point may differ.
Smooth densities whose critical points have finite order are of this kind, also with corners and flat stretches. (Lean calls this class `Tame`. In [the entry on the best partition](best-partition.md) that word means definable, which is another condition.)

**Theorem 1** (Lean, [`LipDensity.rate`](../lean/Greedy/RateSlope.lean) and [`greedy_one_bin`](../lean/Greedy/RateTheorem.lean); short: [`one_bin`](../lean/Survey/Greedy.lean)). *Let $f$ be a Lipschitz density on $[0,1]$. Suppose there is $\kappa>0$ such that in every bin some cut lowers the bias by at least $\kappa$ times the bias. Then there is a constant $A_f$ with*
$$n^{2/3}\,\mathbb E L_{\rm greedy}\le A_f\quad\text{for all }n\ge1.$$
*Every density with finitely many regular pieces satisfies this, and then also $\liminf_n n^{2/3}\,\mathbb E L_{\rm greedy}\ge CJ$.*

* **Ties** between best cuts may be broken in any way, also with the help of the sample, and $A_f$ does not depend on how. The means need $L_{\rm greedy}$ to be measurable, and for regular pieces such a choice exists ([`Tame.exists_selection`](../lean/Greedy/RateChoice.lean)). Without measurability, one function of the sample with mean at most $A_fn^{-2/3}$ bounds the losses of all greedy rules at once ([`greedy_rate`](../lean/Greedy/RateTame.lean) for regular pieces).
* **Examples.** $f=\frac12+x$ ([`density_rate`](../lean/Greedy/RateTheorem.lean)). The uniform density is allowed, but has $J=0$. For regular pieces every sample has a greedy rule ([`Tame.exists_greedy`](../lean/Greedy/RateTheorem.lean)).
* **The constant.** No useful value of $A_f$ is known, so it is not proved that greedy splitting from one bin beats equal bins.

*Idea.* Compare the greedy cut with the cut $u$ that removes the share $\kappa$ of the bias. The greedy cut is at least as good for the loss. While the bias is large against the noise at $u$, the greedy cut lowers the bias by a fixed factor too. The place $u$ depends on $f$ and the bin, but not on where the noise is large. So many cuts to choose from do no harm.
The noise is summed over levels of the bias, so the bins need not be counted ([`rate_core`](../lean/Greedy/RateBound.lean)). There is [another proof on paper](../notes/greedy-one-bin.md#2-the-rate-from-one-bin).

**A safe start** (Lean, [`safe_start`](../lean/Greedy/SafeStart.lean) and [`safe_rate`](../lean/Greedy/SafeRate.lean); short: [`safe_start`](../lean/Survey/Greedy.lean)). *Start from $k$ equal bins, and add cuts by any rule that lowers the true loss each time. On every sample the result is at least as good as the $k$ bins. If $f\in H^1[0,1]$ is not uniform and $k$ has the least mean loss, the mean loss of the result is of order $n^{-2/3}$.*

**The first cuts.** Without noise, the best cut $u$ of a bin satisfies $f(u)=\frac12(m_1+m_2)$, where $m_1,m_2$ are the means of $f$ on the two sides. It nearly halves the integral of $|f'|^{2/3}$, and so gives both parts the same bias, to first order.

**Theorem 2** (**Lean**, first part [`equal_shares`](../lean/Greedy/Shares.lean), second part [`cubic_shares`](../lean/Greedy/CubicShares.lean); short: [`equal_shares`](../lean/Survey/Greedy.lean), with [the density $e^x/(e-1)$](../lean/Greedy/CubicCheck.lean) as an example. [Proof on paper](../notes/greedy-one-bin.md#1-the-greedy-tree-of-f)). *Let $f'$ be Hölder continuous with exponent $\alpha$ and not zero on a bin. In every
sub-bin of small width $h$, the best noiseless cut leaves shares $\frac12\pm O(h^\alpha)$ of $\int|f'|^{2/3}$ on its two sides. If $f\in C^4$, the error is $O(h^3)$.*

An explicit bound for every sub-bin is [`share_near_half`](../lean/Greedy/Shares.lean) (Lean). The first cut from a sample is [very close](../notes/greedy-one-bin.md#5-checks) to the noiseless one (Simulation).

## 2. The constant

| Rule | Constant | How the number is known |
|:--|--:|:--|
| Best partition for the sample | 0.22 | Simulation, [bounds](oracle-loss.md#1-the-least-loss) |
| Greedy, all cuts | 0.29 | Simulation, below |
| Greedy, best of 256, 16 or 2 random cuts | 0.311, 0.419, 0.723 | Simulation, [table](../notes/random-candidates.md#9-numbers) |
| Best bins fixed before the data | 0.8255 | Exact, $C_{\rm fix}$, [due to Kogure](oracle-loss.md#1-the-least-loss) |
| Greedy, one random cut | 1.15 | Numerical solution of an integral equation, [same note](../notes/random-candidates.md#9-numbers) |

So greedy splitting needs about 1.5 times as many observations as the best partition, and fixed bins need about 4.8 times as many as greedy splitting.
[Equal bins of the best width](oracle-loss.md#1-the-least-loss) lose more than the best fixed bins unless $f'^2/f$ is constant. For $f=\frac12+x$ they have $0.834$.

**The value 0.29** (Simulation). Three calculations agree:

* In the local model with long starts, [finite meshes](../notes/greedy-risk.md#8-numerical-estimate-not-a-bound) extrapolated to continuous cuts give 0.289 to 0.290.
* The constants for $M$ random cuts point to [0.284 to 0.301](../notes/random-candidates.md#9-numbers) as $M\to\infty$.
* Samples from one bin come close from below, with cuts at the observations only. For six densities $n^{2/3}\mathbb E L_{\rm greedy}/J$ is 0.160 to 0.294 at $n=10^3$ and 0.272 to 0.292 at $n=3\cdot10^5$ ([table](../notes/greedy-one-bin.md#5-checks)).

**Is it one number?** This is open. Long bins are cut close to the middle, again and again. So the final lengths could remember $\log_2$ of the starting length, and the constant would be a periodic function of $\log n$.

* *What is expected* (Paper, conditional, a sketch that rests on [two](../notes/greedy-risk.md) [drafts](../notes/greedy-entrance-audit.md) that have not been refereed in full). In the local model, the cost per length from a start of length $2^{j+s}$ tends to a continuous function $p(s)$ of period one as $j\to\infty$. For $f$ with finitely many regular pieces, whose noiseless cuts are unique and regular,
  $n^{2/3}\mathbb E L_{\rm greedy}$ is $\int(f|f'|)^{2/3}p$ up to $o(1)$, with a phase that depends on $x$ and $\log_2n$ ([Theorem 3](../notes/greedy-one-bin.md#3-the-formula-with-a-phase)). If $p$ is constant, all these densities share one constant. In any case the average of $n^{2/3}\mathbb E L_{\rm greedy}$ over $N\le n<8N$ with weights $\frac1n$ tends to $J\int_0^1p$ ([section 4](../notes/greedy-one-bin.md#4-is-there-one-constant)).
* *What is seen* (Simulation, [data](../notes/greedy-profile-constancy.md#3-numbers)). The first harmonic of $p$ is at most $2.9\cdot10^{-5}$ with 95 percent confidence, a ten-thousandth of the mean. This is for starts of length 1024 to 2048 on a mesh of 1024 cells per unit, and it is not a proof.
* *A warning* (**Lean**, [`midpoint_wave`](../lean/RandomCuts/Wave.lean), [proof](../notes/greedy-period.md#a-nearby-rule-with-genuine-periodicity)). Let the only allowed cut be the middle, used if it helps. In the local model this rule does have a wave: the limits of its cost per length along the lengths $16\cdot2^j$ and $21\cdot2^j$ differ by at least $0.0035$. Both are about $0.72$.

## 3. Where the loss comes from

It comes from cuts already made. Where $f$ is monotone, extra cuts cannot improve a bin at which greedy splitting has stopped. One has to move or remove an old one.

**Theorem 3** (Lean, [`stuck_of_monotone`](../lean/Greedy/StuckTheorem.lean) and [`gain_le_two_mul`](../lean/Greedy/StuckLinear.lean); short: [`stuck`](../lean/Survey/Greedy.lean), [proof on paper](../notes/greedy-refinement.md)). *Take a bin of any histogram and any sample. An observation at a cut may go to either side.*

1. *If $f$ is monotone on the bin and no single cut of it lowers the loss, then no finite set of cuts does.*
2. *If $f$ is linear on the bin, every finite set of cuts that lowers the loss gains at most twice as much as the best single cut in the set.*

*Idea.* The gain of a set of cuts is at most a weighted sum of the gains of its single cuts. For monotone $f$ the weights are not negative, and for linear $f$ they add up to less than 2.

* **Two is the best factor** (Lean, [`two_is_sharp`](../lean/Greedy/StuckFactor.lean)). For every $a<2$ there are a sample and a set of cuts for $f=\frac12+x$ that gains more than $a$ times what any single cut of $[0,1]$ gains.
* **Part 1 can fail at a peak** (Lean, [`peak_example`](../lean/Greedy/StuckPeak.lean)). There is a continuous positive density for which two observations, one anywhere in $(0,0.4)$ and one anywhere in $(0.4,0.5)$, make every single cut of $[0,1]$ harmful, while two cuts lower the loss by $\frac1{40}$.
* **Local repairs work** (Simulation, [table](../notes/greedy-refinement.md#observations-from-densities-on-the-unit-interval)). Take the finished tree at $n=10^4$ and refit the partition freely inside groups of at most 8 neighbouring bins. For four densities this wins back 86 to 92 percent of the gap to the best partition on the same grid.
  Only adding cuts wins back less than 1 percent.
* **The number of bins does not measure quality** (Simulation, [table](../notes/greedy-bins.md#a-controlled-comparison)). For $f=\frac12+x$ and $n=10^6$, stopping at bins shorter than half a natural length leaves 197 of 4900 occupied bins, and the loss is only 0.8 percent larger.

## 4. Several starts together

Cuts are close to the middle, so a start from 2 equal bins leads to nearly the same cuts as a start from 1, but a start from 3 does not. What counts is the **odd part** of the starting number: remove all factors 2. So 3, 6 and 12 belong together.

**Theorem 4** (**Lean**: the equivalence is [`reaches_best_iff`](../lean/Greedy/FewTheorem.lean), its "if" part [`greedy_starts`](../lean/Greedy/PoolAny.lean), and the last sentence [`few_starts`](../lean/Greedy/FewTheorem.lean); short: [`odd_parts`](../lean/Survey/GreedyStarts.lean). Older paper proofs, both [AI-refereed](../reviews/greedy-starts-referee.md): ["if"](../notes/greedy-many-theory.md), ["only if"](../notes/greedy-finite-gap.md).) *Let $f(x)=1+b(x-\frac12)$ with $0<b\le2$. For each $n$ take a nonempty list of starting numbers, fixed before the data, with
maximum $o(n^{1/3})$. Split greedily from each, on the same sample. Pool all the cuts, with or without the starting boundaries, and let $L_{\rm pool}$ be the least loss of a histogram with all edges among them. Then*
$$n^{2/3}\,\mathbb E[L_{\rm pool}-L_*]\to0\quad\Longleftrightarrow\quad\text{the number of different odd parts in the list tends to infinity.}$$
*If that number stays at most $K$, there is $\eta>0$, depending on $b$ and $K$, with $\Pr\bigl(n^{2/3}(L_{\rm pool}-L_*)\ge\eta\bigr)\to1$.*

* **Ties.** Lean has both directions for all choices among tied cuts at once. If $L_{\rm pool}$ is not measurable, integrable upper bounds for it take its place ([`ReachesBest`](../lean/Greedy/PoolTheorem.lean)). If it is, the statement holds as written ([`ReachesBest.selection`](../lean/Greedy/PoolTheorem.lean)).
* **One tree is not enough.** With the list $\{1\}$, the theorem says that for these $f$ greedy splitting loses a fixed share to the best partition, even after its bad cuts are deleted (Lean for $f=\frac12+x$, [`one_tree_example`](../lean/Greedy/FewCheck.lean)). The starts $1,2,4,8$ do not help ([`doubled_starts_example`](../lean/Greedy/FewCheck.lean)).
* **Idea.** Repeated halving from two starts leads to the same equal bins exactly if their odd parts agree (Lean, [`common_generation_iff`](../lean/Greedy/Starts.lean)). So with $K$ odd parts all early cuts lie near the multiples of only $K$ widths. At a positive share of the places the noise makes these cuts bad, and it also keeps later cuts away from the good places ([more](../notes/greedy-finite-gap.md#the-idea-of-the-lean-proof)).
* **The first few odd numbers go far** (Simulation, [table](../notes/greedy-many.md#paired-experiment)). For $f=\frac12+x$ and $n=10^5$ the scaled loss is $0.258$ from one bin. Pooling the starts 1 and 3 gives $0.231$, and the starts 1, 3, 5, 7 give $0.218$. The starts 1, 2, 4, 8 give only $0.234$.

**One rule for all densities, without knowing $f$** (**Lean**, [`greedy_rule`](../lean/Greedy/RuleTheorem.lean); short: [`sample_rule`](../lean/Survey/GreedyStarts.lean), with [$f=3x^2$](../lean/Greedy/RuleCheck.lean) as an example). *There is one measurable histogram of the sample whose loss exceeds $L_*$ by $o(n^{-2/3})$ in mean, for every density $f\in H^1[0,1]$.* It is built like this:

1. Fit a continuous linear spline $\hat g$ to the sample, with the number of cells chosen by cross-validation.
2. For every $m\le n$, cut $[0,1]$ into $m$ equal blocks. On each block take the least squares line of $\hat g$. Split greedily against this line from $1,3,\dots,2K-1$ equal parts of the block, where $K=\lceil(n^{1/3}/m)^{1/2}\rceil$. Pool the greedy cuts and the block ends.
3. Among all $m\le n$ and all histograms with edges in the pool of $m$, take one for which $\int(H-\hat g)^2+\frac mn$ is least, up to $\frac1n$.

On a narrow block $f$ is nearly a line, so the idea of Theorem 4 applies there, and the price $\frac1n$ per block keeps the blocks wide enough for many starts ([why the steps work](../notes/greedy-many-general.md)). Any other continuous, jointly measurable estimate with mean squared error $o(n^{-2/3})$ can replace the spline (Lean, [`reaches`](../lean/Greedy/RuleTheorem.lean)).

**Lines from the sample on each block** (Paper, [AI-refereed](../reviews/greedy-starts-referee.md), [proof](../notes/greedy-many-general.md)). The same holds if each line is fitted directly to the observations in its own block, with a block width chosen by a test on two halves of the sample.

**Plain greedy splitting with an estimate** has only been simulated ([table](../notes/greedy-bins.md#what-can-a-statistician-actually-fit)), with a linear spline chosen by cross-validation in place of $f$. For four densities and $n=10^4$ it has 0.38 to 0.48 of the mean loss of equal bins, even if the number of equal bins is chosen with $f$ known. The best fit to the same spline is better: greedy loses 10 to 17 percent more.
That best fit can be [computed directly](attainment.md#3-a-linear-time-fit), and there is a theorem for it.

## 5. Random candidate cuts

Now each bin gets $M$ fresh random cuts, uniform on the bin, and greedy splitting may use only the best of these. The cuts no longer remember the starting length, so for each $M$ there is one constant. The price is that splitting can get stuck.

**In the local model** (Lean, [`random_cuts_constant`](../lean/RandomCuts/Main.lean)). *For every $M\ge1$ the mean cost of greedy splitting on $[0,T]$, divided by $T$, converges to a constant $C_M\ge C$ as $T\to\infty$.*
The candidates of all bins are independent of the Brownian path and of each other. In a long bin the best one is nearly always the one nearest the middle. Its place has a density, so a renewal theorem gives the limit.

**Theorem 5** (status in the table). *Fix $M\ge1$. Then $n^{2/3}\mathbb E L\to C_MJ$ in the following cases.*

| Case | Start | Density | Status |
|:--|:--|:--|:--|
| 1 | Equal bins of width of order $A_nn^{-1/3}$, where $A_n\to\infty$ slowly enough, depending on $f$ and $M$ | Any in $H^1[0,1]$ | **Lean**, [`random_cuts_samples`](../lean/RandomCuts/Starting.lean), [proof on paper](../notes/random-candidates-samples.md#2-theorem-b) |
| 2, linear | One bin | Linear, not uniform | **Lean**, [`one_bin_linear`](../lean/OneBin/Main.lean), [proof on paper](../notes/random-candidates-monotone.md#7-a-shorter-proof-for-linear-densities) |
| 2 | One bin | Monotone in $H^1[0,1]$, with $\lvert f'\rvert$ bounded away from zero | Paper, AI-refereed, [proof](../notes/random-candidates-monotone.md) |
| 3 | One bin | $f\in C^2[0,1]$ with $f''\ne0$ wherever $f'=0$, and $M\ge5$. For $M\ge2$ if in addition finitely many numbers computed from $f$ do not coincide | Paper, AI-refereed, [proof](../notes/random-candidates-bumps.md) |

The repairs to the two paper proofs after the referee report were not read again. In case 1, Lean takes the loss as the limit over the rounds of splitting, and has an [example](../lean/RandomCuts/StartingCheck.lean), $f=\frac12+x$, and a version that is [uniform in the number of starting bins](../lean/RandomCuts/Starting.lean) (`random_cuts_uniform`, [details](../notes/random-candidates-samples.md#2-theorem-b)).

**When it gets stuck.** From one bin, $n^{2/3}\mathbb E L\to\infty$ in these cases:

* $M=1$ and $f$ is continuous on $[0,1]$ and neither increasing nor decreasing there (**Lean**, [`one_candidate_sticks`](../lean/Greedy/Stick.lean)). So one critical point $z\in(0,1)$ with $f''(z)\ne0$ is enough ([`critical_point_sticks`](../lean/Greedy/Stick.lean), with [the density $6x(1-x)$](../lean/Greedy/StickCheck.lean) as an example. [Section 4](../notes/random-candidates-bumps.md#4-proof-of-c-d-and-e) has the proof). $\mathbb E L$ is a lower integral there.
* Any $M$, if $f$ is continuous, $f=1$ on $[\frac14,\frac34]$, and on each outer quarter $f$ has mean 1, with $f\ne1$ somewhere (**Lean**, [`flat_middle_sticks`](../lean/Greedy/Candidates.lean), with [a density](../lean/Greedy/CandidatesCheck.lean) that satisfies this. [Proposition D](../notes/random-candidates-samples.md) has the short proof).

**Why.** In the last example, no cut in the middle half removes any bias. With probability at least $2^{-M}$ (also Lean) all candidates of the first bin fall there, and splitting stops with one bin. With all cuts, Theorem 1 applies if the outer parts split into finitely many regular pieces.
In general, a cut gains nothing at some places of a long bin. One candidate falls close enough to such a place with probability of order $n^{-1/2}$, and then the loss is of order one, against the usual $n^{-2/3}$. Two candidates are enough in the typical case, since both must fall there.

**Many candidates.** $C_M\to\int_0^1p$ as $M\to\infty$, where $p$ is the function from section 2 (Paper, AI-refereed, conditional on the same two drafts, [Theorem 3](../notes/random-candidates.md#8-proof-of-theorem-3)). So each finite $M$ has one constant even if greedy splitting with all cuts has none.

## Open

* Is $p$ constant ([section 2](#2-the-constant))? A proof needs an identity that nobody has found.
* Does greedy splitting with all cuts from one bin have the rate for every density in $H^1[0,1]$? No counterexample is known. Not covered are critical points of infinite order, and infinitely many flat stretches.
* Is there a proved upper bound for the constant below $0.8255$?
* **Does plain greedy lose the rate at a pole?** Take $f=(1-\beta)x^{-\beta}$ and cut by the largest gain with $f$ known, stopped at the best moment. A scaling argument says yes for every $\beta>\frac15$, so also where $J<\infty$ and the best bins have the rate $n^{-2/3}$ (**Conjecture**).
  Greedy leaves every bin with about the same squared bias $g$, whatever its noise. So a bin at $x$ has width about $(g/f'^2)^{1/3}$. There are about $g^{-1/3}$ bins, with total squared bias $g^{2/3}$. The first bin has width $h_0$ with $h_0^{1-2\beta}\approx g$. The noise $\frac1n\sum_I\bar f_I$ is then of order $g^{-1/3}/n$ for $\beta<\frac15$, but for $\beta>\frac15$ the bins near the pole dominate and give $h_0^{-\beta}/n$. The balance is a loss of order $n^{-2(1-2\beta)/(2-\beta)}$. For the best bins the exponent is $\frac23$ up to $\beta=\frac14$ and then $\frac{1-2\beta}{1-\beta}$, which is larger.
  In exact computations by an AI agent the exponents between $n=10^7$ and $10^8$ are $0.474$, $0.240$ and $0.122$ for $\beta=0.3$, $0.4$ and $0.45$, against $0.471$, $0.250$ and $0.129$ from the formula. Just above $\frac15$ nothing can be seen yet.

## Earlier work

This is from a [limited search](../../literature/trees-and-hindsight.md). "Not found" there does not mean new.

* **For regression the rate is known up to logarithms**, for trees that learn their cuts from the data: [Mazumder and Wang](https://arxiv.org/abs/2310.17114) for CART of chosen depth, with linear $f$ and a uniform design, and [Xu, Cai and Tan](https://arxiv.org/abs/2608.15649) at each point for Lipschitz $f$, if one stops at small gains and every cell has a cut that removes a fixed share of its variance.
  Theorem 1 has a similar condition.
* **Cuts judged by the known $f$, without a logarithm.** [Vu and Watson](https://arxiv.org/abs/2605.11841) (a preprint) judge greedy cuts by the true regression function and take the heights from the data. Over a class of functions defined by a reference forest they get the best rate (Theorem 4.1, p. 5). They fix the number of leaves in advance, as a function of $n$ and the smoothness.
  They also assume that a block of further cuts always removes a fixed share of the bias, which for one function follows from a condition like that of Theorem 1 (Proposition B.17). A result for Lipschitz functions, with a rule that stops by itself, was not found.
* **Cuts from the sample, without a logarithm.** [Devroye and Hamdan](https://arxiv.org/abs/2203.08006) halve a cell when its left half has clearly more observations. For bounded decreasing densities the mean $L^1$ error is of order $n^{-1/3}$ (Theorem 2). The cuts are at midpoints, and the test is local, not the largest drop in loss.
* **The equation $f(u)=\frac12(m_1+m_2)$** for the best single cut is in [Banerjee and McKeague (2007)](https://arxiv.org/abs/0708.1820). The density $|f'|^{2/3}$ of the best knots is classical. That greedy cuts share it equally was not found.
* **The constant 0.8255** is [Kogure's (1987)](../../literature/README.md#closest-results). The value 0.22 was not found.
* **Without noise, a greedy rule with the right order is classical.** [Birman and Solomyak (1967)](https://doi.org/10.1070/sm1967v002n03abeh002343) halve, again and again, all cells where a local measure of the variation of $f$ is near its largest value. For $f'\in L^p$ with $p>1$ the error with $N$ bins is then of order $N^{-1}$ (Theorems 2.1 and 3.1, pp. 299 and 305). They give no sharp constant. Their cuts are in the middle, and the cells are ranked by variation, not by the drop in squared error.
* **Without noise, a corrected greedy rule is near the best tree.** For halving, [Binev and DeVore (2004)](https://doi.org/10.1007/s00211-003-0493-6), Theorem 4.4, have at most 6 times the least bias with half as many cuts, at linear cost. With noise their condition fails, since a cut can [raise the loss](../../literature/trees-and-hindsight.md#binev-and-devore-nearly-best-trees).
* **Without noise, greedy splitting is known to converge.** [Nobel (1997)](https://doi.org/10.1109/18.605573) splits $\mathbb R^d$ greedily and replaces each point by the mean of its cell. The squared error tends to zero if the distribution is known and has a second moment (Theorem 2), and also if the tree is grown on data and the distribution has a density (Theorem 4).
  There is no rate and no constant. [Zhang and Luo](https://arxiv.org/abs/2502.16758) have rates for a random variable in $[0,1]$ whose range is cut greedily, every cell at each step: with $N$ cells the squared error is $O(N^{-2/3})$ if it has no atoms, and $O(N^{-r})$ for every $r<2$ if its density is continuous and positive on an interval (Theorems 18 and 22). They have no sharp constant. No noise enters, so every cut helps. His [proof](../../literature/trees-and-hindsight.md#nobel-in-detail) shows why greedy splitting cannot get stuck.

More in the notes: [starts 1 and 3 on one sample](../notes/greedy-thirds.md), [when two starts give the same fit](../notes/greedy-initialization.md),
[tests for a constant profile](../notes/greedy-amise.md), [redrawing bins](../notes/greedy-redraw.md), [many random cuts in long bins](../notes/random-candidates-memory.md), and [halving](freedom.md#3-cuts-at-a-few-fractions) and [other fixed cut fractions](../notes/split-constants.md).
