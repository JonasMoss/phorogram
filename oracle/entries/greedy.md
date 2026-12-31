# Greedy splitting when the density is known

*Written by an AI agent. No human has read this. The literature check was a limited search, so nothing here is claimed to be new.*

## The answer

Suppose the density $f$ and the sample are both known. Build a histogram by splitting. Start with one bin, make the cut that lowers
the true squared error most, and go on in the two parts. Stop where no cut helps. The heights are the usual ones, computed from the counts.
Each cut is the best one now, but it is never taken back. How much is lost against the best histogram for the same sample?

* **A constant factor, not the rate.** For continuous densities with finitely many well-behaved pieces, one bin at the start is enough for the
  rate $n^{-2/3}$. This is proved in Lean.
* **The factor is about 1.3 in simulations.** The loss is about $0.29\,n^{-2/3}\int(f|f'|)^{2/3}$. The best partition has $0.22$, and the best bins fixed before
  the data have $0.83$. So greedy splitting needs about 1.5 times as many observations as the best partition. Fixed bins need about 4.8 times as many as greedy splitting.
* **The loss comes from cuts already made.** Where $f$ is monotone, no number of extra cuts can improve a bin
  at which greedy splitting has stopped. One has to move or remove an old one.
* **Trying all cuts matters.** If each bin gets only a few random candidate cuts, splitting can stop at once with one huge bin.
  Starting from many equal bins prevents this.
* **It is open whether $0.29$ is one number.** It could be a tiny wave in $\log n$. Simulations put its first harmonic below about $3\cdot10^{-5}$.

This is a benchmark, not an estimator, because it uses $f$. A tree that has to learn its cuts from the sample behaves differently. Even with perfect pruning, CART has the
rate $n^{-2/3}$ only if its leaves are forced to have width of order $n^{-1/3}$ ([fitted trees](fitted-trees.md#1-all-cuts)).

## Setting

A sample of size $n$ comes from a density $f$ on $[0,1]$. A histogram $H$ has bins $I$ and heights $N_I/(n|I|)$, where $N_I$ is the number of
observations in $I$. Its loss is $\int(H-f)^2$. Put
$$J=\int_0^1(f|f'|)^{2/3}.$$

* $L_*$ is the least loss over all partitions, chosen with $f$ and the sample known. For $f\in H^1[0,1]$, that is $\int f'^2<\infty$, $n^{2/3}\mathbb E L_*\to CJ$ (Lean, [Theorem 1 there](oracle-loss.md#1-the-least-loss)).
  The value $C\approx0.22$ is a simulation.
* $L$ is the loss of greedy splitting from the single bin $[0,1]$. Cuts can be anywhere, and an observation at a cut may go to either side.
  Splitting can go on for ever, but the loss falls at each cut. So $L$ is defined as the limit.
* The **constant** of a rule is the limit of $n^{2/3}\mathbb E L/J$, if there is one.

**The local model.** Near the final bins $f$ looks like a line and the counts look like Brownian motion $W$. Measure length in units of
$(f/(nf'^2))^{1/3}$. A bin of length $l$ then costs $\frac{l^3}{12}+\frac{(\Delta W)^2}l$, bias plus noise, where $\Delta W$ is the increment of $W$ over the bin.
The constant is the cost per unit of length from a long starting bin. For linear $f$ the formula is exact for samples too, with the centred counts in place of $W$ (Lean, [`scaled_binLoss`](../lean/Greedy/Affine.lean)).

## The rules compared

| Rule | Constant | How the number is known |
|:--|--:|:--|
| Best partition for the sample | 0.22 | Simulation, [bounds](oracle-loss.md#1-the-least-loss) |
| Greedy, all cuts | 0.29 | Simulation, [below](#2-the-constant) |
| Greedy, best of 256 random cuts | 0.311 | Simulation, [table](../notes/random-candidates.md#9-numbers) |
| Greedy, best of 16 | 0.419 | Simulation, same table |
| Greedy, best of 2 | 0.723 | Simulation, same table |
| Best bins fixed before the data | 0.8255 | Exact, $\frac32 6^{-1/3}$, [due to Kogure](../../literature/README.md#closest-results) |
| Greedy, one random cut | 1.15 | Numerical solution of an integral equation, same note |

Equal bins of the best width have $\frac32 6^{-1/3}(\int f'^2)^{1/3}$ in place of $0.8255\,J$. This is larger unless $f'^2/f$ is constant (Lean, [`equal_limit`](../lean/FixedPlaces/Main.lean), [`equal_best_iff`](../lean/FixedPlaces/Main.lean)). For $f=\frac12+x$ it is $0.834\,J$.

## 1. The rate from one bin

**Tame densities.** Call $f$ tame if it is continuous and $[0,1]$ splits into finitely many pieces, on each of which one of two things holds. Either $f$ is constant, or
$f$ is $C^1$ inside with $f'\ne0$, and at each end $e$ of the piece $|f'(x)|$ behaves like $a|x-e|^{\alpha-1}$ with some $a>0$ and $\alpha\ge1$. The two exponents at a point may differ.
Smooth densities whose critical points have finite order are tame. Corners and flat stretches are allowed.

**Theorem 1** (Lean, [`greedy_one_bin`](../lean/Greedy/RateTheorem.lean), [another proof on paper](../notes/greedy-one-bin.md#2-the-rate-from-one-bin)). *Let $f$ be tame and not uniform. Then there is a constant $C_f$ with*
$$CJ\,(1+o(1))\;\le\;n^{2/3}\,\mathbb E L\;\le\;C_f .$$

The upper bound holds for every $n\ge1$. Ties between best cuts may be broken in any way, also with the help of the sample, as long as $L$ is measurable. $C_f$ does not
depend on how. Without measurability, [`greedy_rate`](../lean/Greedy/RateTame.lean) still bounds the losses of all greedy rules at once by one function of the sample with mean at most
$C_fn^{-2/3}$. Lean does not show that a measurable choice exists. For every sample there is a greedy rule ([`Tame.exists_greedy`](../lean/Greedy/RateTheorem.lean)), and
$f=\frac12+x$ is an example ([`density_rate`](../lean/Greedy/RateTheorem.lean)).

The lower bound is the limit for $L_*$ above. No useful value of $C_f$ is known, so it is not proved that greedy splitting from one bin beats equal bins.

**Why it works.** This is the idea of the proof on paper. Compare the greedy cut with the cut $u^*$ that would be best without noise. The greedy cut is at least as good. Its gain in bias is at most that of $u^*$, so
the noise it adds is at most the noise at $u^*$. That place depends on $f$ and the bin, but not on where the noise is large. So many cuts to choose from do no harm.
A long bin is final only if the noise at $u^*$ beats a gain in bias of order one, which is very unlikely. In short bins, bias and noise are of the same size, and that gives the rate.

The proof in Lean uses less about $f$. It needs only that $f$ is Lipschitz and that in every bin one cut would remove a fixed share of the bias if there were no noise
([`rate_core`](../lean/Greedy/RateBound.lean)). As long as the bias of a bin is large against the noise at this one cut, greedy splitting lowers it by a fixed factor. The noise is summed over
levels of the bias, so the bins need not be counted.

**The first cuts.** Without noise, the best cut $u$ of a bin satisfies $f(u)=\frac12(m_1+m_2)$, where $m_1,m_2$ are the means of $f$ on the two sides. It has a simple meaning.

**Theorem 2** (**Lean**, first part [`equal_shares`](../lean/Greedy/Shares.lean), second part [`cubic_shares`](../lean/Greedy/CubicShares.lean), with [the density $e^x/(e-1)$](../lean/Greedy/CubicCheck.lean) as an example. [Proof on paper](../notes/greedy-one-bin.md#1-the-greedy-tree-of-f)). *Let $f'$ be Hölder continuous with exponent $\alpha$ and not zero on a bin. In every
sub-bin of small width $w$, the best noiseless cut leaves shares $\frac12\pm O(w^\alpha)$ of $\int|f'|^{2/3}$ on its two sides. If $f\in C^4$, the error is $O(w^3)$.*

The Lean proof gives a constant for every sub-bin, narrow or not. If $|f'(x)-f'(y)|\le K|x-y|^\alpha$ and $|f'|\ge\beta>0$ on the bin, the error is at most $9\frac K\beta w^\alpha$ ([`share_near_half`](../lean/Greedy/Shares.lean)).

Bins with equal shares have the same bias, to first order. For $f(x)=\frac12+x$ the noiseless cut of the first bin is $\frac12$. The cut from the
sample misses it by $0.009$ at $n=1000$ and by $0.0003$ at $n=300{,}000$ (medians, Simulation, [data](../notes/greedy-one-bin.md#5-checks)).

**A safe start** (Lean, [`safe_start`](../lean/Greedy/SafeStart.lean) and [`safe_rate`](../lean/Greedy/SafeRate.lean)). Every cut lowers the loss, so greedy splitting from $k$ equal bins is never worse than those $k$ bins, on any sample. Start from the best number of equal bins, and the rate is $n^{-2/3}$ for every
$f\in H^1[0,1]$ that is not uniform. The best number is the one with the least mean loss. The Lean proof covers every rule that adds a cut only when the true loss falls, whichever cut it takes.

## 2. The constant

**The value 0.29** (Simulation). Three calculations agree:

* In the local model with long starts, a [finite mesh](../notes/greedy-risk.md#8-numerical-estimate-not-a-bound) gives 0.316 when coarse and 0.294 when fine. Extrapolated to continuous cuts it is 0.289 to 0.290.
* The constants for $M$ random cuts point to [0.284 to 0.301](../notes/random-candidates.md#9-numbers) as $M\to\infty$.
* Samples from one bin come close from below, with cuts at the observations only. The table has $n^{2/3}\mathbb E L/J$, with standard errors at most $0.003$ in the first column and $0.007$ in the others ([all six densities](../notes/greedy-one-bin.md#5-checks)).

| Density | $n=10^3$ | $3\cdot10^4$ | $3\cdot10^5$ |
|:--|--:|--:|--:|
| $\frac12+x$ | 0.207 | 0.260 | 0.278 |
| $6x(1-x)$ | 0.219 | 0.265 | 0.274 |
| $1+0.7\cos(2\pi x+1)$ | 0.249 | 0.273 | 0.283 |
| 1 on $[\frac14,\frac34]$, waves outside | 0.294 | 0.297 | 0.292 |

**Is it one number?** A long bin is cut close to its middle, again and again. So the final lengths could remember $\log_2$ of the starting length for ever. The constant would then be a periodic function of $\log n$.

* *What is expected* (Paper, conditional, a sketch that rests on [two](../notes/greedy-risk.md) [drafts](../notes/greedy-entrance-audit.md) that have not been refereed in full). In the local model, the cost per length from a start of length $2^{j+s}$ tends to a continuous function $P(s)$ of period one as $j\to\infty$. For tame $f$ whose noiseless cuts are unique and regular,
  $n^{2/3}\mathbb E L$ is $\int(f|f'|)^{2/3}P$ up to $o(1)$, with a phase that depends on $x$ and $\log_2n$ ([Theorem 3](../notes/greedy-one-bin.md#3-the-formula-with-a-phase)). If $P$ is constant, all these densities share one constant.
* *What is seen* (Simulation, [data](../notes/greedy-profile-constancy.md#3-numbers)). The first harmonic of $P$ is at most $2.9\cdot10^{-5}$ with 95 percent confidence, for starts of length 1024 to 2048 on a mesh of 1024 cells per unit. That is a ten-thousandth of the mean, but it does not prove that $P$ is constant.
* *A warning* (**Lean**, [`midpoint_wave`](../lean/RandomCuts/Wave.lean), [proof](../notes/greedy-period.md#a-nearby-rule-with-genuine-periodicity)). Let the only allowed cut be the middle, used if it helps. In the local model this rule does have a wave. Its cost per length tends to at least $0.72379$ along the lengths $16\cdot2^j$ and to at most $0.7203$ along $21\cdot2^j$, and these limits differ by at least $0.0035$. No human has read this.

**Averages converge** (Paper, conditional on the same drafts, [section 4](../notes/greedy-one-bin.md#4-is-there-one-constant)). The average of $n^{2/3}\mathbb E L$ over $N\le n<8N$ with weights $\frac1n$ tends to $J\int_0^1P$.

## 3. Where the loss comes from

**Theorem 3** (Lean, [`stuck_of_monotone`](../lean/Greedy/StuckTheorem.lean) and [`gain_le_two_mul`](../lean/Greedy/StuckLinear.lean), [proof on paper](../notes/greedy-refinement.md)). *Take a bin of any histogram and any sample. An observation at a cut may go to either side.*

1. *If $f$ is monotone on the bin and no single cut of it lowers the loss, then no finite set of cuts does.*
2. *If $f$ is linear on the bin, every finite set of cuts gains at most twice as much as the best single cut.*

In part 2 the best single cut can be taken from the set itself. The gain of a set of cuts is the energy of a path made from $f$ minus the energy of a path made from the errors of the counts.
Compared edge by edge, it is at most a weighted sum of the gains of the single cuts. For monotone $f$ the weights are not negative, and for linear $f$ they add up to less than 2.

* **Two is the best factor** (Lean, [`two_is_sharp`](../lean/Greedy/StuckFactor.lean)). For every $C<2$ there are a sample and a set of cuts for $f=\frac12+x$ that gains more than $C$ times what any single cut of $[0,1]$ gains.
* **Part 1 can fail at a peak** (Lean, [`peak_example`](../lean/Greedy/StuckPeak.lean)). There is a continuous positive density for which two observations, one anywhere in $(0,0.4)$ and one anywhere in $(0.4,0.5)$, make every single cut of $[0,1]$ harmful, while two cuts lower the loss by $\frac1{40}$.

**Bins do not measure quality** (Simulation, [table](../notes/greedy-bins.md#a-controlled-comparison)). For $f=\frac12+x$ and $n=10^6$, full greedy splitting has 4900 occupied bins. If one stops at bins shorter than half
a unit of the local model, there are 197, and the loss is only 0.8 percent larger.

**Local repairs work** (Simulation, [table](../notes/greedy-refinement.md#observations-from-densities-on-the-unit-interval)). Take the finished tree at $n=10^4$ and refit the partition freely inside groups of at most 8 neighbouring bins. For four densities this wins back 86 to 92 percent of the gap to the best partition on the same grid.
Only adding cuts wins back less than 1 percent.

## 4. Several starts together

Cuts are close to the middle, so starting from 2 equal bins leads to nearly the same cuts as starting from 1. Starting from 3 does not. What counts is the **odd part** of the starting number: remove all factors 2. So 3, 6 and 12 belong together.

**Theorem 4** (**Lean**: the equivalence is [`reaches_best_iff`](../lean/Greedy/FewTheorem.lean), its "if" part [`greedy_starts`](../lean/Greedy/PoolAny.lean), and the last sentence [`few_starts`](../lean/Greedy/FewTheorem.lean). Older paper proofs, both [AI-refereed](../reviews/greedy-starts-referee.md): ["if"](../notes/greedy-many-theory.md), ["only if"](../notes/greedy-finite-gap.md).) *Let $f(x)=1+b(x-\frac12)$ with $0<b\le2$. For each $n$ take a nonempty list of starting numbers, fixed before the data, with
maximum $o(n^{1/3})$. Split greedily from each, on the same sample. Pool all the cuts, with or without the starting boundaries, and let $L_{\rm pool}$ be the least loss of a histogram with all edges among them. Then*
$$n^{2/3}\,\mathbb E[L_{\rm pool}-L_*]\to0\quad\Longleftrightarrow\quad\text{the number of different odd parts in the list tends to infinity.}$$
*If that number stays at most $K$, there is $\delta>0$, depending on $b$ and $K$, with $\Pr\bigl(n^{2/3}(L_{\rm pool}-L_*)\ge\delta\bigr)\to1$.*

* **One tree is not enough.** With the list $\{1\}$, the theorem says that for these $f$ greedy splitting loses a fixed share to the best partition, even after its bad cuts are deleted (Lean for $f=\frac12+x$, [`one_tree_example`](../lean/Greedy/FewCheck.lean)). The starts $1,2,4,8$ do not help ([`doubled_starts_example`](../lean/Greedy/FewCheck.lean)).
* **Why.** Repeated halving from starts with equal odd part leads to the same equal bins. So with $K$ odd parts there is one bin width $g$ of order $n^{-1/3}$ for each, and all early cuts lie near multiples of these $K$ widths. At a positive share of the places the noise is low near these multiples and high in between.
  A greedy cut in a bin is only worth making if the noise there differs from the chord by less than about $\frac b2$ times the product of its distances to the two ends. This keeps all later cuts out of the high parts too. So the pool has only few cuts at such a place. New cuts at high points in between lower the loss by a fixed multiple of $1/n$. There are of order $n^{1/3}$ such places.
* **The first few odd numbers go far** (Simulation, [table](../notes/greedy-many.md#paired-experiment)). For $f=\frac12+x$ and $n=10^5$ the scaled loss is $0.258$ from one bin. Pooling the starts 1 and 3 gives $0.231$, and the starts 1, 3, 5, 7 give $0.218$. The starts 1, 2, 4, 8 give only $0.234$.
* **Other densities, one rule that does not know $f$** (**Lean**, [`greedy_rule`](../lean/Greedy/RuleTheorem.lean), with [$f=3x^2$](../lean/Greedy/RuleCheck.lean) as an example). There is one measurable histogram $H$ of the sample whose loss exceeds $L_*$ by $o(n^{-2/3})$ in mean, for every density $f\in H^1[0,1]$. It is built like this.
  1. Fit a continuous linear spline $\hat g$ to the sample, with the number of cells chosen by cross-validation.
  2. For every $M\le n$, cut $[0,1]$ into $M$ equal blocks. On each block take the least squares line of $\hat g$. Split greedily against this line from $1,3,\dots,2K-1$ equal parts of the block, where $K=\lceil(n^{1/3}/M)^{1/2}\rceil$. Pool the greedy cuts and the block ends.
  3. Among all $M\le n$ and all histograms with edges in the pool of $M$, take one for which $\int(H-\hat g)^2+\frac Mn$ is least, up to $\frac1n$.

  The rule does not test for a width. The price $\frac1n$ per block does the work: it makes the chosen number of blocks $o(n^{1/3})$ in mean, and $K\to\infty$ in probability.
* **Why no test is needed.** Take a fixed $M$ with wide blocks, that is $n^{1/3}/M$ near a large constant. For large $n$ the best histogram on its pool loses at most $\varepsilon n^{-2/3}$, where $\varepsilon$ is small if the constant is large. Its price is $\frac Mn$, also small against $n^{-2/3}$. The choice in step 3 is at least as good, for the loss against $\hat g$ plus the price. And $\hat g$ is so close to $f$ that this carries over to $f$. How large $n$ must be depends on $f$, but the rule need not know it.
* **Lines from the sample on each block** (Paper, [AI-refereed](../reviews/greedy-starts-referee.md), [proof](../notes/greedy-many-general.md)). The same holds if each line is fitted directly to the observations in its own block, with a block width chosen by a test on two halves of the sample.

**What Lean has.** The arithmetic is unconditional. Two starts share a generation under repeated halving exactly if their odd parts agree (Lean, [`common_generation_iff`](../lean/Greedy/Starts.lean)). Theorem 4 needs only $0<b\le2$ and lists of positive starts with maximum $o(n^{1/3})$. The trees, the pool and the best histogram on the pool are built from the sample ([`pool`](../lean/Greedy/Pool.lean), [`poolLoss`](../lean/Greedy/Pool.lean)). In [`reaches_best_iff`](../lean/Greedy/FewTheorem.lean) the left side of the equivalence is [`ReachesBest`](../lean/Greedy/PoolTheorem.lean):

* There are integrable $U_n$ with $n^{2/3}\,\mathbb E\,U_n\to C_*\int_0^1(bf)^{2/3}$ and $n^{2/3}\,\mathbb E[U_n-L_*]\to0$, where $C_*$ is the best constant. For almost every sample $L_*\le L_{\rm pool}\le U_n$, for all greedy rules at the same time and for every pool that contains their cuts, so also with the starting boundaries.
* Any best cut may be taken when there are several, with another rule for each start and each sample. Such a choice need not be measurable, which is why the statement uses $U_n$. If $L_{\rm pool}$ is measurable, it has both limits itself ([`ReachesBest.selection`](../lean/Greedy/PoolTheorem.lean)).
* The last sentence of the theorem is stronger in Lean ([`few_starts`](../lean/Greedy/FewTheorem.lean)). The bound $L_{\rm pool}\ge L_*+\delta n^{-2/3}$ holds outside an event of small probability for all greedy rules at once, and for every set of knots among their cuts and the starting boundaries. The starts need only be at most $\rho n^{1/3}$, where $\rho>0$ depends on $b$ and $K$. The event may depend on the list.
* Examples for the "if" part are $f=\frac12+x$ with the starts $1,3,\dots,2\lfloor\log_2n\rfloor-1$ and with $3,5,\dots,2\lfloor\log_2n\rfloor+1$ ([`greedy_starts_example`](../lean/Greedy/PoolExample.lean), [`greedy_starts_without_one`](../lean/Greedy/PoolExample.lean)).

For other densities, Lean says this:

* [`greedy_rule`](../lean/Greedy/RuleTheorem.lean) needs only that $f$ is a density in $H^1[0,1]$. The spline, the number of blocks $M$ and the histogram $H$ come first, and then the claim holds for all $f$. The description of $H$ is [`IsGreedyFit`](../lean/Greedy/RuleBound.lean), and the claim is [`Reaches`](../lean/Greedy/RuleTheorem.lean): $n^{2/3}\,\mathbb E[\int(H-f)^2-L_*]\to0$, $n^{2/3}\,\mathbb E\int(H-f)^2\to C_*\int_0^1(f|f'|)^{2/3}$, $n^{-1/3}\,\mathbb EM\to0$, and $\Pr(K\le k)\to0$ for every $k$.
* Here the greedy rule itself is measurable. Of all best cuts of a bin it takes one that depends measurably on the sample, the line and the two ends of the bin ([`exists_step`](../lean/Greedy/RuleStep.lean)).
* Other ways to break ties do no harm. One integrable $U_n$ with $n^{2/3}\,\mathbb E[U_n-L_*]\le\varepsilon$ bounds the loss for all histograms that fit the description ([`fit_bound`](../lean/Greedy/RuleBound.lean)).
* The spline can be replaced by any continuous, jointly measurable estimate with mean squared error $o(n^{-2/3})$ ([`reaches`](../lean/Greedy/RuleTheorem.lean)).
* The proof rests on [`local_lines_uniform`](../lean/Greedy/BlockTheorem.lean), which allows any measurable lines in $M$ equal blocks. For every $\varepsilon>0$ there are $A_0$ and $K_0$, for every $A_1$ there is $\eta>0$, and from some $n$ on the following holds. Let the list contain 1 and have at least $K_0$ odd parts. Let the block width times $n^{1/3}$ be at least $A_0j$ for every start $j$, and at most $A_1$. Let the lines have mean squared error at most $\eta n^{-2/3}$. Then $L_*\le L_{\rm pool}\le U$ for almost every sample, for all greedy rules and all pools that contain their cuts and the block ends, with $n^{2/3}\,\mathbb E[U-L_*]\le\varepsilon$.

No human has read this. The versions for a fitted line ([`sharp_fitted`](../lean/Greedy/Fitted.lean), [`sharp_histogram`](../lean/Greedy/Histogram.lean)) are **Lean, conditional**: trees with the properties they assume have not been constructed in Lean.

## 5. Random candidate cuts

Now each bin gets $M$ fresh random cuts, uniform on the bin, and greedy splitting may use only the best of these. The cuts no longer remember the starting length, so for each $M$ there is one constant. The price is that splitting can get stuck.

**In the local model** (Lean, [`random_cuts_constant`](../lean/RandomCuts/Main.lean)). *For every $M\ge1$ the mean cost of greedy splitting on $[0,l]$, divided by $l$, converges to a constant $C_M\ge C$ as $l\to\infty$.*
The path is a Brownian motion, and the candidates of all bins are independent of it and of each other. In a long bin the best candidate is nearly always the one nearest the middle, whatever the noise. Its place has a density, so a renewal theorem gives the limit.

The next theorem carries the constant over to samples.

**Theorem 5** (case 1 **Lean**, [`random_cuts_samples`](../lean/RandomCuts/Starting.lean); case 2 for linear densities **Lean**, [`one_bin_linear`](../lean/OneBin/Main.lean); the rest of case 2 and case 3 Paper, AI-refereed, the repairs were not read again). *Fix $M\ge1$. There is a universal constant $C_M$ such that $n^{2/3}\mathbb E L\to C_MJ$ in the following cases. It is the constant of the local model above.*

1. *Greedy splitting starts from equal bins of width of order $A_nn^{-1/3}$, where $A_n\to\infty$ slowly enough, depending on $f$. Here $f$ is any density in $H^1[0,1]$ ([Theorem B](../notes/random-candidates-samples.md#2-theorem-b)).*
2. *It starts from one bin, $f\in H^1[0,1]$ is monotone, and $|f'|$ is bounded away from zero ([Theorem E](../notes/random-candidates-monotone.md)).*
3. *It starts from one bin, $f\in C^2[0,1]$, $f''\ne0$ wherever $f'=0$, and $M\ge5$. For $M\ge2$ this holds if in addition finitely many numbers computed from $f$ do not coincide ([Theorem F](../notes/random-candidates-bumps.md)).*

In Lean case 1 starts from $k_n$ equal bins. There is a sequence $a_n\to\infty$, depending on $f$ and $M$, such that the limit holds whenever $n^{1/3}/k_n\to\infty$ and $n^{1/3}/k_n\le a_n$ from some $n$ on. [`random_cuts_uniform`](../lean/RandomCuts/Starting.lean) is the version that is uniform in $k$. The loss there is the limit over the rounds of splitting. An example is [$f=\frac12+x$](../lean/RandomCuts/StartingCheck.lean). No human has read this.

In Lean case 2 is proved if $f=\alpha+\beta x$ on $[0,1]$ with $\beta\ne0$, for every $M\ge1$. The example is $f=\frac12+x$. The [proof](../notes/random-candidates-monotone.md#7-a-shorter-proof-for-linear-densities) is much shorter than the one on paper: a bound for windows of width of order $n^{-1/3}$ is carried up to the whole interval, one forced cut at a time. No human has read this.

**When it gets stuck.** From one bin, $n^{2/3}\mathbb E L\to\infty$ in these cases:

* $M=1$ and $f$ is continuous on $[0,1]$ and neither increasing nor decreasing there (**Lean**, [`one_candidate_sticks`](../lean/Greedy/Stick.lean)). So one critical point $z\in(0,1)$ with $f''(z)\ne0$ is enough ([`critical_point_sticks`](../lean/Greedy/Stick.lean), with [the density $6x(1-x)$](../lean/Greedy/StickCheck.lean) as an example. [Section 4](../notes/random-candidates-bumps.md#4-proof-of-c-d-and-e) has the proof). $\mathbb E L$ is a lower integral there.
* Any $M$, if $f$ is continuous, $f=1$ on $[\frac14,\frac34]$, and on each outer quarter $f$ has mean 1, with $f\ne1$ somewhere (**Lean**, [`flat_middle_sticks`](../lean/Greedy/Candidates.lean), with [a density](../lean/Greedy/CandidatesCheck.lean) that satisfies this. [Proposition D](../notes/random-candidates-samples.md) has the short proof). The Lean theorem also gives the probability $2^{-M}$ below.

**Why.** In the last example, no cut in the middle half removes any bias. With probability $2^{-M}$ all candidates of the first bin fall there, and splitting stops with one bin. With all cuts, Theorem 1 applies if the outer parts are tame.
In general, a long bin has some places where a cut gains nothing. One candidate falls close enough to such a place with probability of order $n^{-1/2}$. The loss is then of order one, against the usual $n^{-2/3}$. So one candidate is too few. Two are enough in the typical case, since both must fall there.

**Many candidates.** $C_M\to\int_0^1P$ as $M\to\infty$, where $P$ is the function from section 2 (Paper, AI-refereed, conditional on the same two drafts, [Theorem 3](../notes/random-candidates.md#8-proof-of-theorem-3)). So each finite $M$ has one constant even if greedy splitting with all cuts has none.

## 6. Using an estimate of the density

In practice an estimate takes the place of $f$. With many starts in blocks there is a [theorem](#4-several-starts-together). For plain greedy splitting there is only a simulation ([table](../notes/greedy-bins.md#what-can-a-statistician-actually-fit)), with a linear spline
chosen by cross-validation. For four densities and $n=10^4$, greedy splitting against the spline has 0.38 to 0.48 of the mean loss of equal bins, even if the number of equal bins is chosen with $f$ known. The best fit to the same spline is better: greedy loses 11 to 17 percent more.
That best fit can be [computed directly](attainment.md#3-a-linear-time-fit), and there is a theorem for it.

## Open

* Is $P$ constant? A proof needs an identity that nobody has found.
* Does greedy splitting with all cuts from one bin have the rate for every density in $H^1[0,1]$? No counterexample is known. Not covered are critical points of infinite order, and infinitely many flat stretches.
* Is there a proved upper bound for the constant below $0.8255$?
* For random candidates Lean has the constant in the local model, the limit for samples from many equal bins, and the two cases of getting stuck above. It also has the limit from one bin for linear densities. The rest of case 2 of Theorem 5 and case 3 are not in Lean.

## Earlier work

This is from a [limited search](../../literature/trees-and-hindsight.md). "Not found" there does not mean new.

* **The rate is known up to logarithms for regression.** [Mazumder and Wang](https://arxiv.org/abs/2310.17114) have it for CART of chosen depth, with linear $f$ and a uniform design. [Xu, Cai and Tan](https://arxiv.org/abs/2608.15649) have
  the matching pointwise rate for Lipschitz $f$, if one stops at small gains and every cell has a cut that removes a fixed share of its variance. Those trees learn their cuts from the data. A version where the cuts are judged by the known $f$ was not found.
* **The equation $f(u)=\frac12(m_1+m_2)$** for the best single cut is in [Banerjee and McKeague (2007)](https://arxiv.org/abs/0708.1820). The density $|f'|^{2/3}$ of the best knots is classical. That greedy cuts share it equally was not found.
* **The constant 0.8255** is [Kogure's (1987)](../../literature/README.md#closest-results). The value 0.22 was not found.
* **Without noise, greedy splitting is known to converge.** [Nobel (1997)](https://doi.org/10.1109/18.605573) splits $\mathbb R^d$ greedily and replaces each point by the mean of its cell. So the function he approximates is $x$ itself, not a density. The squared error tends to zero if the distribution is known
  and has a second moment (Theorem 2, p. 12 of the author's manuscript), and also if the tree is grown on data and the distribution has a density (Theorem 4, p. 13). There is no rate and no constant. No noise enters, so every cut helps. His [proof](../../literature/trees-and-hindsight.md#nobel-in-detail) shows why greedy splitting cannot get stuck.

More in the notes: [starts 1 and 3 on one sample](../notes/greedy-thirds.md), [when two starts give the same fit](../notes/greedy-initialization.md),
[tests for a constant profile](../notes/greedy-amise.md), [redrawing bins](../notes/greedy-redraw.md), [many random cuts in long bins](../notes/random-candidates-memory.md), and [halving](freedom.md#3-cuts-at-a-few-fractions) and [other fixed cut fractions](../notes/split-constants.md).
