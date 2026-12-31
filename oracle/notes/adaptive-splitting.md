# Adaptive splitting: what we know

*An overview by an AI agent. Everything is by AI agents, and no human has checked it. The tables say what each statement rests on: "Lean" is a machine-checked proof, "refereed" means that another AI agent checked a paper proof, "draft" means that nobody did, and "simulation" means that there is no proof.*

## The short version

A histogram is built by splitting: start with one bin, cut it or stop, and go on in the parts. How close does this come to the best histogram that one could draw for the same sample?

1. **At the right scale all good procedures have the same form of loss,** $C\,n^{-2/3}\int(f|f'|)^{2/3}$. Only the constant $C$ depends on the procedure. The best possible is $C\approx0.22$.
2. **If $f$ is known, greedy splitting is nearly good enough.** Its constant is about 0.29. Its one weakness is that it can stop too early, in a large bin where no single cut helps.
3. **If only the data are known, the natural greedy tree is the taut string,** at least between the peaks and dips. Cut where the data are furthest below the chord, until nothing is below. The string was first written as a splitting rule by [Cho and Fryzlewicz](split-literature-trees.md#f-what-the-methods-do). The constant is 0.664, three times the best.
4. **The factor three cannot be won back by more cuts.** Where $f$ is monotone, no cut inside a bin of the string lowers the loss, even with knowledge of $f$. The string cuts where the noise is extreme. The best cuts are where the noise has nearly the same level.
   **Growing a large tree and pruning it, as in CART, does not help either.** If the cuts are chosen by the largest gain, even the best pruning, with $f$ known, has 0.85 to 1.3 in simulations. That is worse than equal bins. There is one reason for both sides: with known $f$ a greedy cut maximizes $a-Z^2$, signal minus noise, and avoids noise. From the data it maximizes $(\sqrt a-Z)^2$ and looks for noise. With more possible cuts the first loss stays bounded and the second tends to infinity, whatever the pruning ([note](cart.md)).
5. **The data do contain what is needed.** Average the slope of the string over $k$ of its own bins, forget its cuts, and fit the best histogram to the result. For a slowly growing $k$ this has the best constant, 0.22. A rule of this kind with an explicit $k$ is verified in [Lean](../lean/StringSlope.lean).
6. **So finding the cuts is not the hard part. Knowing the slope of $f$ is,** and that takes an average over many bins. For the samples we tried, a kernel estimate does this averaging as well or better than the string alone in nearly all cases.

| Procedure | sees | $C$ |
|:--|:--|--:|
| best partition | $f$ | 0.220 |
| greedy, all cuts | $f$ | about 0.29 |
| string averaged over $k$ bins, then best fit | data | 0.220 in the limit |
| taut string | data | 0.664 |
| equal bins of the best width | the width | 0.825 |
| tree by the largest gain, 4 candidates, best pruning | data to cut, $f$ to prune | 0.87 |
| the same tree, stopped or pruned by a fixed price | data | 1.5 to 1.6 |

![The taut string as a greedy tree](adaptive-splitting-tree.png)

![The cuts of the string and the best cuts](adaptive-splitting-cuts.png)

*Simulated sample, $n=60$, $f(x)=2x$. Code: [pictures](../sim/stringpilot/pictures).*

## Why there is one formula

At the scale $n^{-1/3}$ of the bins, $f$ is a line and the noise is Brownian motion. In that local model a bin of length $l$ costs $l^3/12$ for being flat plus its noise, squared and divided by $l$. So the density enters only through the integral, and $C$ can be computed once.

$C$ need not be a constant. A tree that always cuts at the same fraction can remember its scale, and then $C$ is a periodic function of $\log n$. For halving it cycles. For a fixed fraction $p$ it does not if $\log p/\log(1-p)$ is irrational.

## When $f$ is known

Three things describe a procedure. The *menu*: all cuts, a fixed fraction, or $M$ random candidates. The *choice*: *greedy* takes the cut that helps most now and stops when none helps, and the *best tree* looks at all trees from the menu. The *start*: one bin, or many equal bins. "One bin" and "many equal bins" below are starts.

| Procedure | $C$ (numerical) |
|:--|--:|
| greedy, 256 candidates | 0.311 |
| greedy, 16 candidates | 0.419 |
| greedy, 4 candidates | 0.583 |
| greedy, 2 candidates | 0.723 |
| best tree, 1 candidate | 0.898 |
| greedy, 1 candidate | 1.149 |

With one candidate, the best tree that does not look at the noise has 1.022, and greedy splitting that does not look at it has 1.275.

| Statement | Rests on |
|:--|:--|
| **Best tree, finite menu.** The limit holds for every $f\in H^1$, with a constant or a cycle in $\log n$ given by the menu ([note](split-patterns.md)). | Lean (in the mean) |
| **Best tree, $M$ random candidates.** One constant for every $f\in H^1$ and every $M$ ([note](random-candidates-samples.md)). | refereed |
| **Greedy, $M$ candidates, many equal bins at the start.** One constant for every $f\in H^1$ ([note](random-candidates-samples.md)). | refereed |
| **Greedy, one bin, monotone $f$** with slope bounded away from zero. The same constant, for every $M$ ([note](random-candidates-monotone.md)). | refereed |
| **Greedy, one bin, $f$ with bumps.** $M=1$ fails. $M\ge2$ works for typical smooth densities, $M\ge5$ for all smooth densities whose critical points are nondegenerate ([note](random-candidates-bumps.md)). | refereed |
| **Greedy, one bin, flat stretches.** Can fail for every $M$ ([note](random-candidates-samples.md)). | refereed |
| **Many candidates.** As $M\to\infty$ the greedy constant tends to the average over the possible cycle of plain greedy splitting ([note](random-candidates.md)). | refereed, given two drafts |
| **Memory.** For $M$ candidates the scale is forgotten if $M\ll\sqrt{\log l}$, where $l$ is the starting length in natural units. If $M\gg\sqrt{\log l}$, greedy splitting has the cycle of plain greedy splitting, which may be trivial. For a tested middle rule the scale is then really remembered ([note](random-candidates-memory.md)). | refereed |
| **Plain greedy, linear $f$, one bin.** The rate is $n^{-2/3}$, and the constant is a continuous function of $\log_2 n$ modulo a period, perhaps constant ([note](greedy-risk.md)). | draft |
| **Plain greedy, one bin, other densities: the rate.** With all cuts, one bin is enough for $n^{-2/3}$ for tame $f$: continuous, not uniform, with finitely many monotone or flat pieces and power-like peaks and dips. It does not get stuck, where $M$ random candidates can ([entry](../entries/greedy.md#1-the-rate-from-one-bin)). | Lean |
| **The same: the constant.** The first cuts follow the greedy tree of $f$ itself, and each of its cuts nearly halves $\int\lvert f'\rvert^{2/3}$. The loss is $n^{-2/3}\int(f\lvert f'\rvert)^{2/3}P$, where the phase of $P$ depends on $x$. If $P$ is constant, there is one constant for all these densities ([note](greedy-one-bin.md)). | draft, given two drafts |
| **Many greedy trees.** The best histogram from the pooled cuts of a slowly growing number of greedy starts has the best constant 0.220 ([note](greedy-many-general.md)). It needs no knowledge of $f$. | Lean, [`greedy_rule`](../lean/Greedy/RuleTheorem.lean) |
| **How much the noise is worth.** For one fixed fraction the first $r$ units of information about the sample lower the loss by order $r^{2/3}$, for a menu with mirror images by order $r^{1/2}$ ([note](menu-rate.md)). | refereed, first part in Lean |

* **Greedy splitting fails when every candidate removes almost no bias.** It then stops with a huge bin. Two candidates are enough to make this harmless for typical densities. Many starting bins make it harmless for all.
* **Randomness in the cuts makes the theory simple.** The tree forgets its first cuts and its scale. Without it both questions are hard. In simulations of plain greedy splitting the first harmonic of a possible cycle is at most about $3\cdot10^{-5}$ ([note](greedy-profile-constancy.md)).

## When only the data are known

Two natural trees see only the counts. Both use the height of the empirical distribution function above or below its chord over the bin.

* *Test each cut* and stop when the best candidate is not significant.
* *Cut at the lowest point* and stop when nothing is below the chord. This is the string.

In the local model, testing is worse: the best values found are about 1.2 to 1.7 for a midpoint or a few candidates, and 2.1 for one random candidate ([note](raw-trees.md)).

| Statement | Rests on |
|:--|:--|
| **The string is a greedy tree** on a stretch where it turns one way. Any threshold for stopping only prunes it ([note](raw-trees.md)). | Lean: [`string_tree`](../lean/StringTree/String.lean) |
| **The string has $C\approx0.664$** for every piecewise monotone $f\in H^1$ ([note](taut-string-limit.md)). | Lean, the number is numerical |
| **No extra cut helps** where $f$ is monotone and the string has the same direction ([note](raw-trees.md)). At peaks and dips it can. | Lean: [`string_no_cut`](../lean/StringTree/Refit.lean). Peaks and dips: exact search |
| **Trees by the largest gain (CART) fail, whatever the pruning.** With more and more possible cuts their cost tends to infinity, while greedy splitting with known $f$ stays bounded. Even a little choice around the middle hurts them and helps greedy splitting ([note](cart.md)). | refereed. The size of the loss for ordinary trees: simulation |
| **A perfect search with a perfect number of bins does not help.** Take the best least squares partition for each number of bins, and let an oracle choose the number. In the local model with bins of length at least $\delta$ the cost is $\sim0.437(\log\frac1\delta)^{2/3}$ as $\delta\to0$ ([note](least-squares-count.md)). If the oracle may also drop single cuts, the cost is $o((\log\frac1\delta)^{2/3})$. | Lean: [`best_count`](../lean/BestCount/Main.lean), and for dropped cuts [`drop_cuts`](../lean/DropCuts/Main.lean) |
| **The critical price per bin is $\Lambda=2\log\frac1\delta$.** In the local model the loss is that of the oracle for the count just above it, and three times as large at it and just below it. The penalty of Rozenholc, Mildenberger and Gather is at this price to first order (heuristic), BIC at $\frac34$ of it ([note](price-per-bin.md)). For samples with a least width between $\log n/n$ and $n^{-1/3}$ the factor three is in Lean ([entry](../entries/width-and-price.md)). | local model: on paper, refereed, and simulation. Samples: Lean |
| **The string slope rule.** Average over $2k+1$ bins with $k\approx n^{1/6}$ to get the slope, then place new cuts. The best constant for every density in $H^1[0,1]$ ([note](string-slope.md)). | Lean |
| **Averages over $k$ bins, local model.** The loss tends to that of the best partition as $k\to\infty$ ([note](string-pilot.md)). | refereed, then repaired |
| **Averages over $k$ bins, samples.** The best constant, for piecewise monotone $f\in H^1$ without flat stretches and some slowly growing $k$ ([note](string-pilot-samples.md)). | refereed, then repaired |
| **Smoothing the string** with a kernel is about the same as smoothing the data ([note](string-pilot.md)). | simulation, heuristic |
| **Choosing $k$ from the data.** A leave-one-out shortcut is within about 0.015 of the best fixed $k$ in nine cases ([note](string-pilot-k.md)). | simulation |

What this looks like for real sample sizes, at $n=10^5$:

| | one peak | two peaks | uneven peaks |
|:--|--:|--:|--:|
| taut string, tube $n^{-1/2}$ | 0.76 | 0.88 | 0.83 |
| average over $k$ bins, $k$ by the shortcut, tube $\frac12n^{-1/2}$ | 0.34 | 0.38 | 0.40 |
| string slope rule | 0.35 | 0.38 | 0.42 |
| mean of the string slope and a cosine slope | 0.32 | 0.33 | 0.36 |
| kernel estimate, then best fit | 0.31 | 0.33 | 0.37 |
| best partition on the grid | 0.27 | 0.28 | 0.30 |

* **An accurate density estimate is not the same as a good pilot.** Near peaks and dips a pilot can be far off without harm to the histogram. It has to be right where $f$ is sloping ([note](string-pilot-k.md)).
* **Fitting again does not help.** A histogram used as its own next pilot mostly confirms itself ([note](string-pilot.md)).

## Open

Tracked in the issues on [penalties and the number of bins](https://github.com/JonasMoss/phorogram/issues/12), [adaptive splitting](https://github.com/JonasMoss/phorogram/issues/13) and [forests](https://github.com/JonasMoss/phorogram/issues/14).

* Trees by the largest gain: for one middle-half cut in each block of twice the optimal width, [even perfect pruning loses to equal bins](cart-blocks.md) (Lean, also for samples). This extends to [arbitrary depth inside each Brownian block](cart-two.md) (Lean, conditional on three numerical bounds). Growth from a single long root in the middle half or with an ordinary number of candidates remains open.
* Is the constant of plain greedy splitting really constant? The first harmonic of a possible cycle is at most about $3\cdot10^{-5}$ in simulations. Rules that mix best and middle cuts below some fixed length do have a cycle, except perhaps for finitely many mixtures ([note](greedy-profile-constancy.md)). This is now the question for curved densities too.
* $M$ growing with $n$, for samples, and the conditions that $M=2,3,4$ need for densities with bumps.
* Why does the shortcut for $k$ work, and does its $k$ tend to infinity?
* A way to average that uses only the string and is as good as a kernel at $n\le10^5$. The width of the tube matters more than the choice of $k$ ([note](string-pilot-k.md)).
* Flat stretches, for averages over bins of the string.
