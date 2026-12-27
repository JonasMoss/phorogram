# Oracle histogram: handoff

*State of 26 December 2026, by an AI agent. It replaces the handoff of 22 December, which is in the git history. All proofs were written and checked by agents. No human has read them.*

## Read first

1. [Main theorems](main-theorems.md): the results on one page, with what they assume and where they stop.
2. [COUNT-LEAN.md](../COUNT-LEAN.md) and [INTRINSIC-LEAN.md](../INTRINSIC-LEAN.md): what is proved in Lean, under which name, and how to check it.
3. [Tree histograms](tree-histograms.md): one page on recursive partitions.

Run Lake at the root of the repository, simulations from `oracle/`, and TeX from `oracle/note/`.

## CIC handoff

Start with [the cube root information criterion](count-optimism.md).
Fit irregular histograms at each feasible count by least squares.
Perfect CIC adds the exact expected optimism for that count. Hindsight
uses the realised loss to choose among the same fits.

* **Lean.** [Two bins](count-optimism.md#two-bins-under-iid-sampling)
  covers iid data from $f(x)=1/2+x$ with minimum width $1/10$, including
  the factor four. Build from the root with `lake build HistogramAIC`.
* **Paper.** [The threshold](count-optimism.md#8-the-threshold-for-perfect-cic)
  and [exceptional clusters](fit-then-count.md#6-sparse-counts-and-exceptional-clusters)
  received two independent AI reviews. No human has read them.
  For small minimum widths $w$, the key scale is $n^2w$.
  The expected risk ratio can tend to one even when the leading
  constants vary across subsequences.
* **Next Lean step.** Prove the joint factorial moment limit for
  [two sample blocks](fit-then-count.md#the-sample-on-a-fixed-block).
  Count raw tuples there and keep one reward per location in the
  optimisation. Then connect the conditional bias derivative to the
  random stretches and the full count comparison. The three
  [simulations and saved outputs](../sim/cic/) are reproducible from source.

## State

| Subject | State |
|---|---|
| Loss, count, contents, the rule from the sample, $n^{1/3}$ bins as the threshold | Lean on $[0,1]$, $[0,\infty)$ and $\mathbb R$ ([table](three-intervals.md)) |
| Knots fixed before the data, the price of $\lambda n^{1/3}$ knots | Lean on $[0,1]$. Uneven menus and the rate for many knots: paper, refereed |
| Tame densities, any interval, poles, jumps and flat parts allowed: count and contents almost surely, normal limit, gap $m^+-m^-$ | Lean. That the usual structures are o-minimal is cited, not proved ([details](main-theorems.md#what-tame-means-and-what-lean-assumes)) |
| Where the tame theorems stop: a $C^1$ density with two normal limits, a $C^\infty$ density with a large gap | Lean: [cantor-lean.md](cantor-lean.md), [smooth-gap-lean.md](smooth-gap-lean.md) |
| Tree histograms and split fractions | Lean, constants from simulation |
| Count for every bandwidth of a kernel pilot, the function $\Phi$ | Paper, refereed: [limit-law.md](limit-law.md), [one-rule.md](one-rule.md) |
| Counts on grids | Partly Lean, partly paper: [grid-general.md](grid-general.md), [grid-pilots.md](grid-pilots.md) |
| The kernel pilot has as many bins as the oracle to first order, for $n^{1/3}\ll G\le n^{22/51-\epsilon}$ and in the normal example of the risk paper | Paper, refereed twice, last repairs not reread: [ratio-one-general.md](ratio-one-general.md) |

## Open

**Theorems**

* Two different best histograms can tie if $f$ is strictly monotone and analytic, but not for generic $f$ (the first is in Lean, the second on paper, refereed: [ties.md](ties.md)). For large $n$ and positive $C^2$ densities on $[0,1]$ all best histograms are one function (`one_histogram` in Lean), and without flat parts and with finitely many turning points the list of knots is unique too (`one_list` in Lean, proof in [unique.md](unique.md)). For every tame density that is continuous on its support, positive inside and constant on no interval $\Pr(m^+=m^-)\to1$, so for the normal, the exponential and Beta$(a,b)$ with $a,b\ge1$, not both $1$ (`oneNumber` in Lean, [unique-ends.md](unique-ends.md)). For $2x$ it is unique at every $n$ (`ramp_unique` in Lean). On paper also with jumps and zeros inside and poles $x^{-b}$, $0<b<1$, at the ends ([unique-poles.md](unique-poles.md)). Open: such poles inside, and poles of order one.
* Normal limit for every $f\in H^1[0,1]$ that is constant on no interval. The variance is then not always $vn$, see [cantor-densities.md](cantor-densities.md). It need not even have a limit after division by $n$, also for $f\in C^\infty$ ([variance-constant.md](variance-constant.md), `twoVariances`, proved in Lean). No proof and no counterexample for the normal law itself. Moving one observation can change the count from $n$ to $1$, and by order $n^{1/4}$ with positive probability for the uniform density. So Efron-Stein and other bounds by single observations fail, and any proof must use blocks. New on paper, not refereed: piecewise strictly monotone $f$ for which $|df|$ is doubling, also with $f'=0$ on a set of positive measure ([variance-one-point.md](variance-one-point.md)).
* Nothing is written on the normal limit for a rule computed from the sample.
* Useful proved intervals for $C$, $\kappa$, $c$ and $v$. All values are from simulation, and the proved bounds are wide or missing.
* The bin count on grids: the order for linear $f$ and $n^{8/9}\ll G\ll n^2$, and whether the ratio of pilot and oracle count tends to $1$ for $n^{22/51}\le G\ll n^2$ ([issue 5](https://github.com/JonasMoss/phorogram/issues/5)). Up to $n^{7/11-\epsilon}$ this needs only that the oracle's count has no jump at price zero, statement (J) of [ratio-one-general.md](ratio-one-general.md). **Parked:** [no-jump.md](wip/no-jump.md), not refereed, reduces the analogous statement for the limit problem to three unproved ones. The first, (C), is in doubt, and the step to (J) is missing.
* The constant $c_*$ of the count on grids: lattice programs give $0.93$ to $0.95$, a heuristic formula through the limit problem $0.73$ to $0.85$ ([ratio-one-general.md](ratio-one-general.md), section 8). Not explained.
* The normal example in the risk paper uses $G=\lceil4n^{5/12}\rceil$ cells per unit. The oracle has order $n^{7/20}$ bins there ([grid-law.md](grid-law.md), Proposition 4). The same holds for the kernel pilot with cross-validation ([normal-grid-count.md](normal-grid-count.md), Theorem 2), and the ratio of the two counts tends to one ([ratio-one-general.md](ratio-one-general.md), Corollary 5). Both are on paper only, refereed by agents.
* Is $\Phi(s)>\kappa s^{1/6}$ for all $s$? True in simulations, partial results in [strict-excess.md](strict-excess.md).
* How fast does $C_{\mathcal S}\to C$ in the number of fractions ([issue 11](https://github.com/JonasMoss/phorogram/issues/11))?
* A rule with the oracle's constant that is also good for $n\le10^6$ if $f$ has jumps. The rule of [bounded-variation.md](bounded-variation.md) (in Lean) is poor there. An average over dyadic trees with constants and lines is much better ([practical-first-estimate.md](practical-first-estimate.md)): within 1.7 of the best partition for a line and a truncated normal density at $n\ge10^3$, but still 4 times its loss at $10^6$ with two jumps. It has the oracle's constant for every density of bounded variation on $[0,1]$ (on paper, refereed by an agent).
* Irregular histograms without a first estimate. Dropping cuts of a cheap least squares partition with a second sample still costs a logarithm (on paper for the local model, not refereed: [drop-cuts.md](drop-cuts.md)). Few candidates give a bounded cost: dyadic trees with a fixed price per bin. In samples of size $10^4$ and $10^5$ with a smooth spike they beat the penalty of Rozenholc, Mildenberger and Gather (1.4 against 2.5 at $10^5$), with a box-shaped spike they do not. The best partition has less than a third of the loss of every rule tried there.

**Checks**

* A human reading of the *statements* in Lean. The definitions of the tame part are in [Defs](../lean/TameBins/Defs.lean), [Goals](../lean/TameBins/Goals.lean) and [Definable](../lean/TameBins/Definable.lean).
* Repairs that were never reread, on paper only: section 11 of limit-law.md, four steps in [asymmetric-kernels.md](asymmetric-kernels.md), grid-pilots.md. (Those of cantor-densities.md do not matter any more: its theorem is in Lean.)
* Lemma 1 of [ratio-one-general.md](ratio-one-general.md) (exact common knots), by a human. The whole note rests on it.
* The literature check ([issue 3](https://github.com/JonasMoss/phorogram/issues/3)). Nothing should be called new before it.

**Manuscripts** (on hold)

* The risk paper [histograms.tex](../note/histograms.tex) is updated: Theorem 2 holds for every $f\in H^1(\mathbb R)$ with a cross-validated Gaussian pilot, and Appendix B had a [second reading](../reviews/histograms-appendix-b.md). The study, Figure 1 and the bin counts use the cross-validated pilot, the one in the theorem. The Sheather-Jones pilot is gone. Left to do: the literature check, a cold reading by a referee, and its sentence on the $n^{7/20}$ bins of the pilot, which has a proof now and could say that the counts agree to first order (Corollary 5 of ratio-one-general.md).
* The count results have no current manuscript. A proposal for its contents is at the end of [main-theorems.md](main-theorems.md).

## Older plans

[tiers.md](tiers.md), [unit-interval-plan.md](unit-interval-plan.md), [general-pilots-lean.md](general-pilots-lean.md) and [handoff-parallel.md](handoff-parallel.md) are kept for the record. Where they disagree with the pages above, the pages above hold.
