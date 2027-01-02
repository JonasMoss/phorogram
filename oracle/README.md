# Histogram oracles before and after sampling

A histogram can choose its bins before or after it sees the data. How much does seeing the data gain, how many bins does
it take, and which rules get the gain without knowing the density? Written by AI agents. No human has read the proofs.

## Entries

Each entry covers one topic and can be read alone.

| Entry | In one sentence |
|:--|:--|
| [The best partition for the sample](entries/oracle-loss.md) | What hindsight gains, and how many bins or allowed edges it takes |
| [What the best partition looks like](entries/best-partition.md) | The number of its bins, what is in them, how random this is, and what a grid changes |
| [How rough may the density be?](entries/roughness.md) | The class of densities for which the limit holds, with bounded variation and $H^1$ as steps on one scale |
| [Matching the oracle from the sample](entries/attainment.md) | When a fit to an estimate of the density has the oracle's risk, and why the number of bins can still differ |
| [How much freedom does hindsight need?](entries/freedom.md) | Limits on information, on changes of bin width and on the allowed cuts, in one table |
| [Equal bins, chosen after seeing the sample](entries/regular.md) | The best width and origin, what hindsight gains, and a rule that finds it |
| [Least width and price per bin](entries/width-and-price.md) | What it costs to choose the bins by their fit to the data |
| [A fixed number of fitted bins](entries/fixed-bins.md) | How far the fitted cuts and heights are from the best ones: Brownian motion against the loss |
| [Choosing the number of fitted bins](entries/bin-number.md) | How much a fit flatters itself, and when a corrected AIC does as well as hindsight |
| [Greedy splitting when the density is known](entries/greedy.md) | What is lost by never taking back a cut |
| [Histogram trees grown from the data](entries/fitted-trees.md) | When CART has the rate $n^{-2/3}$, and why pruning cannot repair its cuts |
| [The taut string histogram](entries/taut-string.md) | A rule without a pilot, with a risk constant that beats every partition fixed before the data |

The [survey](survey.md) puts these results and the literature together. All sections are written. Its open problems are [explained in a note](open-problems.md).

**Proofs in Lean** are in [lean/](lean/), one library per topic. [COUNT-LEAN.md](COUNT-LEAN.md) and, for rules without a pilot,
[INTRINSIC-LEAN.md](INTRINSIC-LEAN.md) say what is proved under which name and how to check it.
[StatementAudit.lean](lean/StatementAudit.lean) restates main results in plain terms, and [QUEUE.md](lean/QUEUE.md) lists what is missing.

### Symbols

The entries and the [survey](survey.md) use these letters with these meanings only. Other letters are local to a section.

| Symbol | Meaning |
|:--|:--|
| $\theta=(f'^2/f)^{1/3}$, $\Theta=\int\theta$ | Natural lengths per unit of $x$, and on the whole range, both in units of $n^{1/3}$. $\theta=0$ where $f'=0$ or $f=0$ |
| $\ell(x)=1/(\theta n^{1/3})$ | The [natural length](entries/oracle-loss.md#natural-lengths): how far the change in $f$ takes to stand out from the noise |
| $J=\int\theta f=\int(f\lvert f'\rvert)^{2/3}$ | How much structure $f$ has. Most limits are a constant times $J$ |
| $R=\int f'^2$ | The roughness that goes with equal bins. $J\le R^{1/3}$ |
| $r$ | Bins, or allowed edges, per natural length |
| $\nu$ | Budget: at most $\nu n^{1/3}$ bins or allowed edges. With $r$ the same everywhere, $\nu=r\Theta$ |
| $B(\nu)$, $B_{\rm edge}(\nu,\rho)$, $B_{\rm run}(\nu)$ | Least limiting $n^{2/3}L$ at a budget $\nu$: for [bins](entries/oracle-loss.md#2-how-many-bins-are-needed), for [allowed edges](entries/oracle-loss.md#3-allowed-edges-fixed-before-the-data) with density $\rho$, and for [runs](entries/freedom.md#2-runs) of equal bins |
| $L$ | Loss: $L(H)=\int(H-f)^2$, and $L_*$ for the best partition for the sample |
| $C\approx0.220$ | The constant of the best partition for the sample: $n^{2/3}L_*\to CJ$ |
| $C_{\rm fix}=\frac32\,6^{-1/3}\approx0.8255$ | The same for the best bins fixed before the data |
| $G\approx0.664$ | The same for the [taut string](entries/taut-string.md) |
| $w$ | Least allowed bin width. It may depend on $n$ |
| $\delta$ | Least allowed bin width in natural lengths |
| $\lambda$ | Price per bin in a penalized fit. For likelihood it is the same for each bin. For least squares it is the same for each bin or proportional to the height, and each theorem says which |
| $\Lambda=2\log(n^{-1/3}/w)$ | The [critical price](entries/width-and-price.md#2-the-jump-at-the-critical-price) |
| $R(\delta,\lambda)$ | Loss per natural length of a [penalized fit](entries/width-and-price.md#1-width-of-order-n-13) with least width $\delta$ and price $\lambda$ |
| $\bar L$ | Expected loss of the best number of [equal bins](entries/regular.md) fixed before the data |
| $\kappa\approx0.52$ | Constant in the number of bins of the best partition, $\kappa n^{2/3}\int(f\lvert f'\rvert)^{1/3}$ |
| $\tau$ | Tolerance: how far a choice may be from the least value |

*Oracle* means the best histogram over all partitions, chosen with $f$ and the sample known. *Hindsight* means the best one of a given list, chosen in the same way.
*Allowed edges* are a set of places for edges, a *list of partitions* is what it says, and a *set of fractions* gives the places at which a tree may cut a bin. All three are fixed before the data. The Lean files and the notes call each of them a menu.
*Tame* means definable in an o-minimal structure ([best partition](entries/best-partition.md)).
*Pilot* means an estimate of $f$ that is used to choose the bins.

The Lean files and the older notes still write $\lambda$ or $l$ for the budget, $L$ for the critical price, and $G$ for the number of cells of a grid.

## Everything else

* **Working notes and written proofs** are in `notes/`. The [ledger](ledger.tsv) assigns each file to an entry, also the deleted ones.
  The [list of theorems on the bin count](notes/theorems.md) has all conditions, and [one table](notes/three-intervals.md) compares $[0,1]$, the half-line and the line.
* **Open questions** are in [THREADS.md](../THREADS.md), work stopped halfway in [HANDOFFS.md](../HANDOFFS.md), the plan of the clean-up in
  [CONSOLIDATION.md](../CONSOLIDATION.md), and [proposals for simpler proofs](simplify/README.md) in `simplify/`.
* **Ideas under exploration**, not results: [`explore/`](explore/README.md).
* **Checks by AI referees** are in `reviews/`, and the literature is in [literature/](../literature/README.md).
* **Simulations** are in `sim/`. Run the commands from this directory. Some use the estimators of the [spline project](../splines/sim/README.md).
* **Manuscripts**, on hold: [bin selection before and after sampling](note/histograms.pdf) with its [supplement](note/supplement.pdf),
  [equal bins](note/regular-grid.pdf), [runs of equal bins](note/pseudo-regular.pdf), [the largest number of bins](note/count-growth.pdf) with its [audit](note/count-audit.pdf),
  [bins on bounded support](note/compact-count.pdf), [prescribed trees](note/priced-trees.pdf), [adaptive trees](note/adaptive-trees.pdf),
  [CART with a least width](note/cart-width.pdf) and [two other cut rules](note/cart-limits.pdf).
