# The information threshold in Lean

**Status.** Lean 4.37.1 checks [Theorem 1](information-theorem.md) and the arbitrary-budget equivalence for empirical histograms. [Main.lean](../lean/Information/Main.lean) contains the profile statement and [Information.lean](../lean/Information.lean) exports the library and two corollaries. The [Haar and Kakutani geometry results](haar-risk-lean.md) are verified separately. See [issue 8](https://github.com/JonasMoss/phorogram/issues/8).

The [finite-rate extension](finite-rate-gap.md) strengthens the lower inequality in Theorem 1 to a strict one and proves the arbitrary-budget equivalence for attaining the unrestricted oracle. Its [Lean entry point](../lean/HaarRisk/FiniteRate.lean) builds on Information and the localized price theorem.

From the repository root run

~~~sh
lake build Information
lake env lean oracle/lean/InformationCheck.lean
lake build HaarRisk
lake env lean oracle/lean/HaarRiskCheck.lean
~~~

The second command prints the theorem types, budget predicates and axiom dependencies. The checked declarations use only propext, Classical.choice and Quot.sound. The proof contains no numerical estimate of the Brownian constant.

## What the statement charges

Write $m=n^{1/3}$. Fix a nonuniform density $f\in H^1[0,1]$. The nonuniformity witness is a point of the closed interval where the continuous representative differs from 1. The loss is integrated squared error multiplied by $m^2$. The sample law is the project's iid density law. Bins use the existing half-open convention, with the endpoint 1 irrelevant under this law.

* [fits](../lean/Information/Realize.lean) allows any joint probability law of the sample and a description Y with the specified sample marginal. A decoder gives a valid partition for each y. Information is finite KL divergence of that law from the product of its marginals, in nats. Only the description is charged. One may take the reported partition itself as the description. A more detailed label can cost more. The proof requires measurable clipped scores and integrable scaled loss, so no use of real-valued KL or integral defaults at infinity can lower the profile.
* [menuBound](../lean/Information/Design.lean) allows a predetermined finite menu within a log cardinality budget. An integrable function bounds the samplewise minimum from above. [Selection](../lean/Information/Selection.lean) constructs a measurable finite label for a minimizer. [Graph](../lean/Information/Graph.lean) proves the information of a deterministic finite label is its entropy and at most log cardinality. These prove the menu-to-information comparison.
* [attainable and profile](../lean/Information/Rate.lean) permit every fixed positive slack in rate and risk eventually, then take the infimum of risks. [Diagonal](../lean/Information/Diagonal.lean) proves the equivalent formulation using one sequence of slacks tending to zero. No liminf of an unbounded real sequence is silently assigned zero.

The results are pointwise oracle claims. The menus can depend on f. No estimated-pilot choice, uniform separation over a ball, or finite-rate equality of the two curves is asserted.

## Reading the proofs

| Declaration in OracleCount.Information | Result |
|---|---|
| [theorem_one](../lean/Information/Main.lean) | Both profiles start at $KJ$, are nonincreasing and right-continuous at zero, are strictly below $KJ$ at every positive rate and converge to $CJ$. |
| [budget_iff](../lean/Information/Main.lean) | A fixed strict improvement for all sufficiently large n is possible exactly when $b_n\ge c m$ eventually for some $c>0$. This is proved separately for both budget notions. |
| [probability_converse](../lean/Information.lean) | Sublinear information in m makes the chance of beating $KJ$ by a fixed margin tend to zero. This needs measurable loss but no moment assumption on the chosen loss. |
| [diverging_budget](../lean/Information.lean) | For any $w_n\to\infty$, a grid with log cardinality at most $m w_n$ eventually achieves an upper bound tending to $CJ$. |
| [expected_histogram](../lean/Information/ExpectedHistogram.lean) | Finite-sample lower bound given a lower bound on each deterministic clipped mean. |
| [classical_floor](../lean/Information/Floor.lean) | Supplies that deterministic input asymptotically for all finite partitions including arbitrarily short bins. |
| [positive_rate_menu](../lean/Information/Achieve.lean) | Constructs menus beating the classical risk for any positive normalized budget. |
| [small_rate](../lean/Information/SmallRate.lean) | There are $c,r_0>0$ with both profiles at most $KJ-c\sqrt r$ for $0<r<r_0$. |
| [lower_rate](../lean/Information/SmallRateLower.lean) | If $f\le F$ then $D_f(r)\ge KJ-\sqrt{\frac{25}2F\,KJ\,r}$ for all $r\ge0$. |
| [exact_rate](../lean/Information/SmallRateLower.lean) | Both profiles leave $KJ$ at the exact order $\sqrt r$. |
| [sharp_rate](../lean/Information/SharpRate.lean) | $(KJ-D_f(r))/\sqrt r$ and $(KJ-D_f^{\rm menu}(r))/\sqrt r$ tend to $\sqrt{\frac89KJ_1}$ as $r\downarrow0$, with $J_1=\int f^{5/3}\lvert f'\rvert^{2/3}$. See [the note](small-rate.md). |

### Two differences from the paper draft

**Converse.** [Clipping](../lean/Information/Clip.lean) gives sensitivity $4\sqrt M m/n$ independently of cell width. [Product concentration](../lean/Information/Concentration.lean) and [entropy transfer](../lean/Information/KL.lean) charge the selected description. For the deterministic floor the proof avoids a triangular-array CLT. With $p=P(I)$ and $np\le 1/2$, the count is an integer so its distance to $np$ is at least $np$. For $np\ge 1/2$ and $p\le1/2$, the centered height V satisfies $E V^4\le7(E V^2)^2$ by [Moments](../lean/Information/Moments.lean). For nonnegative bias d and $0<b\le d+E V^2$, [Truncate](../lean/Information/Truncate.lean) gives
$$ E\min(d+V^2,M)\ge b-7b^2/M. $$
[Bias](../lean/Information/Bias.lean) handles longer intervals and local slope approximation. [Cells](../lean/Information/Cells.lean) turns the resulting pointwise bounds into a uniform lower bound over deterministic partitions.

**Achievability.** The Lean proof uses subsets of blocks with grid search. The midpoint calculation is a separately verified illustration in [Midpoint](../lean/Information/Midpoint.lean). In each of about $m/T$ blocks choose the best predetermined equal subdivision with between 1 and $T^2$ cells. Its limiting total scaled cost tends to $KJ$ as T increases. For fixed sufficiently fine k, searching all partitions of a $Tk$-cell grid on each block would instead have limiting cost strictly below $KJ$. Before observing the sample choose one residue class modulo d of block indices for this search. [Spread](../lean/Information/Spread.lean) guarantees some class saves at least the average fraction $1/d$ of the total gain. Its log menu cost is eventually at most $rm$ when $(k+1)/d<r$, independently of T. Thus one can choose k, then d, then T to retain a strict gain at any $r>0$. [Assembly](../lean/Information/Assembly.lean) and [Mix](../lean/Information/Mix.lean) turn this comparison into actual finite menus of empirical histograms.

The positive-rate proof does not determine the minimum rate for attaining $CJ$ exactly. The large-budget statement is a sufficient condition.
