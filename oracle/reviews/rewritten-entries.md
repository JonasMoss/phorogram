# Review of five rewritten entries and two derivations

*Written by an AI agent that did not write the entries. No human has read this.*

Read: [the best partition](../entries/oracle-loss.md), [the number of fitted bins](../entries/bin-number.md), [width and price](../entries/width-and-price.md), [fitted trees](../entries/fitted-trees.md), [greedy splitting](../entries/greedy.md), and two derivations in [how few theorems are needed](../simplify/few-theorems.md).
Each linked Lean theorem was compared with the text by reading its statement and the definitions that decide its meaning. No Lean file was built, and no Lean proof was read. The earlier versions are those at commits `7ff18177` (first three) and `46c6a29a` (last two).

## Verdicts

| Text | Verdict |
|:--|:--|
| The best partition | Correct after small corrections. One sentence said more than Lean |
| Number of fitted bins | Correct. Only a missing condition in the summary and stray punctuation |
| Width and price | Correct. One limit did not say that it is in probability |
| Fitted trees | Correct. The widened Theorems 2, 3 and 4 agree with Lean |
| Greedy splitting | Correct after one correction: part 2 of Theorem 3 was false as written |
| Prices in place of budgets | Holds for the limits in probability and in mean. It does not give the almost sure limit |
| Lemma on the best places from Theorem C | Holds |

## Findings

**Serious** (a false statement, or more than Lean has). Both are fixed.

1. *Greedy splitting, Theorem 3, part 2.* The text said that every finite set of cuts gains at most twice as much as the best single cut in it. Lean ([`gain_le_two_mul`](../lean/Greedy/StuckLinear.lean)) assumes that the set lowers the loss. Without this the claim is false: for one cut that raises the loss the gain is $g<0$, and $g\le2g$ fails.
2. *The best partition, "Very few bins".* The text gave the second limit for "the best $K$ cells fixed before the data". In Lean ([`few_knots`](../lean/FewKnots/Main.lean)) the $K$ cells lie between allowed edges, and hindsight may still drop some of them. The text and a row of the table under Theorem C now say this.

**Moderate.** All are fixed.

3. *The best partition.* $C_{\rm fix}=0.82548$ was rounded to $0.826$, here and in two other files. Other tables had $0.825$.
4. *The best partition, Theorem 2.* The version on $\mathbb R$ and $[0,\infty)$ did not say that $f$ is in $H^1$ there.
5. *Width and price.* The limit of the number of bins just above $\Lambda$ is in probability ([`Model.bin_count`](../lean/Penalised/FastTransfer.lean)). The text did not say so.
6. *Number of fitted bins.* The summary of the perfect correction left out $w\to0$.
7. *Fitted trees, first table.* The heading "Needed for the rate" was wrong for three of four rows. Only for all cuts is the condition known to be necessary. For balanced widths Lean shows a failure below $\log n/n$ only with least squares. The heading is now "Enough for the rate".
8. *Fitted trees.* The paper proofs of Theorems 3 and 4 assume more than the theorems now do, for example $f\in C^2$. The rewrite had dropped this. It is back.
9. *Greedy splitting, the answer.* The condition on cuts is enough for a Lipschitz density, and the word was missing.
10. *How few theorems.* Theorem 3 on the loss includes almost sure convergence. Statement 3 of that note has only convergence in mean and in probability, so this part does not follow from it. It follows from the stronger form in Lean. The note now says so.

**Minor.** All are fixed: stray commas and brackets in three headings of the number of fitted bins, "more than" for "at least" $3.001$ in the trees, and $H^1$ described without absolute continuity in the greedy entry.

## The widened theorems on trees

* *Fitted trees, Theorem 2.* Both kinds of cuts are in [`rate_iff`](../lean/Survey/Trees.lean), [`large_floor`](../lean/Survey/Trees.lean) and [`small_floor`](../lean/Survey/Trees.lean), with $k\ge1$ for midpoints and $w>0$ for real cuts.
* *Theorem 3.* Lean assumes a positive $C^1$ density whose derivative, one-sided at the ends, is never zero. The four orders match [`real_cuts`](../lean/Survey/Trees.lean). In the last two rows Lean has a minimum with 1. The ranges in the table are those where it is not needed, and the sentence after the table is the rest.
* *Theorem 4.* The hypotheses agree row by row. $f\in H^1[0,1]$ is enough. The lower bound on $f$ is needed in rows 2 and 3 for likelihood only, and in row 4. At $w=0$ Lean covers a global fit within 1 of the best. No full tree exists there, and the text says so.
* *Greedy, Theorem 1.* [`LipDensity.rate`](../lean/Greedy/RateSlope.lean) is the general statement, and [`Tame.oneCut`](../lean/Greedy/RateTame.lean) gives its condition for regular pieces. The lower bound is only for regular pieces, as the text says.
* *Greedy, flat middle.* All candidates of the first bin fall in the middle half with probability $2^{-M}$, and Lean ([`flat_middle_sticks`](../lean/Greedy/Candidates.lean)) has "at least $2^{-M}$" for stopping at once. The text agrees.

## The two derivations

**Prices in place of budgets.** Each step was checked.

* $P$ and $U$ are concave and do not decrease, and $U\le P$, since a partition has no more runs than bins. Equal bins of length $h$ cost $\frac{h^2}{12}+\frac{1+s}h$, and the least value is $C_{\rm fix}(1+s)^{2/3}$.
* $(1+t/f)^{2/3}\le1+(t/f)^{2/3}$ and $\theta f^{1/3}=|f'|^{2/3}$ give $G(t)\le C_{\rm fix}(J+t^{2/3}I_2)$. So the best price exists, and with the derivative from statement 3 the hypotheses of Theorem B hold.
* In mean: $\mathbb E(N-\mathbb EN)^4\le3(nq)^2+nq$ for a binomial $N$ with mean $nq$. Summed over $m$ equal bins, the $L^2$ norm of the noise is at most $\frac mn\bigl(\sqrt3+\sqrt{m/n}\bigr)$, which is $O(n^{-2/3})$ for $m$ of order $n^{1/3}$.
* The best price is positive by the law of $P$ or $U$ near zero and Fatou's lemma, if $f$ is not uniform. Then $B_{\rm run}$ is strictly decreasing, and its two ends are as stated.

**The lemma from Theorem C.** $\psi=r^{-p}$ with $C=0$ and $c=1$ satisfies the hypotheses. The least value scales as $\nu^{-p}$, so the limit is the value itself. Inserting $\rho_p$ gives $\nu^{-p}I_p^{1+p}$. Uniqueness follows from strict convexity. Here $f$ is not uniform and $I_p<\infty$, which the note now states.
This saves a statement but no proof: the proof of Theorem C uses the inequality that also proves the lemma ([`real_split`](../lean/EdgePlaces/Power.lean)).

## Formulas and numbers

Recomputed and correct: the constants from $C_{\rm fix}$ and $C$, the sample size factors, the table for three densities, the example of a natural length, the corrections and penalties in the number of fitted bins, the curve in width and price, the critical prices with their examples, the cost of 3 per block, and the ratios 1.5 and 4.8 for greedy splitting.
Simulated numbers were compared with the recorded tables where these were easy to find. No simulation was run again.

## Terms for a new reader

Explained in place: *hindsight*, *cell*, *run* and $\kappa$ in the best partition, and *price* in fitted trees.

## Not fixed

* The table of rules in the number of fitted bins does not give the class of densities in each row. A sentence now sends the reader to the sections.
* *Allowed edges* and *natural lengths* appear in the answer of the best partition before the setting defines them. The table gives a short meaning for both.
* Paper proofs other than the two derivations were not checked.
