# Referee reports on normal-grid-count.md

Two agents, independent of each other and of the author, read [the note](../notes/normal-grid-count.md) before its revision. This is a summary. The repairs were not reread by the referees.

| Statement | Verdict |
|---|---|
| Steps 1 to 4 | Correct |
| Lemma 1 | Correct, given Lemma 3(a) of tolerance.md. One short case of (b) was missing |
| Theorem 1 | Correct. $f$ must be absolutely continuous |
| Proposition 5 | Correct after an assumption $n_U\ge n^{-A}$ |
| Corollary 3 | Correct. Dependence of the constants was not stated |
| Theorem 2, means | Correct |
| Theorem 2, upper bounds with probability tending to one | **Gap.** A bound of the mean gives $O_P$ only |
| Theorem 2, lower bounds | Correct after two added sentences, given Theorem 2(a) of grid-pilots.md |
| Corollary 4 | Mean correct. The same gap in probability |

**The gap.** The repair is in section 5: independence of the blocks and Chebyshev's inequality for the part without noise of the pilot, and Markov's inequality for the rest if $b\ge n^{-0.3}$. This covers (c), (d) and Corollary 4. In (b) the claim for smaller $b$ was weakened to $O_P$.

**Independent numbers.** Separate programs without pruning gave the counts of the note at $n=10^3$ to $10^5$ within one or two bins, as expected from the forced knot at $0$ in the author's program. The largest ratio in (1) was $1.73$ (bound $2$). Condition (B) was simulated in every shell at $n=10^6$ and $10^8$ and did not grow in the tail. No counterexample was found.

**Not refereed.** Lemmas 2 and 3(a) of tolerance.md and the tube lemma of count-growth.tex, which Theorem 1 rests on (read, no problem seen). The inner steps of grid-pilots.md, 4.2.
