# Referee reports on grid-pilots.md

Two agents, independent of each other and of the author, read [the note](../notes/grid-pilots.md) before its revision. This is a summary by the author. The repairs were checked by the author and not reread by the referees.

| Statement | Verdict |
|---|---|
| Identities (1) to (3) | Correct, (1) also checked on 2000 random cases |
| Theorem 1 | Correct after small repairs of wording. No independence is used |
| Corollary 3, with cross-validation | Correct. One-rule.md, Proposition 5(b), was rederived |
| Theorem 2(b), upper bound | Correct |
| Theorem 2(a), lower bound | Correct after three repairs, conditional on the quoted results |
| Section 5, reduction to one lemma | Did not follow. Rewritten |

**Repairs in Theorem 2(a).**
1. The union bound needs the count of visited cells for each $Y$, not only the sum over levels. The proof of the upper bound gives it. It is now (5).
2. The constants depended on the probability allowed for failure. Concentration of the leaf sums fixes them.
3. The gap lemma leaves out a set of measure $o(1)$ chosen by the data. The tube is itself that small. The set is now a deterministic part and $o(T)$ whole blocks, which the Hölder sum handles.

**Statements corrected.**
* The table claimed the same cuts for $G\ll T$ without $f'\neq0$. False for densities with flat pieces. The counterexample is now in section 2, with an independent simulation.
* Agreement of the cuts was divided by $G$, which makes it trivial on fine grids. It is now divided by $m_f$.
* The pilot changes the minimal cost by a factor $1+o(1)$. This is too coarse by a factor $G/T$ to decide counts.
* Theorem 1 needs $g$ absolutely continuous if the hypothesis is on $\int|g'-f'|$.
* The table of ratios had no standard errors. It was rerun with more samples and a third bandwidth.

**Numerical tests by the second referee.** For $f=\frac12+x$, $n=10^6,10^8$ and small errors placed on the tube of the oracle, the count stays within a constant factor. Large errors on 5% of the blocks change it by at most 10%. With $e'=-f'$ on the whole tube, which violates (S), the ratio falls to between 0.10 and 0.24. This does not decide whether the order can fail without (S).

**Not checked.** The tube lemma, Corollary 4 and Theorem 2 of mean-constant.md, uniqueness of the Brownian ground state, Lemma 2 of tolerance.md, Lemmas 1 and 2 of grid-law.md, and the sketch for $G\gg n^2$ were taken as quoted.
