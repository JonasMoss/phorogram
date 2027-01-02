# Referee report on slope-necessary.md

*By an AI agent that had not seen the argument before. Shortened by the author of the note. The line numbers of the first version are left out. The repairs were made by the author and were not read again.*

| Statement | Verdict |
|---|---|
| Theorem 1 | Correct, proof complete, gaps in citations only |
| Corollaries 1 and 3 | Correct |
| Corollary 2 | Correct but for the existence of best histograms |
| Section 4 (now 5) and the summary | Some claims went beyond what is proved |

**Found, by severity.**

1. The first version used the pilot $q'=\frac{1+x}2+\lambda(q-\frac{1+x}2)$ to show that "slowly varying" cannot be dropped. It does not show this: $q'$ is a step function without a slope in $L^2$, and its ties hold only for histograms on the grid. The referee gave the example that is there now, a histogram as its own pilot.
2. The summary claimed sufficiency for convergence in measure. Only the case of Corollary 2 is proved.
3. The infimum of $K_s$ need not be attained. Use minimizers up to $o(n^{-2/3})$. Say why sharpness in mean implies sharpness in probability.
4. That $\{f'\ne0\}$ is needed rests on a heuristic and a simulation, so it has to be marked as not proved. The heuristic is sound: for uniform samples $n$ times the loss of the minorant is about 10.5, 12.0 and 15.8 at $n=10^3,10^4,10^5$.
5. Lemma 3 should cite Lemma 1 of uniformity.md for the uniform bound of the probability.
6. Wording: "at least of order" in section 2, the bound on the bins in the first column of the table, and a last sentence of section 4 that did not follow. It is gone.

**Checked by hand, no error found.** The identity and (1), (2) with signs. The order of the constants. Lemma 1 with both constructions, edges near $0$ and $L$, arbitrary bins and unbounded $t$. Lemma 2 with its numbers, the count of windows per bin and very long bins. That changes in different windows do not interfere, and that the new histograms are in $\mathcal H$. Lemma 3. The final count. That $H$ and $s$ may depend on the sample. The claims on slow slopes.

**Numerical checks.** (2) on three random samples. Lemma 1 on the ideal path, with the best and with random partitions: the smallest gain was $0.0205\,\delta^2L^3$, and $0.005\,\delta^2L^3$ is needed.

**Not checked.** Lean files, the limit theorem for the oracle, the full proofs in uniformity.md, the table in section 5 at its mesh, and Lemma 1 numerically with errors in the path.
