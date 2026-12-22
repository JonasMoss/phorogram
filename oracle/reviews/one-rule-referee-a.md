# Referee report A on one-rule.md: sections 1, 2, 5

By a separate agent, condensed. Scope: Proposition 5, Theorem 1, Theorem 2(a), Theorem 4. Propositions 6 and 7 and [attainment.md](../notes/attainment.md) (A) taken as given.

## Verdicts

| Claim | Verdict |
|---|---|
| Cross-validation identity, cancellation of $(P_n-P)f$ | Correct, exact |
| (2.1), (2.2) at the random $\hat b$ | Correct |
| Variances of $R_b$, $E_b$ for $n^{-1}\le b\le1$, line and reflected kernel | Correct |
| $B_b=o(b)$, increasing, positive, both settings | Correct |
| Proposition 5(a), (b) | Correct |
| Theorem 1, risk | Correct, the citation did not cover it (issue 1) |
| Theorem 1, count and contents | Correct, given A, Theorem 2(b) |
| Theorem 2(a), no tail condition | Correct |
| Theorem 4, count and contents | Correct, given Proposition 6 and A. One uniformity line missing (issue 2) |
| Theorem 4, risk, with $H^\circ$ and $\{\hat M<R\}$ | Correct |

## Issues and what was done

1. **Oracle risk on $H^1[0,1]$. Moderate, citation only.** [main-referee.md](main-referee.md), Part 2, treats $H^1(\mathbb R)$, and sharp-honest-oracle.md treats $C^1[0,1]$. *Repaired:* proof added in section 2. A, Theorem 3(b), has the same citation.
2. **Uniform global error. Small gap.** A, Lemma 1, needs $\|g_b-f\|_{L^2(\mathbb R)}\to0$, for all $b\in[b_1,b_2]$ at once. *Repaired:* Proposition 5(c).
3. **Theorem 4.** $M$ must be an integer, and the last outer cell must be long. *Repaired.*
4. **Remark 1** is false when $\int\sqrt f=\infty$, and in general also without monotone tails. *Repaired* after the second reading.
5. **Wording:** $n\ge2$, ties, partitions of $[0,1]$, the diagonal part, definition of $b_2$. *Repaired.*
6. The simulation searches bandwidths down to $\frac14n^{-1/3}$ only. *Now stated.*

**Strengthening suggested and adopted:** $L(\hat H)/L_*\to1$ almost surely. The proof now in the note was reread and is correct. One sentence on the block means was suggested and added.

## Recomputed

* All four Giné–Latała–Zinn terms, and Rosenthal's maximal terms. The condition $b\ge1/n$ is used exactly in the diagonal variance $C/(n^3b^2)\le C/(n^2b)$.
* $\mathbb EL(H^{\circ\circ})^2=O(n^{-4/3})$, and that $H^\circ$ lies in every family with integer $R\le M\le n^{1/12}$.
* Numerically at $n=256$, all dyadic $b$ from $1$ to $1/n$, a rough density on $[0,1]$ and a mixture on $\mathbb R$: the identity to $10^{-15}$, $n\mathbb ER_b^2/M_b\in[0.5,1.8]$, $n\operatorname{Var}\|g_b-f\|^2/M_b\le0.82$, $\mathbb E\|g_b-f\|^2/M_b\in[0.27,1.00]$.
* Attempts to break Theorem 2(a) with compact support, zeros, separated bumps, tails $1/(x\log^px)$, staircases and $f'$ barely in $L^2$ failed.

## Second reading

All repairs in sections 1, 2 and 5 were reread: Proposition 5(c), the oracle on $[0,1]$, the almost sure ratio and Theorem 4 are **correct**. Remark 1 still lacked monotone tails. This has been repaired.
