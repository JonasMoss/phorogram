# Review of the two notes on rough densities

*Written by an AI agent that did not write the notes. No human has read this.*

Read: [the rule](../explore/rule-for-rough-densities.md) and [which densities](../explore/which-densities.md) as of commit `82ef646a`. All steps were redone by hand. The three Lean statements were read, but no Lean file was built. The literature, the poles and the plan in section 7 of the first note were not checked.

## Verdict

No theorem is false, and no gap is left. The repairs are small and already in the notes.

| Result | Verdict |
|:--|:--|
| Lemma 1, bound for $J$ | Correct |
| Lemma 2 | Correct |
| Lemma 3 | Correct |
| Theorem 1, lower bounds | Correct after repair (1, 2) |
| Theorem 1, upper bounds | Correct |
| Theorem 2 | Correct, one sentence made precise (3) |
| Theorem 3, and the border | Correct |
| Which densities, statement 1 | Correct, last bin made explicit (4) |
| Statement 3 | Correct after repair (5) |
| Table of $V_p$ | Correct. Proofs for $p=1,2$ added |
| Goal: $CJ$ | Correct after repair (6, 7) |

## Problems and repairs

In the rule:

1. *Section 4, lower bound, step 4.* "The best fit on $B_n(x)$" was not defined. It must be the infimum over the cuts of this block alone. $L_*$ is at least the sum of these infima. They are measurable, since rational knots are enough. Also, $\min_\pi$ in Theorem 1 need not be attained, so it is now an infimum.
2. *Counts.* $t\mapsto\Gamma([z,z+t/N))$ has limits from the right but is continuous from the left. Billingsley's criterion is for the other version. Both have the same suprema, and the limit is continuous, so nothing changes.
3. *Section 3, end.* "$o(n^{-1/3})$ in mean square" should be: the mean squares are $o(n^{-2/3})$. The cross term needs $\mathbb EL_*=O(n^{-2/3})$, which Theorem 1 gives.

In which densities:

4. *Statement 1.* The last bin has $b_I^2\le M/n$, not equality. The bound holds as stated.
5. *Statement 3, no atoms.* Dropping the bin over $x$ is not enough, since a bin can end at $x$. Then no disjoint family closer to $x$ exists. Drop both bins that touch $x$. Each has $b_I^2\le M^2\delta$.
6. *Goal, uniform limits.* The staircase has jumps, so $V_p=\infty$ for $p>1$. It shows the claim for $p\le1$ only. For $p>1$ use slopes $0$ and $2$ in turn on very short pieces.
7. *Goal, optimality.* The limit $CJ$ is optimal to the order $n^{-2/3}$. Where $J=0$ it says nothing about the ratio to the best bins. The remark on spikes for $p>\frac23$ covers height 1 and $p\le1$ only. It proves no uniform rate.

## The zigzag at the border

The text bounded one level at a time. A family can mix levels. Let $\mu$ be the natural measure of the Cantor set, so a piece of level $k$ has $\mu=4^{-k}$.

* *$V_{2/3}<\infty$ for $\rho=\frac1{16}$.* Let $f$ not be constant on $I$, and compare $f$ with its value $c$ on the largest gap that $I$ meets. If $I$ reaches over an end of the gap by about $16^{-i}$, it contains a piece of level $i$ there, and $\int(f-c)^2\le C\,64^{-i}$ on this side. The cube root is at most $C\mu(I)$. So $V\le C$.
* *$V_p<\infty$ for $\rho=\frac18$, $p<\frac12$.* Charge $I$ to the largest gap it meets, of level $k$. Then $\omega_I\le2^{-k}$ and $|I|\le8^{-k}$. A gap meets at most two such $I$, so $V_p\le\sum_k6\cdot4^k2^{-pk}8^{-(1-p)k}<\infty$.
* *$V_{1/2}=\infty$ for $\rho=\frac18$.* In each piece of level $k$ take its first gap with the last piece of level $k+j_k$ before it. This bin adds $c\,4^{-k}2^{-5j_k/4}$. Choose $4^{-j_k}$ of order $\frac1{k\log^2k}$ with a small sum. Then at least half of the bins of each level stay disjoint from the bins of the levels before. The sum is of order $\sum_k(k\log^2k)^{-5/8}=\infty$.

## Lean

| Name | States what is used? |
|:--|:--|
| `piece_risk` | Yes. $f$ measurable, $0\le f\le M$, zero outside $(0,1]$, $0<M\le2^s$, $0<m\le2^s$, depth at most $m$, total error $e$. The factor is 800 |
| `modelRisk_ge` | Yes, for $a,b\ge0$ and any mesh. With $m$ cells of width $T/m$ it is (M1) |
| `modelRisk_tendsto` | Yes, for $a,b\ge0$. With $q=T$ it is (M2) |

The step from a mesh to all partitions in (M1) is **Paper**. So is the last step of Theorem 2, since `near_sharp` assumes bounded variation.

## Attempts to break the theorems

* *$f=0$ or $f$ flat on large sets.* Where $f(x)=0$ and (1) holds, $D(x)=0$. The model cost is then $0$, and (M3) covers $a=0$ and $b=0$.
* *Zigzag $\frac1{16}$.* It has $V<\infty$ and $J=0$, and the loss does not go to $0$ (**Simulation**). It fails (A), so it is no counterexample.
* *Hidden spikes.* They fail (D), as they must.
* *Bins across blocks.* A bin can contain many blocks. Each block then has one end piece and pays only its bias, which is a valid bound.
* *Order of limits.* Lower: $n$, $\varepsilon$, $T$, $R$. Upper: $n$, $T$, $K$. Only constants of the earlier parameters enter.
* *Theorem 3.* $V\le3\sum h_k^{2/3}<\infty$. The distance $4n_ks_k\le\frac14\log G_k$ and $\log2/\log G_1=\frac18$ are right. Averaging needs no independence between groups, and no union over $k$.

The table of tree sizes was recomputed and agrees.
