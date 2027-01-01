# Almost sure versions of the contents law and the sharp count

**Status.** **Lean**, in `oracle/lean/AlmostSure`. The names are in section 1. This note gives the statements and the ideas. The lemma numbers are those used in the Lean files. The full written proof is in the [old version](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/almost-sure-lean.md), which an AI agent [refereed](wip/almost-sure-referee.md). No human has read it.

Both laws hold almost surely, for the oracle and for every pilot whose conditions hold almost surely. The finished theorems of [sharp-count-lean.md](sharp-count-lean.md) are used as black boxes, and only with failure probability at most one half. The new part is Theorem U.

## 1. Statements

$f$ is a density in $H^1[0,1]$, $T=n^{1/3}$, and $X_1,X_2,\dots$ is one iid sequence. $m(B)$ is the number of occupied bins, $D_k(B)$ the number of bins with $k$ observations, $p_k=e^{-k}k^{k-1}/k!$, $\kappa=$ `countC`, $I=\int_0^1(f|f'|)^{1/3}$, $L$ is the loss and $L^*$ its infimum. $B$ has excess $e$ if $nL(B)\le nL^*+eT$.

**Theorem 1 (oracle).** Let $n^{7/3}\tau_n\to0$. With probability one, for every $\varepsilon>0$ there is $n_0$ such that for all $n\ge n_0$ and all $B$ with $L(B)\le L^*+\tau_n$:
$$\Bigl|\frac{m(B)}{n^{2/3}}-\kappa I\Bigr|\le\varepsilon,\qquad\text{and if $f$ is not uniform}\quad\sum_{k\ge1}\Bigl|\frac{D_k(B)}{m(B)}-p_k\Bigr|\le\varepsilon .$$

**Theorem 2 (pilots).** Let $g_n$ be pilots in $L^2[0,1]$, which may depend on the data in any way. Assume that with probability one

* (P$'$) $n^{1/3}\|g_n-f\|_2\to0$,
* (D) $g_n$ is absolutely continuous, $|g_n'-f'|\le r_n+\nu_n$ almost everywhere, $r_n\ge0$ is deterministic and integrable with $\int r_n\to0$, $0\le\nu_n(y)\le W_n(x)$ for $|x-y|\le1/T$, $W_n\ge0$ is measurable in $x$, and $\int_0^1\min(1,W_n)\to0$.

Then the conclusion of Theorem 1 holds for all $B$ with $\|H_B-g_n\|^2\le\inf\|H-g_n\|^2+\tau_n$.

**Theorem 3.** With probability one: (a) $n^{2/3}L^*\to C_*\int(f|f'|)^{2/3}$, where $C_*=$ `sharpC`. (b) For every $\varepsilon$ there is a deterministic $e>0$ such that for all large $n$ the number of up-crossings $S$ satisfies $|S(B)/n^{2/3}-\kappa I|\le\varepsilon$ for all $B$ of excess at most $e$.

The theorems are in [FinalMain.lean](../lean/AlmostSure/FinalMain.lean), for $f$ given by `H1Density f`.

| Statement | Uniform over all near fits | Limit along every sequence of near fits |
|---|---|---|
| Theorem 1, count | `oracle_count_uniform` | `oracle_count_ae` |
| Theorem 1, contents | `oracle_contents_uniform` | `oracle_contents_ae` |
| Theorem 2, count | `pilot_count_uniform` | `pilot_count_ae` |
| Theorem 2, contents | `pilot_contents_uniform` | `pilot_contents_ae` |

Theorem 3 is `oracle_loss_ae` and `ups_ae`. The conditions of Theorem 2 are the structure `PathClose f r g`. It has $W_n$ but not $\nu_n$, which is equivalent. Near fits exist for every sample if $\tau_n>0$ (`exists_near`).

## 2. The idea

The theorems in probability give no summable series. A count is not a stable function of the sample, so one cannot apply a concentration inequality to it.

**A price for up-crossings.** Let $\mathcal A$ be a count, for example $\pm S$. Consider the least value of $nL(B)-\frac\eta T\mathcal A(B)$. The bound $\mathcal A(B)\le sT^2$ for all $B$ of small excess is equivalent, up to small errors, to an inequality between two least values. Least values can be cut into blocks, and they concentrate.

The price must be on $S$ and not on $m$. A price on $m$ rewards knots that do not change the curve. So only *full* partitions are allowed, which have $m=S$.

**Blocks.** There are only $K\approx T^{1/5}$ long blocks. Errors at their ends are then negligible, and Hoeffding's inequality still gives failure probability $\exp(-cT^{1/10})$.

**Routes that fail.** *Bounded differences for the whole sample:* one observation can change a block value by its full range, and that needs more than $T^{3/2}$ blocks. *Subsequences:* the count is not monotone in $n$, and there is no rate along a subsequence either. *High moments for each input of the sharp count:* possible, but all proofs there would have to be opened again.

## 3. Full partitions and blocks

A bin $[l,r)$ with $N\ge1$ observations and length $w$ is *full* if $N[l,x)-N(x-l)/w$ has no zero in its interior (3.1). Cutting at zeros gives a full partition with the same curve (*completion*). A count $\mathcal A$ is a sum over blocks $I_J$ of functions of the full occupied bins inside the block, with (A1) Lipschitz constant one in the set of bins, (A2) no change under small moves of the knots to the left, and (A3) measurability.

A *state* on a block is a partition into full bins, where the cells at the two ends may stay free and cost only the bias. Let $W_J^\eta$ be the least cost of a state minus $\frac\eta T\mathcal A_J$, and $Y_J=W_J^0-W_J^\eta$.

* **Lemma 1 (cutting).** $nL(B)-\frac\eta T\mathcal A(B)\ge\sum_JW_J^\eta$ for every full partition $B$.
* **Lemma 2.** $W_J^\eta$ is a measurable function of the observations in $I_J$. Rational knots are enough.

## 4. The regular event

**Lemma 3.** Off an event of probability $O(n^{-3})$ all intervals $I$ of length at least $\frac1T$ have $|N(I)-nF(I)|^2\le T^{1/25}n|I|$. **Lemma 4** bounds $W_J^0$ on this event.

## 5. Paste

**Lemma 5.** On the regular event states on all blocks can be joined to one partition of $[0,1]$ at the additional cost $o(T)$. Only $O(K)$ bins are new. For blocks without neighbours all their bins can be kept. Long bins are only shortened, never lengthened, so no local bound for the old heights is needed. **Corollary 6.** $0\le nL^*-\sum_JW_J^0=o(T)$.

## 6. Tails of the block values

**Lemma 7.** The number of bins of a state is at most $24T$ times its cost plus a local variable with all moments. To keep this local, the density is moved: a density that agrees with $f$ on the block and is about one elsewhere has the same law in the block. **Lemma 8.** So $|Y_J|\le R_J$ for all $J$, off a summable event, with $R_J=C(T^{1+1/25}/K+T\int_{I_J}f'^2)$. This needs the moment of order $620$ of the constants of one cell. Blocks with large $\int_{I_J}f'^2$ are treated apart, because this integral has no rate for a general $f$ in $H^1$.

## 7. Concentration

**Lemma 9.** There are numbers $c_n$ such that $\mathbb P(|\sum_JY_J-c_n|>\varepsilon T)$ is summable for each $\varepsilon$, and the same for $\sum_JW_J^0$. This is Hoeffding's inequality in the Poisson model. With the law in the mean it gives Theorem 3 (a).

## 8. The upgrade theorem

**Lemma 10.** With probability close to one, small moving sets contain few up-crossings, and any $4K$ bins contain few up-crossings together.

**Theorem U.** *Suppose there is $e>0$ such that for all large $n$, with probability at least $\frac12$, $\mathcal A(B)\le sT^2$ for all full $B$ of excess at most $e$. Then for every $\varepsilon>0$ there is $e'>0$ such that almost surely for all large $n$, $\mathcal A(B)\le(s+\varepsilon)T^2$ for all full $B$ of excess at most $e'$.*

*Idea.* **Lemma 11:** the hypothesis gives $\sum_JY_J\le\eta(s+\varepsilon)T$ with probability at least $\frac14$, for some small $\eta>0$. Take nearly best states for the price $\eta$, paste them, and use the hypothesis for the result. By Lemma 9 then $c_n\le\eta(s+2\varepsilon)T$, and so almost surely $\sum_JY_J\le\eta(s+3\varepsilon)T$ for large $n$. Lemma 1 and Corollary 6 give the claim for every $B$. $\square$

## 9. Proofs of the theorems

Theorem U is used for $\mathcal A=\pm S$ with `ups_limit`, for the contents of the completion with `completed_borel`, and for the counts that bound $S-m$. For pilots one more count is needed, the largest number of up-crossings in a few windows that depend on the pilot. Take $\mathcal A_J=\max_{\mathcal S}(\text{up-crossings in the windows }\mathcal S-\lambda T|\mathcal S|)$. One exceptional set then serves all pilots with the same $(r_n)$.

**What this covers and what not.**

1. *Cross-validation* is covered: `cvSpline_close_ae` and `data_driven_ae` in [SplineSure](../lean/SplineSure.lean).
2. *Condition (P)* of [attainment.md](attainment.md) ($\|g'-f'\|\to0$ without a rate for $\|g-f\|$) is not covered. So the kernel pilots with $b=cn^{-1/5}$ there do not follow from Theorem 2. For a kernel pilot one must check (P$'$) almost surely. That note proves (P) and (D) almost surely, and only the mean version of (P$'$), for $f\in H^s$, $s>1$.
3. There is no rate for $\varepsilon$.
4. The whole line is in [tame-almost-sure.md](tame-almost-sure.md), for the oracle.
