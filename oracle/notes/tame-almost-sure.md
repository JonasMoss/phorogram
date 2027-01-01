# The count and the contents of the bins, almost surely

**Status.** **Lean**, for all densities of the class that are not piecewise constant: `sure_total_law`, `sure_contents_law`, `total_ae`, `contents_ae`, `tame_total_ae`, `tame_contents_ae` in [SureAll.lean](../lean/TameBins/SureAll.lean) and [SureCritical.lean](../lean/TameBins/SureCritical.lean), and `sure_count_law` in [SureFinite.lean](../lean/TameBins/SureFinite.lean). This note gives the ideas. The lemma numbers are those used in the Lean files. The full written proof is in the [old version](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/tame-almost-sure.md). Nobody has refereed it, and no human has read it.

Notation as in [one-formula.md](one-formula.md). $f$ satisfies `Shape` and `LogShape`, $\rho_k$ is the profile, $\theta=d|f'|/f$, and
$$N_k(n)=n\int f\,\rho_k(n\,d f)\,\theta^{1/3}\,dx .$$
A *near fit* is a fit whose loss exceeds the least loss by at most $\tau$, where $\tau>0$ may depend on the sample. Best histograms are limits of near fits. For a set $S$ let $m(S)$ be the largest number of bins that meet $S$, over the near fits.

## 1. The theorem

> **Theorem.** Let $f'\ne0$ somewhere. Then for each $\varepsilon>0$
> $$\sum_n \Pr\Big(\text{for some best histogram } \Big|\frac{m}{N_0(n)}-1\Big|+\frac1{N_0(n)}\sum_{k\ge1}|m_k-N_k(n)|>\varepsilon\Big)<\infty .$$
> The same holds for the event that there is no best histogram.

So the distance tends to $0$ almost surely, whatever the dependence between the samples of different sizes. The count is $m\sim N_0(n)$, and the shares tend to $\pi_p$ in total variation: the sparse law for index $p=1$, the laws $\pi_p$ for $1<p<\frac32$, the Borel law for $p\ge\frac32$. If $\int(f|f'|)^{1/3}<\infty$, then $m\sim\kappa n^{2/3}\int(f|f'|)^{1/3}$, and `LogShape` is not needed (`sure_count_law`). If the integral is infinite and $p=\frac32$, then $m\sim\kappa n^{2/3}\int_{\{n\,gf\ge1\}}(f|f'|)^{1/3}$, where $g$ is the distance to $0$ and the poles (`critical_ae`).

**The centre costs nothing** (`sure_holds_of`). The formula holds in probability. So it is enough to find some numbers $T_n$, which may depend on $\varepsilon$, around which the count is concentrated with summable failure probabilities. For large $n$ there is one sample for which this and the formula in probability both hold, and this identifies $T_n$.

Call events *rare* if their probabilities are at most $Cn^{-2}$ for large $n$.

## 2. Two tools

**Lemma 1 (`lift`).** Let $\Pr(X\in A)>\frac14$. The probability that $X$ differs from each point of $A$ in at least $t$ coordinates is at most $4e^{-t^2/n}$. So if a statistic $S$ changes by at most $b$ with one observation and $\Pr(S>a)<\frac34$, then $\Pr(S>a+tb)\le4e^{-t^2/n}$.

*Proof.* Let $\delta(X)$ be the number of coordinates to change to reach a compact $K\subset A$. By the bounded difference inequality $Ee^{s(\delta-E\delta)}\le e^{ns^2/8}$ for all real $s$. As $\delta=0$ on $K$, this with $-s$ gives $\Pr(K)e^{sE\delta}\le e^{ns^2/8}$. Multiply by the bound for $+s$ and use Markov with $s=2t/n$. $\square$

With $t=\sqrt n\log n$ the price is $b\sqrt n\log n$. All numbers of bins below are of larger order than $n^{5/8+1/100}$. So a statistic with $b\le n^{1/8}$ loses nothing. No measurability, independence or moments are needed.

**Lemma 2 (`window_hoeffding`).** Hoeffding's inequality for sums of bounded functions of the observations in disjoint windows, with conditional means given the numbers in the windows.

## 3. The windows with $\varepsilon\le n\,d f\le M$

The law in probability is a statement about sums of local terms. Cut them off at a power of $\log n$. Off a rare event nothing changes, and then one observation changes each sum by a power of $\log n$ only. Lemma 1 makes each statement rare. This is **Proposition 3**: for each $k$ the number of bins with $k$ observations in the window is within $\eta\Lambda$ of its formula, off a rare event.

## 4. A flat piece with many observations

**Proposition 4 (`weak_all`).** For each $\kappa>\frac23$ there are $C,c>0$ with $\Pr(m(J)>C\nu^\kappa)\le Ce^{-\nu^c}$ for all intervals $J$ on which $f$ is monotone with values in a ratio of at most $2$, where $\nu=nP(J)\ge1$.

*Idea.* The bound in the mean is $C\nu^{2/3}$. Suppose the claim holds for $\kappa$. Cut $J$ into $\nu^{1-a}$ equal parts, use the claim in each part to cut off, and Lemma 2 for the sum of the bounds in the mean. This gives the claim for $1-\frac a3$ whenever $a<1/(2\kappa-\frac13)$. The exponents $1,0.8,0.737,0.708,\dots$ decrease to $\frac23$. So the bound in the mean improves itself, by independence and subadditivity alone.

## 5. All other places

A set $S$ has the **price** $c$ with support $T$ and weight $M$ if $m(S)\le U$ off an event of probability at most $n^{-2}M\,P(T)$, where $EU\le c$ and one observation changes $U$ by at most $n^{1/8}M$ and only if it is in $T$. Prices add. For disjoint supports the weight does not grow, whatever the number of sets. This is why the failure is measured by the mass.

**Lemma 5.** If $S_n$ has the price $c_n$ with a fixed weight, then $m(S_n)\le4c_n+n^{16/25}$ off a rare event.

A flat piece has the price $C\nu^\kappa$. Sum over dyadic levels and shells. **Proposition 6:** off a rare event few bins meet the complement of the windows at the leading ends.

## 6. End of the proof for $1<p<\frac32$

Proposition 3 on the windows, Proposition 6 outside.

## 7. Index 1

**Proposition 7 (`sure_frame`).** For each $\varepsilon$ there is a $\delta$ such that in the far region of [sparse-lean.md](sparse-lean.md) the numbers of bins with $k$ observations are within $\varepsilon Y_n$ of $\frac{\sqrt e}2\,\text{sparse}_k\,Y_n$ in sum, off a rare event. The deterministic part there (Lemma D8) is used as it is. The number of points in blocks that are not calm is handled by Lemma 1 after a cut off at $\log n$. The greedy bins for exponential gaps are independent, so Chernoff's bound applies. The other places have a small price.

## 8. Index 3/2 and above

**8.1 to 8.6, finite integral.** A window splits into many blocks. What a best histogram does in a block is, up to few bins, a best solution of a problem on the block, which depends only on the observations there (Lemma 12, `block_swap`). So the greatest possible value of a sum $\sum_bg(k_b)$ over the bins $b$, with $|g|\le1$, is close to a sum of independent variables. **Lemma 8** (`sum_dev`) is the concentration of such sums, from moments in the Poisson model. The number is then identified from the law in probability. $g=1$ gives the count, $g=1_{\{k\}}$ the contents. For the rest of the line one needs the exact exponent:

**Proposition 10 (`sharp_tail`).** If $f$ is flat and also convex or concave on $J$, and changes by at most $\theta^3f$ there, then $\Pr(m(J)>C\theta\nu^{2/3})\le3n^{-3}$ for $\nu\ge n^{1/8}$ and large $n$, with an absolute $C$. *Idea.* Cut $J$ into $\nu^{1/5}$ blocks. By convexity the slopes in a block are bounded by the changes of $f$ over its neighbours. The envelope of a block has all moments, and these add up to $\theta\nu^{2/3}$.

**8.8, index $\frac32$ with an infinite integral.** The same with blocks of two kinds. Near cells have a power of $n$ of local units and are treated as above. Far cells have few units. There a block is a row of $n^{3/10}$ dyadic shells. In each run of $n^{1/10}$ shells some shell has a knot that all best lists can take (Lemma 16, from `Edge.runBound`), so the exchange works. **The waste at the ends of far blocks is counted in observations, not in bins** (Lemma 17). So no envelope for a cell with a bounded number of units is needed. Proposition 18 (`central_critical`) adds up.

*A route not taken.* One could bound an eighth moment of the sum over the row of shells, in place of the second moment of `efronCuts`. This needs an inequality of Rosenthal type for the martingale of the cuts, and stronger forms of several files on the critical ends. It would give a rate.

## 9. The Lean files

About 12700 lines in the files `Sure*.lean` of `oracle/lean/TameBins`. The theorem is `sure_total_law` and `sure_contents_law`. The three cases are `sure_holds` (`SureMain`) and `one_holds` (`SureOne`), `finite_holds` (`SureFinite`), and `critical_sure` (`SureCritical`).
