# A smooth density with a large gap: the proof in Lean

*By an AI agent, 25 December 2026. Everything here is proved in Lean, without `sorry` and without additional axioms: `smoothLargeGap : SmoothLargeGap` in [SmoothMain.lean](../lean/CantorBins/SmoothMain.lean). The text itself has not been refereed.*

> **Theorem.** For every $0<\eta<\frac12$ there is a density $f$ on $[0,1]$ with these properties. It is $C^\infty$, $|f-1|\le\eta$, and $f$ is constant on no interval. $f=1$ on a set of measure at least $1-\eta$. And for some $n_0<n_1<\dots$
> $$P\bigl\{m^+-m^-\ge j\sqrt{n_j}\bigr\}\to1 .$$

This replaces the proof in [section 3 of this report](../reviews/free-cuts-theorem8.md#3-a-self-contained-proof). What is simpler:

* **No random coefficients, no analytic functions, no null sets.** If the slope of the density is at most $\frac1{100}$, then for *every* sample there is at most one best histogram for each list of contents (section 1). This replaces Lemmas A and B.
* The gap law `Last.gapLaw` replaces Lemmas C, D and E (section 3).
* The limit needs no estimate for the minimizers of $f$ (section 5).

The names below are in the namespace `CantorBins.Bumps`, except `stable`, `close_laws` and `hist_close` (`CantorBins`) and `Last.gapLaw` (`TameBins`).

Notation: $G(x)=\int_0^xg$. A histogram has knots $T_0<\dots<T_r$ in $[0,1]$ and shares $q_i$ of the observations, the heights are $H_i=q_i/h_i$ with $h_i=T_{i+1}-T_i$, and the loss is $\sum_i\bigl(q_i^2/h_i-2H_i(G(T_{i+1})-G(T_i))\bigr)$. *Best* means least loss for the given sample. On $[0,1]$ every best list of contents belongs to a best histogram (`exists_top`).

## 1. At most one best histogram for each list of contents

Let $g$ be a density on $[0,1]$ with $|g(x)-g(y)|\le\frac1{100}|x-y|$ (`Mild`), and let $n\ge1$. Take any sample.

**Lemma 1** (`Top.join`, `Top.jumps`, `Top.low`, `Top.ends`). *A best histogram has $T_0=0$, $T_r=1$, no empty bin, heights in $[\frac9{10},\frac{11}{10}]$, and $\sum|H_{i+1}-H_i|\le\frac1{20}$.*

*Proof.* Let $\bar g_i$ be the mean of $g$ on bin $i$. If we join the bins $i$ and $i+1$, the loss changes by
$$\frac{h_ih_{i+1}}{h_i+h_{i+1}}\,(H_{i+1}-H_i)\bigl(2(\bar g_{i+1}-\bar g_i)-(H_{i+1}-H_i)\bigr).$$
This is not negative for a best histogram, so $|H_{i+1}-H_i|\le2|\bar g_{i+1}-\bar g_i|\le\frac1{50}(h_i+h_{i+1})$. The sum over $i$ is at most $\frac1{25}$. The heights have the mean $\sum q_i/\sum h_i\ge1$, so they are all near $1$ or larger. In particular no bin is empty. If $T_0>0$, we can add the knot $0$ with an empty bin, and the loss does not change. So there is a best histogram with an empty bin, a contradiction. In the same way $T_r=1$. So the mean height is $1$. $\square$

**Lemma 2** (`top_close`). *Let $g,g'$ be two such densities with $|g-g'|\le\delta$ on $[0,1]$. Let $T$ be best for $g$ and $T'$ best for $g'$, for the same sample and with the same contents. Then $|T_i-T'_i|\le3\delta$ for all $i$. For $g=g'$ they are equal.*

*Proof.* The knots $T+t(T'-T)$, $0\le t\le1$, with the same shares, give histograms of the same sample. So the derivative of the $g$-loss at $T$ in the direction $T'-T$ is not negative, and that of the $g'$-loss at $T'$ in the direction $T-T'$ also not (`top_drive`). Add the two. Let $\Delta_i=(T'_{i+1}-T_{i+1})-(T'_i-T_i)$, $S=\sum|\Delta_i|$ and $w_i=(g'(T'_i)-g(T_i))(T'_i-T_i)$. As $T_0=T_0'$, $|T'_i-T_i|\le S$. The part $q^2/h$ is convex, and with the bounds for the heights one bin gives (`push_bin`)
$$\tfrac85\frac{\Delta_i^2}{h_i}-|\Delta_i|\bigl(\tfrac9{100}S+\tfrac{11}5\delta\bigr)-2H_i(w_{i+1}-w_i),$$
and the sum over $i$ is at most $0$. Now $\sum\Delta_i^2/h_i\ge S^2$ by Cauchy and Schwarz, as $\sum h_i=1$. As $w_0=w_r=0$, summation by parts gives $|\sum H_i(w_{i+1}-w_i)|\le\sum|H_{i+1}-H_i|\max|w_i|\le\frac1{10}(\delta+\frac S{100})S$. Together $\frac85S\le\frac9{100}S+\frac{11}5\delta+\frac15(\delta+\frac S{100})$, so $S\le3\delta$ (`close_rows`). $\square$

So for each sample of size $n$ the knots of all best histograms for $g$ have at most $B_n=(n+1)\cdot\#\{\text{lists of contents}\}$ places (`places`).

## 2. Changes that nobody sees

**Lemma 3** (`best_same`). *Let $N$ be closed, and let no best histogram for $g$ have a knot in $N$, for a given sample. Then there is $\delta>0$ such that the best lists for $f$ are those for $g$, for every density $f$ with slope at most $\frac1{100}$, $|f-g|\le\delta$, and $F=G$ on $[0,1]\setminus N$.*

*Proof.* By `stable` the best lists for $f$ are best for $g$, if $\delta$ is small. By Lemma 2 the knots of a best histogram for $f$ are then within $3\delta$ of the finitely many places for $g$. So they are not in $N$ either. But for a histogram without a knot in $N$ the two losses are equal. So the two minima are equal, and each best histogram for $g$ is best for $f$. $\square$

**Lemma 4** (`keep`). *Let $\mathcal N$ be a finite set of sample sizes and $\epsilon>0$. There is $Q$ such that among any $Q$ disjoint closed sets $N_q$ there is one with this property. For some $\delta>0$, every $f$ with slope at most $\frac1{100}$, $|f-g|\le\delta$ and $F=G$ off $N_q$ has*
$$P_f\{m^+(f)-m^-(f)\ge t\}\ge P_g\{m^+(g)-m^-(g)\ge t\}-\epsilon\qquad\text{for all }n\in\mathcal N\text{ and all }t.$$

*Proof.* For each sample at most $B_n$ of the sets contain a place. So $\sum_qP_g\{N_q\text{ contains a place}\}\le B_n$. For $Q>3\sum_nB_n/\epsilon$ there is $q$ for which all these probabilities are less than $\epsilon/3$. Lemma 3 gives a $\delta$ for each sample, and one $\delta$ is enough up to another $\epsilon/3$. The laws of $n$ observations from $f$ and $g$ differ by at most $n\delta$ (`close_laws`), and we take $\delta\le\epsilon/(3n)$. $\square$

## 3. The stages

Let $b(x)=e^{-1/x-1/(1-x)}(1-2x)$ on $(0,1)$ and $0$ elsewhere. It is $C^\infty$, $\int b=0$, and $b'$, $b''$ have finitely many zeros in $(0,1)$. A *stage* (`Fine κ G u`) has a finite set $\mathcal G$ of disjoint closed intervals in $(0,1)$, the *gaps*, and the density $1+u$. In each gap $u$ is a multiple, not zero, of $b$ moved to this gap, and $u=0$ elsewhere. Also $|u|\le\kappa$, $|u'|\le\kappa$, and the lengths of the gaps have a sum at most $\kappa$, with $\kappa\le\frac1{100}$.

* Stages are in the classes `Shape` and `GapEnds` (`Fine.shape`).
* A flat interval does not meet the interior of a gap, and all points off the gaps are in flat intervals (`Fine.short`, `Fine.flat`). So if every interval of length $\ell$ in $[0,1]$ meets the interior of a gap, then the probabilities of the flat intervals satisfy $p_k\le2\ell$ and $\sum p_k\ge\frac12$, so $\sum\sqrt{p_k}\ge\frac1{4\sqrt\ell}$ (`Fine.roots`).

**Lemma 5** (`Fine.wide_likely`). *For each $j$ and $\epsilon>0$ there is $\ell>0$ such that $P\{m^+-m^-\ge j\sqrt n\}\ge1-\epsilon$ for all large $n$, for every stage in which each interval of length $\ell$ in $[0,1]$ meets the interior of a gap.*

*Proof.* By the gap law $(m^+-m^-)/\sqrt n$ has the limit law of $\sum\sqrt{p_k}R_k$, with first and second moments. Here $R_k$ are independent Rayleigh variables. The mean is $a=\sqrt{\pi/2}\sum\sqrt{p_k}$, and the variance is $\operatorname{Var}(R)\sum p_k\le\operatorname{Var}(R)$. If $a\ge2j$, Chebyshev's inequality gives the bound $4(\operatorname{Var}(R)+1)/a^2$ for the probability of the complement, for large $n$. $\square$

## 4. One step

**Lemma 6** (`Fine.step`). *Let a stage $(\mathcal G,u)$ with bound $\kappa$ be given, and $\kappa<\kappa'\le\frac1{100}$, a finite set $\mathcal N$ of sample sizes, $\epsilon>0$, $\ell>0$ and $k$. There is a stage $(\mathcal G',u+\varphi)$ with bound $\kappa'$ such that $\mathcal G\subset\mathcal G'$, $\varphi=0$ on the old gaps, every interval of length $\ell$ in $[0,1]$ meets the interior of a gap in $\mathcal G'$, $|\varphi^{(m)}|\le\epsilon$ for $m\le k$, and $P\{m^+-m^-\ge t\}$ falls by at most $\epsilon$, for all $n\in\mathcal N$ and all $t$.*

*Proof.* Take $Q$ from Lemma 4. Divide $[0,1]$ into $L\ge2/\ell$ equal cells, and each cell into $Q$ equal parts. In the $q$-th part of each cell put a tiny closed interval, and let $\mathcal H_q$ be the set of those intervals that do not meet an old gap (`exists_gaps`). The sets $N_q=\bigcup\mathcal H_q$ are disjoint. An interval of length $\ell$ contains a cell. So it contains a gap in $\mathcal H_q$, or a tiny interval that meets an old gap. Take the $q$ of Lemma 4 and $\varphi=\alpha\sum_{J\in\mathcal H_q}b_J$. All derivatives of the sum are bounded, so everything holds for a small $\alpha>0$. The distribution function does not change off $N_q$, as $\int b=0$ (`Fine.add`). $\square$

## 5. The limit

Start without gaps, $u_0=0$. Let $\eta'=\min(\eta,\frac1{100})$, and let the bound of stage $k$ be $\kappa_k=\eta'(1-\frac1{k+2})$. Use Lemma 6 with $\epsilon=2^{-k}$, all old sample sizes, and $\ell$ at most $\frac1{k+1}$ and small enough for Lemma 5. Then choose the new sample size $n_k$ by Lemma 5 (`exists_stages`). The result is $u_{k+1}=u_k+\varphi_k$ with $|\varphi_k^{(m)}|\le2^{-k}$ for $m\le k$, and
$$P_{k+1}\{m^+-m^-\ge k\sqrt{n_k}\}\ge1-2^{-k}\quad\text{for }n=n_k .$$

Let $U=\sum\varphi_k$ and $f=1+U$ on $[0,1]$.

* $U$ is $C^\infty$, $|U|\le\eta'$, $|U'|\le\eta'$, and $\int_0^1U=0$.
* On a gap of stage $k$ all later $\varphi_j$ are $0$, so $U=u_k$ there. Each interval in $[0,1]$ meets the interior of a gap, and $u_k$ is constant on no interval there. So $f$ is constant on no interval.
* $f=1$ off all gaps, and their lengths have a sum at most $\eta'\le\eta$.
* For $j>k$ the losses give $P_j\{m^+-m^-\ge k\sqrt{n_k}\}\ge1-2^{-k}-\sum_{i>k}2^{-i}\ge1-3\cdot2^{-k}$ at $n=n_k$.

**Lemma 7** (`wide_limit`). *Let $g_j\to f$ uniformly, all as in section 1, let $n$ and $t$ be fixed, and $P_{g_j}\{m^+(g_j)-m^-(g_j)\ge t\}\ge a$ for all large $j$. Then $P_f\{m^+(f)-m^-(f)\ge t\}\ge a$.*

*Proof.* Take a sample with $m^+(g_j)-m^-(g_j)\ge t$ for infinitely many $j$. There are finitely many lists of contents. So there are two lists $c,c'$, with lengths that differ by at least $t$, which are best for $g_j$ for infinitely many $j$. The loss of a histogram changes by at most $2\sup|g_j-f|$ (`hist_close`). So $c$ and $c'$ are best for $f$ (`best_limit`), and $m^+(f)-m^-(f)\ge t$. By `close_laws` the probabilities under $P_f$ of the events for $g_j$ are at least $a-n\sup|g_j-f|$. So the event that infinitely many of them hold has at least the probability $a$. $\square$

With $a=1-3\cdot2^{-k}$ this proves the theorem. No part of the argument needs that the best histograms of $f$ are the same as those of a stage.

## 6. Files

| File | Content |
|---|---|
| [SmoothRow](../lean/CantorBins/SmoothRow.lean), [SmoothBest](../lean/CantorBins/SmoothBest.lean), [SmoothClose](../lean/CantorBins/SmoothClose.lean) | section 1 |
| [SmoothStable](../lean/CantorBins/SmoothStable.lean) | section 2 |
| [SmoothBump](../lean/CantorBins/SmoothBump.lean), [SmoothStage](../lean/CantorBins/SmoothStage.lean), [SmoothGap](../lean/CantorBins/SmoothGap.lean) | section 3 |
| [SmoothStep](../lean/CantorBins/SmoothStep.lean) | section 4 |
| [SmoothLimit](../lean/CantorBins/SmoothLimit.lean), [SmoothMain](../lean/CantorBins/SmoothMain.lean) | section 5 |
