# Almost sure versions of the contents law and the sharp count

**Status.** Proof on paper, read once by a second reader. The reader found no fatal gap. The local repairs are included here. No human has checked it. Theorems 1, 2, 3 and U are proved in Lean, in `oracle/lean/AlmostSure`. The names are in section 1. The inputs marked *Lean* are proved in `oracle/lean/SharpCount`.

**Short answer.** Both laws hold almost surely, for the oracle and for every pilot whose conditions hold almost surely. The proof does not reopen the sharp analysis. The finished theorems are used as black boxes, and only with failure probability at most one half. The new part is one upgrade theorem (Theorem U): if a count is bounded with probability one half, for all partitions of small excess at once, then it is bounded almost surely for all large $n$. It is proved by concentration of a least penalized loss. The almost sure conditions are **not** proved here for the spline chosen by cross-validation. See section 9.

## 1. Statements

$f$ is a density in $H^1[0,1]$, $T=n^{1/3}$. $X_1,X_2,\dots$ is one iid sequence. In Lean its law is `Measure.infinitePi fun _ : ℕ => densLaw f` on $\mathbb N\to\mathbb R$, and the sample of size $n$ is $X^{(n)}=(X_1,\dots,X_n)$. $m(B)$ is the number of occupied bins, $D_k(B)$ the number of bins with $k$ observations, $p_k=e^{-k}k^{k-1}/k!$, $\kappa=$ `countC`, $I=\int_0^1(f|f'|)^{1/3}$. $L$ is the loss `histLoss f`, $L^*$ is `oracleLoss f`. $B$ has excess $e$ if $nL(B)\le nL^*+eT$.

**Theorem 1 (oracle).** Let $\tau_n\ge0$, $n^{7/3}\tau_n\to0$. With probability one, for every $\varepsilon>0$ there is $n_0$ such that for all $n\ge n_0$ and all $B$ with $L(B)\le L^*+\tau_n$:
$$\Bigl|\frac{m(B)}{n^{2/3}}-\kappa I\Bigr|\le\varepsilon,\qquad\text{and if $f$ is not uniform}\quad\sum_{k\ge1}\Bigl|\frac{D_k(B)}{m(B)}-p_k\Bigr|\le\varepsilon .$$

**Theorem 2 (pilots).** Let $g_n(X^{(n)})$ be pilots in $L^2[0,1]$. Assume that with probability one

* (P$'$) $n^{1/3}\|g_n-f\|_2\to0$,
* (D) $g_n$ is absolutely continuous, $|g_n'-f'|\le r_n+\nu_n$ almost everywhere, $r_n\ge0$ is deterministic and integrable with $\int r_n\to0$, $0\le\nu_n(y)\le W_n(x)$ for $|x-y|\le1/T$, $W_n\ge0$ is measurable in $x$, and $\int_0^1\min(1,W_n)\to0$.

Then the conclusion of Theorem 1 holds for all $B$ with $\|H_B-g_n\|^2\le\inf\|H-g_n\|^2+\tau_n$.

**Theorem 3 (by-products).** With probability one:
(a) $n^{2/3}L^*\to C_*\int(f|f'|)^{2/3}$, where $C_*=$ `sharpC`.
(b) For every $\varepsilon$ there is a deterministic $e>0$ such that for all large $n$ the number of up-crossings $S$ satisfies $|S(B)/n^{2/3}-\kappa I|\le\varepsilon$ for all $B$ of excess at most $e$.

**Lean.** The theorems are in `AlmostSure/FinalMain.lean`, for $f$ given by `H1Density f`.

| Statement | Uniform over all near fits | Limit along every sequence of near fits |
|---|---|---|
| Theorem 1, count | `oracle_count_uniform` | `oracle_count_ae` |
| Theorem 1, contents | `oracle_contents_uniform` | `oracle_contents_ae` |
| Theorem 2, count | `pilot_count_uniform` | `pilot_count_ae` |
| Theorem 2, contents | `pilot_contents_uniform` | `pilot_contents_ae` |

Theorem 3 is `oracle_loss_ae` and `ups_ae`. For example:
```lean
theorem oracle_count_ae (h : H1Density f)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂seqLaw f, ∀ B : ℕ → Bins, (∀ᶠ n in atTop, PilotNear f (first n ω) (B n) (τ n)) →
      Tendsto (fun n : ℕ => (occupied (first n ω) (B n) : ℝ) / (n:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)))
```
* Here `seqLaw f` is the law of one infinite iid sequence and `first n ω` its first $n$ terms.
* The condition $\tau_n\ge0$ is not needed. A near fit with $\tau_n<0$ does not exist. For $\tau_n>0$ near fits exist for every sample (`exists_near`).
* The sum over $k$ always converges (`shares_summable`), also if no bin is occupied.
* The conditions of Theorem 2 are the structure `PathClose f r g`. It has $W_n$ but not $\nu_n$: for almost every $y$ and all $x\in[0,1]$ with $|x-y|\le1/T$, $|g_n'(y)-f'(y)|\le r_n(y)+W_n(x)$. This is equivalent to (D), with $\nu_n(y)$ the infimum of $W_n$ over the window.
* Theorem 1 is the case $g_n=f$, $r_n=W_n=0$ of Theorem 2.

## 2. The idea

**What is missing.** The Lean theorems say: for each $\delta$, for $n\ge n_0(\delta)$, the failure probability is at most $\delta$. This gives no summable series. A count is not a stable function of the sample, so one cannot apply a concentration inequality to it.

**A price for up-crossings.** Let $\mathcal A$ be a count, for example $\mathcal A=\pm S$. Consider the least value of $nL(B)-\frac\eta T\mathcal A(B)$. It is of order $T$. Suppose that $\mathcal A(B)\le sT^2$ for all $B$ of small excess. Then the least value is at least $nL^*-\eta sT$. Conversely this one inequality implies $\mathcal A(B)\le(s+e/\eta)T^2$ for all $B$ of excess $e$. So the uniform statement about all $B$ is equivalent, up to small errors, to an inequality between two least values. Least values can be cut into blocks and they concentrate.

The price must be on $S$ and not on $m$. A price on $m$ alone rewards knots that do not change the curve. [sharp-count-lean.md](sharp-count-lean.md), section 2.2 (2) explains why a price per bin fails there. Here we allow only partitions with $m=S$, so the price is on a function of the curve. We never compute the priced value. We only use the finished theorem.

**Blocks.** There are only $K\approx T^{1/5}$ long blocks. Errors at the ends of blocks are then negligible, and Hoeffding's inequality still gives failure probability $\exp(-cT^{1/10})$.

**Rejected routes.**

* *Bounded differences for the whole sample.* One observation can change a block value by its full range. That needs more than $T^{3/2}$ blocks.
* *Subsequences.* The count is not monotone in $n$, and there is no rate along a subsequence either.
* *Upgrade each input* (Lemmas 3 to 6 and 16, 17 of the count note) to high moments. Possible, but every remainder $R$ in Lean is an existential statement with a mean bound only. All these proofs would have to be reopened. Theorem U needs this for one lemma only, `thin_majorant`.
* *The route of* [count-almost-sure.md](count-almost-sure.md). See section 10.

## 3. Full partitions and blocks

A bin $[l,r)$ with $N\ge1$ observations and length $w$ is **full** if $Y$ has no zero in its interior, where $Y(x)=N[l,x)-N(x-l)/w$. Here $N[l,x)$ is the number of observations in $[l,x)$. A zero has $x=l+kw/N$ with $k=N[l,x)$, so
$$[l,r)\text{ is full}\iff N[l,l+kw/N)\ne k\ \text{ for }1\le k<N. \tag{3.1}$$
This depends on the observations in the bin only. Empty bins are allowed and count as full. A partition is full if all its bins are. For a sample without ties a full occupied bin contains exactly one up-crossing, so $m=S$ for a full partition.

**Completion.** Let $x$ be a zero in the interior of $[l,r)$, with $k=N[l,x)$. Then both parts have the height $N/w$, and both are occupied. So the curve does not change and the number of occupied bins grows by one. It is at most the number of observations. So after finitely many steps every bin is full. This works for a partition of any interval $[a,b)$, for configurations of every size, and with ties. The result $B'$ refines $B$ and has the same curve, hence the same loss and the same up-crossings. For $[0,1)$ it is in Lean (`exists_noContact`).

*A full bin of $B$ is a bin of every completion.* It has no zero in its interior, so it is never cut. (For any two partitions with one curve: $Y=0$ at all knots of both. So a full occupied bin of one and a full occupied bin of the other that meet are equal.)

**Counts.** Let $\mathcal A_J(P)$ be a function of a finite set $P$ of disjoint full occupied bins inside a block $I_J$, and of the observations in $I_J$. It may depend on $n$. Assume

* (A1) $\mathcal A_J(\emptyset)=0$ and $|\mathcal A_J(P)-\mathcal A_J(P')|\le\#(P\triangle P')$,
* (A2) if the knots of $P$ move to the left by amounts in $[0,\delta]$, with $\delta>0$ small enough for the given configuration and $P$, and stay in the closure of $I_J$, then $\mathcal A_J$ does not change,
* (A3) for fixed $P$ the map from the configuration to $\mathcal A_J(P)$ is measurable for the $\sigma$-field of the counts $N(S)$, $S\subset I_J$ Borel.

These hold for configurations of every size, also with ties, because the block values are later evaluated on Poisson samples. (A3) does not follow from (A1) and (A2).

For a full partition $B$ of $[0,1]$ put $\mathcal A(B)=\sum_J\mathcal A_J(\{\text{occupied bins of }B\text{ inside }I_J\})$. Then $|\mathcal A(B)|\le m(B)$.

*Main example.* $\mathcal A_J(P)=\sum_{b\in P}a(b)$ with $|a(b)|\le1$, where $a(b)$ depends on the data in the bin $b$ only and is measurable. We use $a=\pm1$, $a=\pm(\mathbf 1\{b\text{ has }k\text{ observations}\}-p_k)$ and $a=\mathbf 1\{\text{some observation in $b$ is an up-crossing of a given kind}\}$. The word *some* is for ties. A kind is given by a Borel set for the place and an interval $(\alpha,\beta]$ for the value of $Y$. For (A3) write the $j$-th observation as $\inf\{q\in\mathbb Q:N[a,q)\ge j\}$.

*(A2) and fullness.* $x\mapsto N[l,x)$ is left-continuous, also jointly in $l$. In (3.1) all points move to the left by small amounts, so all counts stay the same. So fullness and the number in each bin are preserved. If $l$ and $r$ move left by $\delta_l,\delta_r\ge0$, the fraction $(x-l)/w$ grows by $\frac{\delta_l(r-x)+\delta_r(x-l)}{w(w+\delta_l-\delta_r)}\ge0$. So the value of $Y$ at an observation inside the bin goes down slightly or stays. Hence the up-crossing, which is given by $Y\in(-1,0]$, stays the same observation. The same holds for conditions of the form $Y\in(\alpha,\beta]$.

**Blocks.** $K=\lfloor T^{1/5}\rfloor$, $z_J=J/K$, $I_J=[z_{J-1},z_J)$, $1\le J\le K$. For an interval $I$ let $V_f(I)=\min_c\int_I(f-c)^2$.

A **state** $\pi$ on $I_J=[a,b)$ consists of two points $a\le l\le r\le b$ and a partition $P$ of $[l,r)$ into full bins. The cells $[a,l)$ and $[r,b)$ are *free* (and may be empty). If $J=1$ we require $l=a$, and if $J=K$ we require $r=b$. So a cell may be free only if it touches an end of the block that lies inside $(0,1)$. A block with one free cell is the case $l=r=a$ or $l=r=b$. The **cost** $c(\pi)$ is the sum of $n\int_b(H_b-f)^2$ over the bins and of $nV_f$ over the free cells. $H_b=N(b)/(n|b|)$. $m(\pi)$ is the number of occupied bins and $\mathcal A(\pi)=\mathcal A_J(\text{occupied bins of }\pi)$. States exist: take free cells only, and for $K=1$ a completion. For $\eta\ge0$ let
$$W_J^\eta=\inf_\pi\Bigl(c(\pi)-\frac\eta T\mathcal A(\pi)\Bigr),\qquad Y_J=W_J^0-W_J^\eta .$$
$W^\eta_J\ge-\eta N(I_J)/T$ is finite. All this depends on the observations in $I_J$ and on the fixed number $n$ only.

**Lemma 1 (cutting).** For every full partition $B$ of $[0,1]$
$$nL(B)-\frac\eta T\mathcal A(B)\ \ge\ \sum_JW_J^\eta .$$
In particular $nL^*\ge\sum_JW_J^0$.

*Proof.* Restrict $B$ to $I_J$. Bins inside $I_J$ stay bins. A part of a bin that crosses an end of $I_J$ becomes a free cell. On it $H$ is constant, so $n\int(H-f)^2\ge nV_f$. If one bin contains $I_J$, the state has one free cell. For $J=1$ the point $0$ is a knot, and for $J=K$ the point $1$. So this is a state. The bins that cross an end do not enter $\mathcal A(B)$. Sum over $J$. For the last claim use completion. $\square$

**Lemma 2 (measurability).** In the definition of $W_J^\eta$ it is enough to take states whose break points are rational or equal to $z_{J-1},z_J$. So $W_J^\eta$ and $Y_J$ are measurable functions of the configuration in $I_J$.

*Proof.* Move all break points except $z_{J-1},z_J$ to the left by small amounts, to rational points. No observation changes its bin. Fullness and $\mathcal A$ do not change. The cost is continuous for fixed counts, since all lengths stay positive. So the infimum is the same over a countable set. For fixed break points everything is a measurable function of the configuration in $I_J$, by (A3) for $\mathcal A$ and by (3.1) for fullness. $\square$

This is the pattern of `freeLoss_lt_grid`.

## 4. The regular event

Fix $\varpi=1/25$. "Summable" below can be read as $O(n^{-2})$ everywhere. Let $\Omega_n$ be the event that for all intervals $I\subset[0,1]$ of length at least $1/T$
$$|N(I)-nF(I)|^2\le T^{\varpi}\,n|I| . \tag{4.1}$$

**Lemma 3.** $\mathbb P(\Omega_n^c)\le C_Mn^{-3}$, uniformly for all densities with $\sup f\le M$.

*Proof.* Take the intervals with ends in $\{0,1/n,\dots,1\}$. There are at most $(n+1)^2$. For one of them $N(I)$ is binomial with mean $\mu\le Mn|I|$. For $|s|\le1$ we have $\mathbb Ee^{s(N(I)-\mu)}\le e^{\mu s^2}$. So $\mathbb P(|N(I)-\mu|\ge\lambda)\le2\exp(-\min(\lambda^2/(4\mu),\lambda/4))$. Take $\lambda^2=\frac14T^\varpi n|I|$, where $n|I|\ge\frac12T^2$. The exponent is at least $c_MT^\varpi$, and $(n+1)^2e^{-c_MT^\varpi}\le C_Mn^{-3}$. (Every power of $n$ is possible. Lemma 8 needs more than $n^{-2}$.) A general interval lies between two grid intervals. $N$ is monotone, and the means differ by at most $2M$. $\square$

On $\Omega_n$ a bin $b$ of length $w\ge1/T$ costs at most
$$n\int_b(H_b-f)^2=nV_f(b)+\frac{(N(b)-nF(b))^2}{nw}\le nV_f(b)+T^\varpi . \tag{4.2}$$
Also $nV_f(b)\le nw^2\int_bf'^2$. A bin with $1/T\le w\le6/T$ thus costs at most $T^\varpi+36T\int_bf'^2$.

**Lemma 4.** On $\Omega_n$, for large $n$, $0\le W_J^0\le T^{1+\varpi}/K+4T\int_{I_J}f'^2$.

*Proof.* Cut $I_J$ into $\lfloor T/K\rfloor$ equal bins. Their length is between $1/T$ and $2/T$. Use (4.2) and complete the partition. $\square$

## 5. Paste

**Lemma 5.** Let $\pi_J$ be a state on $I_J$ for each $J$. On $\Omega_n$, for large $n$, there is a partition $B$ of $[0,1]$ with
$$nL(B)\le\sum_Jc(\pi_J)+\varrho_nT,\qquad\varrho_n\to0\text{ deterministic}, \tag{5.1}$$
and with the following structure. Let $\mathcal W=\bigcup_{0<J<K}[z_J-2/T,z_J+2/T]$.

1. Every bin of some $\pi_J$ is a bin of $B$, or it lies in $\mathcal W$, or it is one of at most $2K$ *cut* bins.
2. Every bin of $B$ is a bin of some $\pi_J$, or it lies in $\mathcal W$, or it is one of at most $2K$ *new* bins.
3. Let $E$ be a set of blocks without neighbours. Then $B$ can be chosen such that (5.1) and 2 hold and all bins of $\pi_J$, $J\in E$, are bins of $B$.

*Proof.* Look at the right end $z=z_J$ of $I_J$, $J<K$. Let $d=z-1/T$, and let $[x,y)$ be the cell of $\pi_J$ that contains $d$.

* If $d-x\ge1/T$, put $a_J=d$. The part $[x,d)$ of the cell is a new bin.
* Otherwise put $a_J=x>z-2/T$.

Do the mirror image at the left ends of the blocks $J>1$, with $z_{J-1}+1/T$. This gives points $b_J\in[z_J+1/T,z_J+2/T)$ in $I_{J+1}$. Between $b_{J-1}$ and $a_J$ keep the cells of $\pi_J$, cut at $b_{J-1}$ and $a_J$. A cut cell has length at least $1/T$, also if it is cut twice. A free cell touches an end of its block inside $(0,1)$. So it is cut and becomes a bin, or it disappears. Fill $[a_J,b_J)$, which has length between $2/T$ and $4/T$, with one bin. So $B$ is a partition of $[0,1]$, and 1 and 2 hold.

*Part 3.* For $J\in E$ change the choice at the right end. Let $r$ be the right end of the last bin of $\pi_J$. If $r>d$ put $a_J=r$. If $r\le d$ the cell that contains $d$ is free, and we keep the choice above. In both cases no bin of $\pi_J$ is changed. Do the same at the left end. Neighbours of $J$ are not in $E$, so each filling bin still has length between $1/T$ and $4/T$.

*Cost.* A cut bin $b'\subset b$ has length at least $1/T$. By (4.2) it costs at most $nV_f(b')+T^\varpi\le n\int_b(h-f)^2+T^\varpi$ for every constant $h$. So it costs at most the cost of the old cell plus $T^\varpi$. There are at most $2K$ of them. A filling bin costs at most $T^\varpi+16T\int f'^2$ over the bin. In total the additional cost is at most $3KT^\varpi+16T\int_{\mathcal W}f'^2$. Here $KT^\varpi\le T^{0.24}$, and $|\mathcal W|\le4K/T\to0$, so $\int_{\mathcal W}f'^2\to0$. $\square$

The proof only shortens long bins. It never lengthens one. That is why no local bound for the old heights is needed.

**Corollary 6.** On $\Omega_n$ $\;0\le nL^*-\sum_JW_J^0\le2\varrho_nT$ for large $n$, after enlarging $\varrho_n$. *(Lemma 1, and Lemma 5 for states that are optimal up to $1/K$.)*

## 6. Tails of the block values

**Lemma 7.** For $1\le J\le K$ let
$$U_J=\sup_\pi\bigl(m(\pi)-24T\,c(\pi)\bigr)^+ .$$
For every $p$ there is $C_p$, depending on $p$ and $f$ only, with
$$\mathbb P\Bigl(U_J>C\Bigl(\frac{T^{2+\varpi}}K+T^2\int_{I_J}f'^2\Bigr)\Bigr)\le C_pT^{-p\varpi}+\mathbb P(\Omega^c) ,$$
where $\Omega$ is the regular event of a density bounded by $\sup f+4$.

*Proof.* **Step 1, moments of the majorant.** In `thin_majorant` *(Lean)* the variable is $V=\sum_iw_iY_i$ with deterministic weights $w_i\ge0$, and each $Y_i$ is $K_c$ or $K_c^4$ for the constant $K_c$ of one cell. The constants come from `cell_charge` *(Lean)*. It has all moments, uniformly in $n$ and the density, so $\mathbb EY_i^p\le M_p$ for every $p$. The Lean proof bounds $\sum_iw_i$ by the right side of its mean bound. By convexity $\mathbb EV^p\le(\sum w_i)^p\max_i\mathbb EY_i^p$. So, with $A=1$ and the bracket $Q=T^2(\int_Wf+|W\cap\{f>0\}|)+T^{7/4}(\int|f'|+1)$,
$$(\mathbb EV^p)^{1/p}\le C_pQ,\qquad S(B;Z)\le V+24T\,n\int_W(H_B-f)^2\ \text{ for all }B. \tag{6.1}$$
$W$ must contain all points whose time $F$ is within $1/T$ of a time of $Z$.

**Step 2, another density.** We cannot use (6.1) for $f$ and $Z=I_J$. If $f$ is very small next to $I_J$, then $W$ is long. But $U_J$ depends on the observations in $I_J$ only. Let $\tilde f$ be a density in $H^1[0,1]$ with
$$\tilde f(\tfrac12+y)=f(z_{J-1}+y)\quad(0\le y\le1/K),$$
linear on the two intervals of length $1/(4K)$ next to $I=[\frac12,\frac12+\frac1K]$, and equal to a constant $\gamma$ on the rest. The total mass is affine in $\gamma$. It is one for
$$\gamma=\Bigl(1-\int_{I_J}f-\frac{f(z_{J-1})+f(z_J)}{8K}\Bigr)\Big/\Bigl(1-\frac5{4K}\Bigr),$$
and this tends to one as $K\to\infty$, uniformly in $J$. So $\gamma\in[\frac14,4]$ for large $K$. The configuration in $I_J$ under $f$, shifted, has the same law as the configuration in $I$ under $\tilde f$. (Map $x$ to $x-z_{J-1}$ on $I_J$ and to $-1$ elsewhere. The images of the two laws of one observation agree.) So $U_J$ has the same law as the same functional $\tilde U$ of a sample from $\tilde f$. (For $J=1$ and $J=K$ allow free cells at both ends in the definition of $U_J$. This only makes it larger.)

We have $\sup\tilde f\le\sup f+4$ and $\int|\tilde f'|\le\int|f'|+2(\sup f+4)$. Next to $I$ we have $\tilde f\ge\min(\gamma,4K\gamma y)$ at distance $y$. So points within time $1/T$ of $I$ have distance at most $\varrho=C(KT)^{-1/2}$. Let $W$ be the closed $\varrho$-neighbourhood of $I$. Then $|W|\le C/K$, because $(KT)^{-1/2}\le T^{-3/5}\cdot C\le C/K$. Since $T^{7/4}\le T^2/K$, $Q\le CT^2/K$.

**Step 3, extension.** Let $\pi$ be a state, moved to $I=[z,z']$. Extend it to a partition of $[0,1]$ that keeps all bins of $\pi$. This is part 3 of Lemma 5 for the three blocks $[0,z)$, $I$, $[z',1)$, with bins of length between $1/T$ and $2/T$ in the outer blocks. If $\pi$ has no bin there is nothing to prove, since $m(\pi)=0$. On the regular event for $\tilde f$, (4.2) bounds the cost of the bins that meet $W$ by
$$c(\pi)+C\,T^\varpi(T\varrho+1)+CT\int_I\tilde f'^2+CT\,\varrho\,K^2 .$$
The last term is the bias next to $I$, where $|\tilde f'|\le CK$. Now $T\varrho\le C(T/K)^{1/2}\le CT/K$ and $T\varrho K^2=CT^{1/2}K^{3/2}\le CT^{4/5}\le CT/K$. (This is where $K\le T^{1/5}$ is used.) In a full bin there is one up-crossing, and the gap inside a bin depends on the bin only. So (6.1) with $Z=I$ gives
$$m(\pi)\le V+24T\,c(\pi)+C\Bigl(\frac{T^{2+\varpi}}K+T^2\int_{I_J}f'^2\Bigr).$$
Finally $\mathbb P(V>T^{2+\varpi}/K)\le C_pT^{-p\varpi}$ by Markov's inequality. $\square$

**Lemma 8.** Let $0\le\eta\le\frac1{48}$. Then $|Y_J|\le\frac{2\eta}TU_J+2W_J^0$. So with
$$R_J=C\Bigl(\frac{T^{1+\varpi}}K+T\int_{I_J}f'^2\Bigr)$$
the events $\{|Y_J|>R_J\text{ for some }J\le K\}$ have summable probabilities.

*Proof.* $m(\pi)\le U_J+24Tc(\pi)$. Let $\pi$ be optimal for $W_J^\eta$ up to $\epsilon$. Then $W_J^\eta\ge c(\pi)-\frac\eta Tm(\pi)-\epsilon\ge W_J^0-\frac\eta Tm(\pi)-\epsilon$. So $Y_J\le\frac\eta Tm(\pi)+\epsilon$. If $Y_J\ge0$ then $c(\pi)\le W_J^0+\frac\eta Tm(\pi)+\epsilon$. With $24\eta\le\frac12$ this gives $m(\pi)\le2U_J+48T(W_J^0+\epsilon)$, hence $Y_J\le\frac{2\eta}TU_J+W_J^0+C\epsilon$. In the other direction let $\pi$ be optimal for $W_J^0$ up to $\epsilon$. Then $W_J^\eta\le W_J^0+\epsilon+\frac\eta Tm(\pi)$ and $m(\pi)\le U_J+24T(W_J^0+\epsilon)$. Let $\epsilon\to0$. For the last claim use Lemma 4 on $\Omega_n$ and Lemma 7 in each block. The regular event in Lemma 7 belongs to the density $\tilde f$, which is another one in each block. So the failure probabilities add up to at most $\mathbb P(\Omega_n^c)+K(C_pT^{-p\varpi}+C_Mn^{-3})$ with $M=\sup f+4$, by Lemma 3. Since $K\le n^{1/15}$, the last term is $O(n^{-2})$. Take $p$ so large that $KT^{-p\varpi}\le n^{-2}$. This needs $p\ge155$. (For summability alone $p\ge81$ is enough.) $\square$

The size of $p$ costs nothing, since `cell_charge` has all moments. For $\eta=0$ Lemma 4 is enough and no $p$ is needed.

**Good and bad blocks.** A block is *bad* if $\int_{I_J}f'^2>K^{-1/2}$. This is deterministic. There are at most $CK^{1/2}$ bad blocks. Their total length tends to zero, so $\int_{\rm bad}f'^2\to0$ and
$$\sum_{\rm bad}R_J\le C\bigl(T^{1+\varpi}K^{-1/2}+T\int_{\rm bad}f'^2\bigr)=o(T),\qquad
\sum_{\rm good}R_J^2\le C\Bigl(\frac{T^{2+2\varpi}}K+T^2K^{-1/2}\Bigr)\le CT^{19/10}. \tag{6.2}$$
This step is needed because $\int_{I_J}f'^2$ has no rate for a general $f\in H^1$.

## 7. Concentration

**Lemma 9.** Let $0\le\eta\le\frac1{48}$. There are numbers $c_n$ such that for every $\varepsilon>0$ the probabilities $\mathbb P(|\sum_JY_J-c_n|>\varepsilon T)$ are summable. The same holds for $\sum_JW_J^0$ with other numbers $c_n^0$.

*Proof.* Let $\bar Y_J=\max(-R_J,\min(R_J,Y_J))$. It is defined for configurations of any size, with the fixed $n$ in the cost. In the Poisson model with mean size $n$ the $\bar Y_J$ are independent (`independent_regions`). Let $c_n$ be the Poisson mean of $\sum_{\rm good}\bar Y_J$. Hoeffding's inequality and (6.2) give
$$\mathbb P_{\rm Pois}\Bigl(\Bigl|\sum_{\rm good}\bar Y_J-c_n\Bigr|>\varepsilon T\Bigr)\le2\exp\Bigl(-\frac{\varepsilon^2T^2}{2\sum_{\rm good}R_J^2}\Bigr)\le2\exp(-c\,\varepsilon^2T^{1/10}).$$
By `iid_transfer` the iid probability is at most $C\sqrt n$ times this. It is summable. Off the events of Lemma 8, $\bar Y_J=Y_J$ and the bad blocks contribute $o(T)$. For $W_J^0$ use Lemma 4 instead of Lemma 8. $\square$

No moment in the Poisson model is needed, only independence and the bound $R_J$. All moments are taken in the iid model, where Lean has them. Hoeffding's inequality is in Mathlib (`measure_sum_ge_le_of_iIndepFun` in `Probability/Moments/SubGaussian`).

**Proof of Theorem 3 (a).** $nL^*$ is within $o(T)$ of $c_n^0$ outside events of probability $q_n=O(n^{-2})$, by Corollary 6 and Lemma 9 for $\eta=0$. Always $0\le nL^*\le n\int(1-f)^2$, from the partition with one bin. So $\mathbb EnL^*=c_n^0+o(T)$. By `sharp_oracle_risk`, $c_n^0/T\to C_*\int(f|f'|)^{2/3}$. Use Borel and Cantelli. $\square$

## 8. The upgrade theorem

Two lemmas hold with probability close to one only. This is enough.

**Lemma 10.** Let $\Lambda,\varepsilon,\delta>0$. For large $n$, with probability at least $1-\delta$:

1. (small moving sets) Let $Z_n$ be deterministic unions of $o(T)$ intervals with $|Z_n|\to0$. Then $S(B;Z_n)\le\varepsilon T^2$ for all $B$ with $nL(B)\le\Lambda T$.
2. (few bins) There is $e_1=e_1(\varepsilon,\delta)>0$, not depending on $n$, such that for large $n$ any $4K$ bins of any $B$ of excess at most $e_1$ contain together at most $\varepsilon T^2$ up-crossings.

*Proof.* *1.* Use `thin_majorant` with $A=\min(1,\varepsilon/(48\Lambda))$ and with $W_n$ the closed set of points whose time is within $1/T$ of a time of $\bar Z_n$. It is enough that $|W_n\cap\{f>0\}|\to0$. Then the mean of $V$ is $o(T^2)$. Let $\mathrm{lo}>0$. If $f(y)\ge\mathrm{lo}$, then $f\ge\mathrm{lo}/2$ within a fixed distance of $y$, since $f$ is Hölder continuous. So for large $n$ the point $y\in W_n$ has distance at most $2/(\mathrm{lo}\,T)$ from $\bar Z_n$. The measure of these points tends to zero, since $Z_n$ has $o(T)$ components. In the uses below there are $O(K)$ components. The other points of $W_n\cap\{f>0\}$ lie in $\{0<f<\mathrm{lo}\}$, which has small measure.

*2.* Here $\Lambda=M+1$, where $nL^*\le MT$ with probability at least $1-\delta/8$ (`budget_tight`), and $e_1\le1$. `exists_good` *(Lean)* gives a finite set $K_0$ of intervals on which $f\ge\mathrm{lo}>0$, and then for each $\rho>0$ a finite set $G$ of intervals, each inside an interval of $K_0$, slopes $a_p$ with $|a_p|\ge c$, and
$$S(B;G^c)\le V+C_1eT^2,\qquad\mathbb EV\le\frac{\varepsilon\delta}{80}T^2,\qquad\sum_{p\in G}\int_p|f'-a_p|\le\rho c .$$
The intervals in $G$ and in $K_0$ need not be disjoint. The order of the choices is: $\Lambda$, $K_0$ and lo, $\delta_0$ from `sample_small`, $\rho\le\delta_0/32$, then $G,a_p,c,C_1$, then $e_1$ with $C_1e_1\le\varepsilon/10$, then $\varsigma$, then $\varrho$, then $n$. By Markov's inequality $S(B;G^c)\le\varepsilon T^2/5$ with probability at least $1-\delta/8$. Now let $p\in G$ and let $b$ be one of the $4K$ bins, $w=|b\cap p|$.

* $wT\le\varrho$. There are at most $4K|G|$ such parts. In time each meets at most $\varrho\sup f+2$ windows of length one. Together these are $o(T)$ windows.
* $wT>\varrho$ and $b\cap p$ is not inside the small set $D_n$ of `exists_slope_set` *(Lean)* (with $r=0$ and minimal length $\varrho/T$). Then $n\int_{b\cap p}(H-f)^2\ge\frac{c^2}{40}nw^3$, by the computation in section 3.6 of the count note. So $\sum(wT)^3\le40|G|\Lambda T/c^2$ and $\sum wT\le40|G|\Lambda T/(c\varrho)^2$. They meet at most $(\sup f+2/\varrho)\sum wT$ windows.
* $b\cap p\subset D_n$. The measure of $D_n$ is at most $32\rho\le\delta_0$. Use `sample_small` *(Lean)* on each interval of $K_0$.

The parts of the first two kinds meet at most $\varsigma T$ windows of length one in time, if $\varrho$ and then $n$ are large. Use `few_windows_loss` *(Lean)* on each interval of $K_0$. $\square$

**Theorem U.** Let $\mathcal A$ satisfy (A1), (A2) and (A3), and $s\in\mathbb R$. Suppose there is $e>0$ such that for all large $n$ there is an event of probability at least $\frac12$ on which
$$\mathcal A(B)\le sT^2\quad\text{for all full }B\text{ of excess at most }e .$$
Then for every $\varepsilon>0$ there is $e'>0$ such that almost surely for all large $n$
$$\mathcal A(B)\le(s+\varepsilon)T^2\quad\text{for all full }B\text{ of excess at most }e' .$$

The core is the following transfer to the blocks.

**Lemma 11.** Under the hypothesis, for every $\varepsilon>0$ there is $\eta\in(0,\frac1{400}]$ such that for large $n$, with probability at least $\frac14$, $\sum_JY_J\le\eta(s+\varepsilon)T$.

*Proof.* The following hold together with probability at least $\frac14$, for constants $\Lambda_0,\Lambda_1$ that depend on $f$ only: the hypothesis; $\Omega_n$; $nL^*\le\Lambda_0T$; $S(B)\le\Lambda_1T^2+24TnL(B)$ for all $B$ (`thin_majorant` for $Z=[0,1]$); Lemma 10 with $\Lambda=\Lambda_2$ below and $\varepsilon/8$ in place of $\varepsilon$.

*Step 1, the total cost.* Let $\pi_J$ be states with $c(\pi_J)-\frac\eta T\mathcal A(\pi_J)\le W_J^\eta+\frac1K$, and $\pi_J^0$ states with $c(\pi_J^0)\le W^0_J+\frac1K$. Write $c=\sum c(\pi_J)$ and $m=\sum m(\pi_J)$, and $c^0,m^0$ for the others. Let $B$ be the partition of Lemma 5 for $\pi_J$, and $B'$ its completion.

The bins of the $\pi_J$ that lie in $\mathcal W$ need not be bins of $B$. So take two more partitions. $B_{\rm even}$ is the partition of Lemma 5, part 3, for the states $\pi_J$ with $J$ even and $\pi_J^0$ with $J$ odd, where $E$ is the set of even blocks. $B_{\rm odd}$ is the same with even and odd exchanged. Each bin of each $\pi_J$ is a bin of one of them, and
$$nL(B_{\rm even})+nL(B_{\rm odd})\le c+c^0+2\varrho_nT .$$
All bins of $\pi_J$ are full. So
$$m\le S(B_{\rm even})+S(B_{\rm odd})\le2\Lambda_1T^2+24T(c+c^0+2\varrho_nT) .$$
Use the states $\pi_J^0$ in all blocks to get $m^0\le2\Lambda_1T^2+24T(2c^0+2\varrho_nT)$. Here $c^0\le nL^*+1\le(\Lambda_0+1)T$, so $m^0\le CT^2$. Compare $\pi_J$ with $\pi_J^0$:
$$c\le\sum_JW_J^0+2+\frac\eta T(m+m^0)\le nL^*+\eta C'T+24\eta c+2 .$$
With $\eta\le\frac1{400}$ we get $c\le CT$, and then $c\le nL^*+C''\eta T+2$. The constants $C',C''$ depend on $f$ only. This defines $\Lambda_2$, a bound for the losses of all partitions in this proof. By (5.1) $B$ and $B'$ have excess at most $2C''\eta$ for large $n$. Choose $\eta$ with $2C''\eta\le\min(e,e_1)$.

*Step 2, comparison.* The bins of $\pi_J$ that are bins of $B$ are full, so they are bins of $B'$. The other occupied bins of $B'$ lie in new bins of $B$ or in $\mathcal W$. By Lemma 10 their number is at most $\frac\varepsilon4T^2$. The bins of $\pi_J$ that are not bins of $B$ are at most $2K+S(B_{\rm even};\mathcal W)+S(B_{\rm odd};\mathcal W)\le\frac\varepsilon2T^2$. By (A1)
$$\sum_J\mathcal A(\pi_J)\le\mathcal A(B')+\tfrac{3\varepsilon}4T^2\le\bigl(s+\tfrac{3\varepsilon}4\bigr)T^2 .$$
By Lemma 1 and (5.1)
$$\sum_JW_J^0\le nL^*\le nL(B)\le c+\varrho_nT .$$
Subtract $\sum W_J^\eta\ge c-\frac\eta T\sum\mathcal A(\pi_J)-1$. This gives $\sum_JY_J\le\varrho_nT+1+\eta(s+\frac{3\varepsilon}4)T$. $\square$

*Proof of Theorem U.* Take $\eta$ from Lemma 11. By Lemma 9 the event $|\sum Y_J-c_n|\le\varepsilon\eta T$ has probability at least $\frac78$ for large $n$. It meets the event of Lemma 11. So $c_n\le\eta(s+2\varepsilon)T$. Again by Lemma 9, and by Borel and Cantelli, almost surely $\sum Y_J\le\eta(s+3\varepsilon)T$ for all large $n$. Let $B$ be full with excess at most $e'=\varepsilon\eta$. By Lemma 1 and Corollary 6
$$\frac\eta T\mathcal A(B)\le nL(B)-\sum_JW^\eta_J\le e'T+\Bigl(nL^*-\sum_JW_J^0\Bigr)+\sum_JY_J\le\varepsilon\eta T+2\varrho_nT+\eta(s+3\varepsilon)T .$$
So $\mathcal A(B)\le(s+5\varepsilon)T^2$ for large $n$. $\square$

**Remark.** The hypothesis is needed with one fixed probability. So all regions and constants in the applications can be fixed once. The order of quantifiers that caused trouble in the weak version (regions that depend on $\delta$) does not matter here.

## 9. Proofs of the theorems

Bins that cross an end of a block do not enter $\mathcal A(B)$. There are at most $K=o(T^2)$ of them. This also changes $s$ in the hypothesis of Theorem U by $o(1)$, so all constants $s$ below contain an additional $\varepsilon$. All statements for full partitions pass to all partitions by completion. A sample is regular almost surely.

**Up-crossings.** `ups_limit` *(Lean)* gives the hypothesis of Theorem U for $\mathcal A=S$ with $s=\kappa I+\varepsilon$, and for $\mathcal A=-S$ with $s=-\kappa I+\varepsilon$. This is Theorem 3 (b).

**Contents of the completion.** `completed_borel` *(Lean)* gives the hypothesis for $\mathcal A=\pm\sum_b(\mathbf 1\{b\text{ has }k\text{ observations}\}-p_k)$ with $s=\varepsilon$. So for each $k$ almost surely $|D_k(B')-p_kS(B)|\le2\varepsilon T^2$ for all $B$ of small excess.

**Lower bound.** `ups_lower` *(Lean)* gives $s=-c_f+\varepsilon$ for $\mathcal A=-S$. So almost surely $S\ge\frac12c_fT^2$ for all $B$ of small excess. With this the contents law does not use $\kappa$.

**The deficit for the oracle.** Let $\varepsilon>0$. `contacts_card` and `card_gain` *(Lean)* are statements for every sample. With $g=f$ and $\tau=\tau_n$ they give, for all near fits,
$$S(B)-m(B)\le S(B;G^c)+2\,\mathrm{weak}_\beta(B)+S(B;D_n\cap K_0)+6|G|+\frac{4nL(B)}M+2T+\frac{2n^3\tau_n}{c_1}. \tag{9.1}$$
Here $K_0$ is the finite set of intervals in `exists_good`, and the counts in $K_0$ are sums over these intervals, which may overlap. So Theorem U is used for each interval with $\varepsilon/|K_0|$. $\mathrm{weak}_\beta$ counts the up-crossings in $K_0$ that are not $\beta$-robust, and $D_n$ is a deterministic set of small measure. There is no term with chosen windows, since the slope error of the pilot is zero. The last four terms are $o(T^2)$ almost surely, by Theorem 3 (a) and $\tau_n=o(n^{-7/3})$. Each of the first three is a count of the main example. (For $\mathrm{weak}_\beta$ use the larger count with $Y\in(-2\beta,0]$ or $Y\in(-1,-1+2\beta]$, which satisfies (A2).) `exists_good`, `sample_robust` and `sample_small` *(Lean)* give the hypothesis of Theorem U with $s=\varepsilon$, if the constants are chosen for failure probability $\frac12$. So almost surely $S-m\le10\varepsilon T^2$ for all near fits and large $n$.

**Theorem 1.** The count follows from the up-crossings and the deficit. For the contents use $|D_k(B)-D_k(B')|\le2(S-m)$, the lower bound for $S$, all $k\le k_0$, and `scheffe` *(Lean)*. Take the intersection over rational $\varepsilon$ and all $k$. $\square$

**Theorem 2.** Fix a sample path in the almost sure events, which concern the sample only. The rest is deterministic. (P$'$), Theorem 3 (a) and `PilotNear.attain` *(Lean)* give excess $e_n\to0$ for all near fits to $g_n$. So the statements on up-crossings, on the completion and on the lower bound apply. For the deficit (9.1) has one more term. By `bad_pieces` *(Lean)* and (D) it is the number of up-crossings in at most $\varsigma_nT$ windows of length one in time, where $\varsigma_n\to0$ along the path. The windows depend on the pilot. So we need:

*Claim.* For every $\varepsilon$ there is $\varsigma>0$ such that almost surely for all large $n$, for all $B$ of small excess, any $\varsigma T$ windows in $K_0$ contain at most $\varepsilon T^2$ up-crossings.

*Proof.* Take one interval $q\in K_0$ at a time, with $\varepsilon/|K_0|$ in place of $\varepsilon$. Use the windows $\{x\in q:TF(x)\in[j,j+1]\}$, $0\le j\le T$. For a finite set $\mathcal S$ of windows let $Z_{\mathcal S}$ be its union, and $a_{\mathcal S}(b)=1$ if the bin $b$ has an up-crossing in $Z_{\mathcal S}$, otherwise $0$. For a price $\lambda>0$ and a block $J$ let
$$\mathcal A_J(P)=\max_{\mathcal S}\Bigl(\sum_{b\in P}a_{\mathcal S}(b)-\lambda T|\mathcal S|\Bigr).$$
Each sum satisfies (A1), (A2) and (A3). The maximum is over finitely many $\mathcal S$ and includes the empty set, so $\mathcal A_J$ satisfies them too.

*Hypothesis of Theorem U.* With probability $\frac12$ the following holds for all $B$ of small excess: $S\le CT^2$, and any $\varsigma_0T$ windows contain at most $\varepsilon T^2$ up-crossings, by `ups_limit` and `few_windows_loss` *(Lean)*. Take $\lambda=C/\varsigma_0$. Let $\mathcal S_J$ attain the maximum in block $J$ and let $\mathcal S=\bigcup_J\mathcal S_J$. Then $\sum_J\mathcal A_J\le S(B;Z_{\mathcal S})-\lambda T|\mathcal S|$. If $|\mathcal S|\le\varsigma_0T$, this is at most $\varepsilon T^2$. Otherwise it is at most $CT^2-\lambda\varsigma_0T^2=0$. So almost surely $\sum_J\mathcal A_J\le2\varepsilon T^2$.

*Use.* Any $\varsigma T$ windows are covered by a set $\mathcal S$ of at most $2\varsigma T$ windows of the grid. In block $J$ use only the windows of $\mathcal S$ that meet this block. Since $f\ge\mathrm{lo}>0$ on $q$, a window has length at most $1/(\mathrm{lo}\,T)<1/K$ for large $n$, so it meets at most two blocks. Hence
$$S(B;Z_{\mathcal S})\le\sum_J\mathcal A_J+2\lambda T|\mathcal S|+K\le2\varepsilon T^2+4\lambda\varsigma T^2+K .$$
Here $K$ counts the bins that cross ends of blocks. For $\varsigma=\varepsilon/(4\lambda)$ and large $n$ this is at most $4\varepsilon T^2$. $\square$

*Lean:* `winCount`, `isCount_win`, `total_win_le`, `ups_win_le` and `windows_ae`. An older version of this proof used $\sum_j(S_j-\lambda T)^+$ and a separate bound for the windows at the ends of blocks. The maximum needs neither.

The rest is as for Theorem 1. $\square$

The pilots may depend on the data in any way. One exceptional set serves all pilots that satisfy the conditions with the same sequence $(r_n)$, because $D_n$ depends on $r_n$.

**What this does not give.**

1. *Cross-validation.* **Closed later** by `cvSpline_close_ae` and `data_driven_ae` in [SplineSure](../lean/SplineSure.lean). The rest of this item is the state before that. `cvSpline_risk` gives $n^{2/3}\mathbb E\|\hat g-f\|^2\to0$ without a rate. This is (P$'$) in probability only. So Theorem 2 does not yet cover the rule in `cv_contents`. One needs concentration of $\|\hat g_j-f\|^2$ and of the cross-validation scores for all numbers of knots $j$. The scores are quadratic in local counts, so the tool of Lemma 9 may work for large $j$. I have not worked this out. Small $j$ and the choice of the rule need an own argument. I would treat this as a separate project. The slopes are not a problem: in Lean `spline_pathClose` derives `PathClose` from $n^{1/3}\|g_n-f\|\to0$ along the sequence, for linear splines on between $T/2$ and $2T$ cells. `cvSpline_ae` states both laws on almost every sequence with this limit. So only the almost sure limit $n^{2/3}\|\hat g-f\|^2\to0$ is missing.
2. *Condition (P)* of [attainment.md](attainment.md) ($\|g'-f'\|\to0$ without a rate for $\|g-f\|$) is not covered, also not in probability in Lean. So the kernel pilots with $b=cn^{-1/5}$ there do not follow from Theorem 2. For a kernel pilot one must check (P$'$) almost surely. That note proves (P) and (D) almost surely, and only the mean version of (P$'$), for $f\in H^s$, $s>1$.
3. *Rates.* Theorem U has no rate for $\varepsilon$. The summable probabilities concern the block values only.
4. *The whole line.* Not considered.

## 10. The older note

[count-almost-sure.md](count-almost-sure.md) proves the same law for the oracle under inputs that were then drafts. I read it for reusable parts. I did not referee it completely, and I did not find a false step in what I read.

* Part A uses independence of local bounds in the Poisson model and twelfth moments. The idea is sound and is used here in Lemma 9. Its envelopes come from a subdivision that is not the one in Lean. Lemma 7 replaces them.
* Part B samples a random place for a fixed path, takes limits of the fitted curve in a Skorokhod representation and identifies them by uniqueness of a Brownian ground state. The Lean proof avoids all of this. It would need closed random sets and path space limits that Mathlib lacks. Theorem U makes part B unnecessary, because the constant and the uniqueness enter through `ups_limit`.
* Its tolerance is $\eta_nn^{-3}$. The deficit argument allows $o(n^{-7/3})$. It has no contents law and no pilots.

## 11. Lean packages

Sizes are guesses, by comparison with the files of `SharpCount` (for example the ten `Deficit*` files have 1660 lines).

| | Package | Content | Uses | Lines |
|---|---|---|---|---|
| S1 | Infinite sequence | law of $X^{(n)}$ under `infinitePi`, Borel and Cantelli for sets that need not be measurable | `infinitePi_map_restrict`, `ae_eventually_notMem` | 150 |
| S2 | States | full bins, (3.1), completion in a block, counts, Lemma 1 | `Completion*` | 400 |
| S3 | Shift | (A2) for the counts used, Lemma 2 | pattern of `FreeMeas` | 450 |
| S4 | Regular event | Lemmas 3 and 4 | `Count/Bernstein` or Mathlib | 300 |
| S5 | Paste | Lemma 5, Corollary 6 | S2, S4 | 500 |
| S6 | Moments | `thin_majorant` with $p$-th moments | `ThinTree`, `cell_charge` | 250 |
| S7 | Local tail | Lemmas 7 and 8, the density $\tilde f$, equality of laws | S3 to S6 | 550 |
| S8 | Concentration | (6.2), Lemma 9, Theorem 3 (a) | `independent_regions`, `iid_transfer`, Hoeffding | 350 |
| S9 | Moving sets, few bins | Lemma 10 | `ThinTree`, `exists_good`, `few_windows_loss`, `sample_small` | 400 |
| S10 | Theorem U | Lemma 11 and the conclusion | all above | 400 |
| S11 | Oracle | up-crossings, contents, deficit, Theorem 1 | `ups_limit`, `completed_borel`, `contacts_card` | 350 |
| S12 | Pilots | the claim on windows, Theorem 2 | `bad_pieces`, `PilotNear.attain` | 250 |

All packages are done. S11 and S12 are the files `Final*.lean`. The rest of this section is the plan as it was written before the proofs.

Total about 4300 lines. S1, S2, S4, S6 and S9 can start at once. The largest risk is S5 and S7 (many cases at the ends of blocks). S3 is routine but long, because independence needs measurability with respect to the counts in $I_J$.

**Moments needed.** All moments of the cell constants, through `cell_charge`. With $\varpi=1/25$ this means $p=155$ in Lemma 8, so moment 620 of the cell constants. No other input needs more than its mean.

**A first milestone.** S1, S2, S4, S5 and the part of S3 and S8 for $\eta=0$ give the almost sure sharp oracle loss (Theorem 3 (a)). This needs neither S6 nor S7 and tests the block method.
