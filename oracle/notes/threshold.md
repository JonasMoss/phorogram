# The threshold for the number of bins

$f\in H^1[0,1]$ is a density that is not uniform. $T=n^{1/3}$. $L(H)=\int_0^1(H-f)^2$. Histograms have finitely many real knots in $[0,1]$ and empirical bin masses. $|B|$ is the number of bins of the partition $B$, empty bins included. $L_*$ is the infimum of $L$ over all histograms of the sample. $L_K$ is the infimum over histograms with at most $K\ge1$ bins.

**Status.** All parts are verified in Lean, without `sorry` and with the three standard axioms only. The final theorems are `bin_threshold` and `threshold_iff` in [Threshold/Final.lean](../lean/Threshold/Final.lean). The proof of (b) on paper is below. A second agent read it before the formalization and recomputed the constants. No human has read it.

| Part | Lean |
|---|---|
| (a) | `bins_enough` in [Threshold/Enough.lean](../lean/Threshold/Enough.lean) |
| (b) | `bins_not_enough` in [Threshold/Final.lean](../lean/Threshold/Final.lean), with probability $1-C/n^2$ in `bins_not_enough_sure`, almost surely in `bins_not_enough_ae`. The linear density with a rate is on paper in [tolerance.md](tolerance.md) |
| (c) | `count_many` in [Threshold/Enough.lean](../lean/Threshold/Enough.lean), from `h1_lower_probability`. The sharp constant is `oracle_sharp_count` |

## 1. The theorem

*With probability tending to one* always means: for every $\delta>0$ and all large $n$ there is a measurable event whose complement has probability at most $\delta$, on which the claim holds (`WHP`). The claims are about all partitions at once, and the set of samples on which they hold is not known to be measurable. A set with outer measure close to one can have a complement with outer measure close to one. So the measurable event is part of the statement.

**Theorem.** Let $f$ be as above.

* *(a)* If $K_n/n^{1/3}\to\infty$, however slowly, then for every $\delta>0$, with probability tending to one, some histogram with at most $K_n$ bins has loss at most $(1+\delta)L_*$.
* *(b)* For every $\lambda$ there is $\eta>0$, which depends on $f$ and $\lambda$ only, such that with probability tending to one every histogram $H$ with at most $\lambda n^{1/3}$ bins has $L(H)\ge(1+\eta)L_*$.
* *(c)* There is $c>0$ such that with probability tending to one the following holds. The least number of occupied bins that occurs within every positive tolerance of $L_*$ is at least $cn^{2/3}$.

The number in (c) is `loCount`. An exact minimizer over free knots often does not exist. If there is one, it has at least `loCount` occupied bins.

The proof of (b) gives more. The complement of the event has probability at most $C/n^2$ (`Sure`). So (b) also holds almost surely for all large $n$ when the samples are the first $n$ terms of one sequence (`Sure.ae`).

**Corollary** (`threshold_iff`)**.** Let $K_n\ge1$ be integers. Then $K_n/n^{1/3}\to\infty$ if and only if for every $\delta>0$, with probability tending to one, $L_{K_n}\le(1+\delta)L_*$. In short, $L_{K_n}/L_*\to1$ in probability if and only if $K_n/n^{1/3}\to\infty$.

*Proof.* There is $a>0$ with $L_*\ge an^{-2/3}$ outside events of probability $C/n^2$ (`oracle_floor`). So the ratio is defined there, and it is at least one. "If" the bins grow faster than $n^{1/3}$, use (a). For the other direction suppose that $K_n/n^{1/3}$ does not tend to infinity. Then there are a finite $\lambda$ and an infinite set $N$ with $K_n\le\lambda n^{1/3}$ for $n\in N$. Take $\eta$ from (b) for this $\lambda$. For large $n\in N$ there is an event of probability at least $2/3$ with $L_*>0$ and $L_{K_n}\ge(1+\eta)L_*$. If $L_{K_n}\le(1+\eta/2)L_*$ held with probability tending to one, the two events would meet for large $n\in N$. That is impossible. $\square$

So along $N$ the ratio is at least $1+\eta$ with probability tending to one. Nothing is claimed for $n\notin N$. If $K_n/n^{1/3}$ is unbounded but does not tend to infinity, the ratio tends to one along some subsequences and stays above $1+\eta$ along others.

The final theorem in Lean, with `h : H1Density f` and `hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1`:

```lean
theorem bin_threshold :
    (∀ K : ℕ → ℕ, Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop → ∀ δ : ℝ, 0 < δ →
      WHP f fun n X => ∃ C : Bins, FreePartition C ∧ C.card ≤ K n ∧
        histLoss f X C ≤ (1 + δ) * oracleLoss f X) ∧
    (∀ l : ℝ, ∃ η : ℝ, 0 < η ∧ WHP f fun n X => ∀ C : Bins, FreePartition C →
      (C.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) → (1 + η) * oracleLoss f X ≤ histLoss f X C) ∧
    ∃ c : ℝ, 0 < c ∧ WHP f fun n X => c * (n:ℝ)^(2/3:ℝ) ≤ loCount f X
```

## 2. Notation and the plan for (b)

$F$ is the distribution function of $f$. The *gap* of a partition $B$ is
$$g_B(x)=n\Bigl(P_n[0,x)-\int_0^xH_B\Bigr)\qquad(\texttt{gap}).$$
It is $0$ at the knots, does not increase between observations, and jumps up by one at each observation. $\mathrm{ups}_B(I)$ is the number of observations $X_i\in I$ with $g_B(X_i)\in(-1,0]$ (`ups`). For real $b$ let $\mathrm{ups}^b_B(I)$ be the number of $X_i\in I$ with $g_B(X_i)\in(bT-1,bT]$. So $\mathrm{ups}=\mathrm{ups}^0$. $B$ has *excess* $e$ if $nL(H_B)\le nL_*+eT$ (`Excess`).

**Proposition A.** For every $\lambda'\ge1$ there is $e>0$ such that for all large $n$, on an event of probability at least $1/2$, every $B$ with excess $e$ has more than $\lambda'T$ bins.

**Proposition B.** Let $e$ belong to $\lambda'=2\max(\lambda,1)$ in Proposition A. Then outside events of probability $C/n^2$ every $B$ with $|B|\le\lambda T$ has $nL(H_B)\ge nL_*+\frac e{16}T$.

Proposition B gives (b). There is $M>0$ with $nL_*\le MT$ outside events of probability $C/n^2$ (step 4 of section 4). So $\eta=e/(16M)$ works.

**Why two parts.** Proposition A uses remainders with small mean and Markov's inequality. So its $e$ depends on the allowed probability of failure. Taken alone it does not give one $\eta$ with probability tending to one. Proposition B repairs this. It uses a price per bin and the concentration of sums over long blocks.

**Idea of Proposition A.** A curve of bounded energy passes the levels $bT$ and $-bT$ almost as often as the level $0$, if $b$ is small. This holds in almost all short cells, for all curves at once. Suppose that $B$ has few bins. Then most cells lie well inside one bin. Where $f'$ is close to a slope $a\ne0$, an observation at the level $-\operatorname{sign}(a)bT$ gives a split with a fixed gain. A small excess allows this in few cells only. So in almost all cells one of the two levels is not passed, and there are few passes of level $0$. But every $B$ of small excess has at least $c_1T^2$ of them.

## 3. Proof of Proposition A

### 3.1 The unit statement

Let $N_b(u)$ be the number of up-crossings of $u+b$ by the compensated Poisson path with jumps $\varepsilon$ on $[0,1]$ (`unitUps ε 0 τ (fun t => u t + b) univ`).

**Lemma 1 (shifted levels).** For $\delta,\nu>0$ there are $b_0,\varepsilon_0>0$ such that for $\varepsilon<\varepsilon_0$, outside an event of probability at most $\nu$,
$$|\varepsilon N_b(u)-\varepsilon N_0(u)|\le\delta\qquad\text{for all }u\text{ with energy at most one and all }|b|\le b_0 .$$

*Proof.* Apply `level_event` with $\delta/2$ and $\nu$. It gives $\theta>0$, a mesh $m$ and one good event. On this event each $u$ has a number $c(u)$, the quantity `edge` of its rounding, with $c(u)-\delta/2\le\varepsilon N_{\theta,b}(u)$ and $\varepsilon N_b(u)\le c(u)+\delta/2$ for all $|b|\le b_0:=\mathtt{width}\,m/4$. Here $N_{\theta,b}\le N_b$ counts the robust up-crossings (`unitUps_anti`). So all $\varepsilon N_b(u)$ with $|b|\le b_0$ lie in one interval of length $\delta$. The roundings exist by `exists_rounded_strong`. $\square$

### 3.2 One cell

Fix $w\in(0,1]$ and $h=w^8/T$. A *cell* is a set $\{x:F(x)\in(p,p+h]\}$. Then $\sqrt{nh}=Tw^4$.

**Lemma 2 (quiet cells).** Let $b_0$ and $\varepsilon_0$ belong to $\delta=w^5$, $\nu=w^8$ in Lemma 1, and let $1/(Tw^4)<\varepsilon_0$. For each cell there is an event of probability at most $Cw^8$, with a universal $C$, such that outside it the following holds for every $B$ whose curve has energy at most one on the cell and for every $b$ with $0<b\le b_0w^4$. If $\mathrm{ups}^b_B(\text{cell})=0$ or $\mathrm{ups}^{-b}_B(\text{cell})=0$, then $\mathrm{ups}_B(\text{cell})\le Tw^4\cdot w^5$.

*Proof.* `window_gap` gives $u$ of energy at most one on $[0,1]$ such that the path of the cell minus $u$ is $g_B/(Tw^4)$ at the points of the cell. By `cell_ncard`, $\mathrm{ups}^{\pm b}_B(\text{cell})=N_{\pm b/w^4}(u)$ with $\varepsilon=1/(Tw^4)$. If one of them is zero, then $\varepsilon N_0(u)\le w^5$ by Lemma 1. The probability passes from the Poisson path to the sample by `cell_failure`. $\square$

The event does not depend on $b$.

### 3.3 The sum over the cells

Let $[l,r]$ be an interval with $f\ge lo>0$. Cut the times $(F(l),F(r)]$ into cells with the times $(p_j,p_j+h]$, $p_j=F(l)+jh$. The last piece may be shorter than $h$. It is not a full cell, and nothing is assumed about it.

**Lemma 3 (few cells).** There is a universal $C$ with the following property. Let $D,\Lambda\ge0$, $L=\Lambda/lo$ and $Tw^4\ge1$. There is $R'\ge0$ with $ER'\le C(1+L+D)wT^2$ such that almost surely, for all $B$ with $n\int_l^r(H_B-f)^2\le\Lambda T$ and all sets $J$ of at most $DT$ full cells, $\sum_{j\in J}\mathrm{ups}_B(\text{cell }j)\le R'$.

*Proof.* The curve has energy at most $LT$ on the interval (`interval_energy`). Let $e_j$ be its energy on cell $j$, so $\sum e_j\le LT$ (`energy_cells`). `cell_bounds` with $A=w^{-3}$ gives $\mathrm{ups}_B(\text{cell }j)\le Tw^4(Q_j+Cw^{-3}e_j+w^6V_j)$, where $Q_j,V_j\ge0$ do not depend on $B$, and $EQ_j^4,EV_j\le C$. By `split_fourth`, $Q_j\le w^{-2}+w^6Q_j^4$. Sum over $J$, and extend the sums of $Q_j^4$ and $V_j$ to all $N\le T/w^8$ cells:
$$R'=Tw^4\Bigl(\frac{DT}{w^2}+w^6\sum_{j<N}(Q_j^4+V_j)+\frac{C}{w^3}LT\Bigr),\qquad ER'\le Dw^2T^2+2Cw^2T^2+CLwT^2 .\quad\square$$

**Lemma 4 (few quiet up-crossings).** Let $lo,\Lambda,D,\delta>0$. There are $w\in(0,1]$ and $b_1>0$, which depend on these four numbers only, such that for every such interval $[l,r]$ and all large $n$ there is $R\ge0$ with $ER\le\delta T^2$ and the following property. Almost surely, for all $B$ with $n\int_l^r(H_B-f)^2\le\Lambda T$, all sets $S\subset[0,1]$, all $b\in(0,b_1]$ and all sets $J$ of at most $DT$ cells: suppose that each full cell $j\notin J$ does not meet $S$, or has $\mathrm{ups}^b_B=0$, or has $\mathrm{ups}^{-b}_B=0$. Then $\mathrm{ups}_B((l,r]\cap S)\le R$.

*Proof.* Let $U$ be the union of the cells in $J$. Apply `grid_sum` with no exceptional cells to $Z(I)=\mathrm{ups}_B(\{x\in S\setminus U:F(x)\in I\})$, with the good events of Lemma 2 and $b_1=b_0w^4$. $Z$ is additive and at most the number of up-crossings with time in $I$. It is zero on each cell in $J$ and on each cell that does not meet $S$. On the other cells of energy at most one it is at most $Tw^4w^5$ on the good event, by Lemma 2. So $Z(\text{all})\le R_0$ with $ER_0\le C(1+L)wT^2$. The cells in $J$ add at most $R'$ of Lemma 3.

The last, shorter piece needs no quietness. It lies in the window $(F(r)-h,F(r)]$ of full length, which need not be a cell of the partition. `cell_bounds` bounds the up-crossings of this window by $Tw^4(Q+Cw^{-3}e+w^6V)$, where $e\le LT$ is the energy on it and $EQ,EV\le C$. The mean is at most $2CTw^4+CLwT^2\le C(2+L)wT^2$, since $T\ge1$. This term is already a part of $R_0$ in `grid_sum`. Take $R=R_0+R'$ and $w$ with $2C(1+L+D)w\le\delta$. $\square$

`grid_sum` holds for every $w$. `spot_sum` chooses its own $w$, so it cannot be used here.

### 3.4 The gain of a split

Let $hi\ge1$ be a bound for $f$ on $[0,1]$.

**Lemma 5 (gain).** Let $\beta=[x_0,x_1)$ be a bin of $B$ with $\int_\beta|f'-a|\le\frac{|a|}4|\beta|$ and $|a|\ge c>0$ (`NearSlope`). Let $X_i\in\beta$ have distance at least $\rho_0=w^8/(hi\,T)$ from both ends of $\beta$. Suppose that $g_B(X_i)\in(-bT-1,-bT]$ if $a>0$, and $g_B(X_i)\in(bT-1,bT]$ if $a<0$. If $bT\ge2$ and $b+1/T\le cw^{16}/(4hi^2)$, then the split of $\beta$ at $X_i$ lowers $nL$ by at least $\frac{bc}8|\beta|T$.

*Proof.* Let $v=|g_B(X_i)|/n$. Then $b/(2T^2)\le v\le(b+1/T)/T^2\le|a|\rho_0^2/4$. The fitted minus the empirical distribution function at $X_i$ is $-g_B(X_i)/n=\operatorname{sign}(a)v$. By `Dens.gain_small` the loss falls by at least $|\beta|v|a|/4\ge|\beta|bc/(8T^2)$. Multiply by $n=T^3$. $\square$

Splits of different bins do not interact. The new partition has loss at least $L_*$. So if $B$ has excess $e$ and each bin of $E^+\subset B$ can be split as in Lemma 5, then
$$\sum_{\beta\in E^+}|\beta|\le\frac{8e}{bc}\qquad(\texttt{gains\_le},\ \texttt{split\_patch}).\tag{1}$$

### 3.5 The constants, in order

1. $c_1$ from `ups_lower`: for large $n$, with probability at least $7/8$, every $B$ of excess $c_1$ has $\mathrm{ups}_B[0,1]\ge c_1T^2$. This is the only place in Proposition A where $f$ must not be uniform.
2. $M_1$ from `budget_tight`: $nL_*\le M_1T$ with probability at least $7/8$. $\Lambda=M_1+1$. $hi$ from `exists_max`.
3. The finite family $\mathcal K$ of closed intervals from `exists_good` with $\varepsilon=c_1/64$. $f>0$ on each of them, so $f\ge lo>0$ on all of them.
4. $D=3\lambda'+5$.
5. $w$ and $b_1$ from Lemma 4 with $\delta=c_1/(64|\mathcal K|)$, and the remainders $R_q$, $q\in\mathcal K$.
6. $\rho=w^8/(32hi)$. Then `exists_good` gives finitely many closed intervals $p\in G$ with slopes $a_p$, and $c>0$, $C_G\ge0$, such that each $p$ lies in some $q\in\mathcal K$, $|a_p|\ge c$, $\sum_p\int_p|f'-a_p|\le\rho c$, and for large $n$ there is $V\ge0$ with
$$\mathrm{ups}_B\bigl([0,1]\setminus\textstyle\bigcup G\bigr)\le V+C_GeT^2\quad\text{for all }e\text{ and all }B\text{ of excess }e,\qquad EV\le\tfrac{c_1}{64}T^2 .\tag{2}$$
7. $b=\min(b_1,\,cw^{16}/(8hi^2))$.
8. $e=\min\bigl(1,\ c_1,\ c_1/(8(C_G+1)),\ bcw^8/(8hi)\bigr)$.
9. $n$ large.

By Markov's inequality, $V\le c_1T^2/8$ and $\sum_qR_q\le c_1T^2/8$, each with probability at least $7/8$. So the four events hold together with probability at least $1/2$.

### 3.6 The exceptional cells

Work on these four events. Suppose that $B$ has excess $e$ and at most $\lambda'T$ bins. Fix $q=[l,r]\in\mathcal K$. The positions of a cell form an interval of length at least $\rho_0=w^8/(hi\,T)$, and different cells are disjoint. So a set of measure $m$ contains at most $m\,hi\,T/w^8$ cells.

By `Dens.exists_calm` each $p\in G$ has a measurable set $O_p$ with $|O_p|\le\frac{32}c\int_p|f'-a_p|$, such that $\int_I|f'-a_p|\le\frac{|a_p|}8|I|$ for every interval $I\subset p$ with $I\not\subset O_p$. So $\sum_p|O_p|\le32\rho$.

Let $J$ be the set of full cells in $q$ of one of these five kinds.

1. *Cells close to a knot.* Some knot $\kappa$ of $B$ (with $0$ and $1$) has $F(\kappa)\in(p_j-h,p_j+2h]$. Each knot does this for at most three $j$. So there are at most $3(\lambda'T+1)\le(3\lambda'+1)T$.
2. *Cells that contain an endpoint of some $p\in G$.* At most $2|G|\le T$.
3. *Cells inside a bin of $E^+$*, where $E^+$ is the set of bins $\beta\in B$ that lie in some $p\in G$ and satisfy the hypotheses of Lemma 5 with $a=a_p$. By (1) at most $\frac{8e}{bc}\cdot\frac{hi\,T}{w^8}\le T$.
4. *Cells inside $O_p$ for some $p\in G$.* At most $32\rho\,hi\,T/w^8=T$.
5. *Cells inside $\beta\cap p$, where $p\in G$ and $\beta\in B$ with $\beta\not\subset p$ and $\beta\cap p\not\subset O_p$.* Such a bin contains an endpoint of $p$, so there are at most two for each $p$. On $I=\beta\cap p$ the slope is close to $a_p$, and $H_B$ is constant. By `slope_loss`, $c^2|I|^3/32\le\int_I(f-H_B)^2\le\Lambda/T^2$. So $|I|\le(32\Lambda/c^2)^{1/3}T^{-2/3}$, and all these cells together are at most $2|G|(32\Lambda/c^2)^{1/3}\frac{hi}{w^8}T^{1/3}\le T$.

So $|J|\le(3\lambda'+5)T=DT$.

**Every other full cell is quiet or misses $S=\bigcup G$.** Let $j\notin J$ meet some $p\in G$. By 2 the cell lies in $p$. By 1 it contains no knot, so it lies in one bin $\beta$. By 4, $\beta\cap p\not\subset O_p$. So by 5, $\beta\subset p$, and then $\int_{\beta}|f'-a_p|\le\frac{|a_p|}8|\beta|$. By 3, $\beta\notin E^+$. Let $X_i$ be an observation in the cell and $\kappa$ an end of $\beta$. By 1, $|F(X_i)-F(\kappa)|\ge h$, so $|X_i-\kappa|\ge h/hi=\rho_0$. For large $n$ we have $bT\ge2$ and $1/T\le cw^{16}/(8hi^2)$. So the only hypothesis of Lemma 5 that can fail is the one on $g_B(X_i)$. Hence $\mathrm{ups}^{-b}_B(\text{cell})=0$ if $a_p>0$, and $\mathrm{ups}^{b}_B(\text{cell})=0$ if $a_p<0$.

**End of the proof.** The loss on $q$ is at most $L(H_B)$ (`loss_interval`), and $nL(H_B)\le(M_1+1)T=\Lambda T$. Lemma 4 gives $\mathrm{ups}_B(q\cap\bigcup G)\le R_q$. Almost surely no observation is an endpoint of $q$ (`ae_ne`). With (2),
$$\mathrm{ups}_B[0,1]\le V+C_GeT^2+\sum_qR_q\le\tfrac38c_1T^2<c_1T^2 .$$
This contradicts item 1 of section 3.5. So every $B$ of excess $e$ has more than $\lambda'T$ bins. $\square$

## 4. Proof of Proposition B

Let $e$ belong to $\lambda'=2\max(\lambda,1)$ in Proposition A. The price of a bin is $\theta=e/\lambda'$. Let $v=1/T$ and $q=n^{1/75}$. Let $0=z_0<\dots<z_K=1$ be the ends of the equal blocks, $K=\lfloor n^{1/15}\rfloor$ (`ends`, `blockNum`). For large $n$ the blocks are at least $4v$ long (`ends_eventually`). For a bin $\beta$ with $N(\beta)$ observations let $\mathrm{cost}(\beta)=n\int_\beta\bigl(f-\frac{N(\beta)}{n|\beta|}\bigr)^2$ (`binCost`). The **pinned value** of block $J$ is
$$Y_J=\inf_P\sum_{\beta\in P}(\mathrm{cost}(\beta)+\theta),$$
where $P$ runs over all finite partitions of $[z_J,z_{J+1})$ into bins (`PartOn`). `RegSample` is the event that $(N(I)-n\int_If)^2\le qn|I|$ for all intervals $I$ with $|I|\ge v$. It fails with probability at most $C/n^2$ (`reg_sure`).

**Step 1. $Y_J$ is a measurable function of the observations in the block.** Move the inner knots of $P$ to the left to rational points and keep $z_J,z_{J+1}$. For a fine enough shift this is again a partition with the same number of bins (`ratShift_left`, `PartOn.move`), and the cost converges (`binCost_tendsto`). So the infimum is over countably many $P$. For fixed $P$ the cost is measurable for the field of the block (`cnt_region`, `binCost_measurable`).

**Step 2. Bound.** On `RegSample`, $0\le Y_J\le(4+\theta)R_J$ with $R_J=T\bigl(q/K+\int_{z_J}^{z_{J+1}}f'^2\bigr)$ (`blockBound`). Take a partition of the block into at most $T/K$ bins of length between $v$ and $2v$ (`exists_regular`). Each costs at most $n(2v)^2\int_\beta f'^2+q$ by `freeCost_le` and `binCost_le`, and $nv^2=T$. The price is at most $\theta T/K\le\theta Tq/K$.

**Step 3. Concentration.** By `concentrate` there are numbers $\gamma_n$ such that for every $\varepsilon>0$, outside events of probability $C_\varepsilon/n^2$, $|\sum_JY_J-\gamma_n|\le\varepsilon T$.

**Step 4. The oracle.** By `oracle_near` there are numbers $\gamma_n'$ with $|nL_*-\gamma'_n|\le\varepsilon T$ in the same sense. By `mean_near` and `oracle_tendsto`, $\gamma'_n/T$ converges. So $nL_*\le MT$ for some $M>0$, outside events of probability $C/n^2$.

**Step 5. Pasting.** For every sample, $\sum_JY_J\ge\inf_B(nL(H_B)+\theta|B|)$. Partitions of the blocks together form a partition of $[0,1]$, and cost and price add up (`PartOn.union`, `cost_eq`).

**Step 6. Cutting.** On `RegSample`, for **every** $B$,
$$\sum_JY_J\le nL(H_B)+\theta|B|+r_n,\qquad r_n=4Kq+3K\theta+4T\int_{E_n}f'^2,\tag{3}$$
where $E_n$ is the set of points of $[0,1]$ within $2v$ of a block end. $Kq\le n^{1/15+1/75}$, and $|E_n|\to0$. So $r_n=o(T)$, and $r_n$ does not depend on the sample.

*Proof.* Fix a block $[\alpha,\omega)$. Let $[x_0,x_1)$ be the bin of $B$ that contains $\alpha+v$. Put $y=x_1$ if $x_1\le\alpha+2v$, and $y=\alpha+v$ otherwise. So $v\le y-\alpha\le2v$, and either $y$ is a knot or its bin ends more than $v$ after $y$. In the same way choose $y'$ with $v\le\omega-y'\le2v$, such that $y'$ is a knot or its bin begins more than $v$ before $y'$. Then $y\le y'$ because $\omega-\alpha\ge4v$. Take the bins $[\alpha,y)$, $[y',\omega)$, and the nonempty sets $\beta\cap[y,y')$ with $\beta\in B$.

* A bin $\beta\subset[y,y')$ of $B$ keeps its cost $n\int_{\beta}(f-H_B)^2$.
* At most two sets $I=\beta\cap[y,y')$ are not whole bins. If $\beta$ is cut on one side, then $|I|\ge v$ by the choice of $y$ or $y'$. If $\beta$ is cut on both sides, then $y=\alpha+v$, $y'=\omega-v$ and $|I|\ge2v$. By `binCost_le` the cost is at most $q$ plus the cost of the best constant on $I$. The latter is at most $n\int_I(f-H_B)^2$ because $H_B$ is constant on $I$.
* $[\alpha,y)$ and $[y',\omega)$ have lengths between $v$ and $2v$. Each costs at most $q+n(2v)^2\int f'^2$ over the bin, and the bin lies in $E_n$.

Sum over the blocks. The costs add up to at most $nL(H_B)+4Kq+4T\int_{E_n}f'^2$. A bin of $B$ that meets $k\ge1$ blocks is used at most $k$ times, and $\sum_\beta(k-1)\le K-1$. So there are at most $|B|+3K$ new bins. $\square$

**Step 7. The two centres differ.** On the event of Proposition A every $B$ has $nL(H_B)+\theta|B|\ge nL_*+eT$. If $|B|>\lambda'T$, this follows from $\theta|B|>eT$ and $L(H_B)\ge L_*$. If $|B|\le\lambda'T$, then $B$ does not have excess $e$. So $\sum_JY_J\ge nL_*+eT$ by step 5. This event has probability at least $1/2$. The events of steps 3 and 4 with $\varepsilon=e/16$ have probability tending to one. So for large $n$ there is a sample in all of them, and
$$\gamma_n-\gamma_n'\ge eT-\tfrac e8T=\tfrac78eT .$$
Both sides are numbers, so this holds for all large $n$ without any exceptional event.

**Step 8. Conclusion.** Outside events of probability $C/n^2$ the events of steps 3 and 4 with $\varepsilon=e/16$ and `RegSample` hold. Let $|B|\le\lambda T$. Then $\theta|B|\le e\lambda T/\lambda'\le eT/2$. By (3), for $n$ so large that $r_n\le eT/16$,
$$nL(H_B)\ge\gamma_n-\tfrac e{16}T-\tfrac e2T-\tfrac e{16}T\ge\gamma'_n+\tfrac e4T\ge nL_*+\tfrac{3e}{16}T .$$
This is more than Proposition B claims. $\square$

## 5. Other routes

**R1, the direct proof with sign changes** (as for the linear density). Show that every line leaves a cell of length $c/a$ with sign changes of the noise, find bins that contain three such cells, and split them. It needs a new uniform statement on sign changes for all lines and curves in a cell, and a tube bound at a fixed scale. Remainders that are controlled by Markov's inequality would again need Proposition B. The present proof is R1 with the sign changes replaced by Lemma 1, which is a corollary of `level_event`.

**R2, the Gaussian block model with a price per bin.** Couple the sample to a Brownian model in each block and prove that a positive price raises the limit value strictly. The block sums are the same as in section 4. In addition it needs the upper and the lower comparison of [SharpRisk](../lean/SharpRisk/Main.lean) again with a price, and strictness in the model. Strictness there is Proposition A for Brownian motion. So R2 contains the present route and more.

**R3, a count theorem for grids with a tolerance.** The counts in `GridH1` hold for exact minimizers on the grid. The merging step uses exact minimality, and near minimizers can have far fewer bins. A version with a tolerance would be a new theorem. A bound on the grid would then have to pass to free knots.

**A soft proof by compactness.** A limit of near fits would be a Brownian path with a finite partition that no split improves. An excursion on the wrong side of zero has no profitable small split at level $0$. So it is not enough that the partition is finite. This is why both levels $\pm b$ appear above. A soft proof would also need Donsker's theorem in Lean.

The present route seems the shortest. It uses `level_event`, `grid_sum`, `exists_good`, `ups_lower`, `concentrate` and `oracle_near` without changes.

## 6. The proof in Lean

All files are in [Threshold](../lean/Threshold). The exact statements of the pinned values are in [PinSpec.md](../lean/Threshold/PinSpec.md).

| File | Main statements | Part of this note |
|---|---|---|
| `Enough` | `bins_enough`, `oracle_floor`, `count_many` | (a), (c) |
| `Shift` | `unit_shift`, `quiet_cell` | Lemmas 1 and 2 |
| `FewCells` | `few_cells` | Lemma 3 |
| `QuietSum` | `quiet_sum` | Lemma 4 |
| `Gain` | `gain_level`, `gaining_length` | Lemma 5 and (1) |
| `Cells` | `Cuts.card_le`, `cells_near` | cells in a set of given measure, cells near given points |
| `BadCells`, `QuietCells` | `bad_cells`, `quiet_cells` | section 3.6 |
| `FewBins` | `quiet_event`, `few_bins_excess` | Proposition A |
| `PinVal` | `pinBlock_measurable`, `pinBlock_sure`, `pin_concentrate` | section 4, steps 1 to 3 |
| `PinPaste` | `pin_paste` | step 5 |
| `PinClip`, `PinCut` | `pin_cut` | step 6 |
| `Final` | `centre_gap`, `few_bins_sure`, `bins_not_enough`, `bin_threshold`, `threshold_iff` | steps 4, 7 and 8, the theorem, the corollary |

Four details differ from the text above. They do not change the argument.

* The ends of the bins are counted twice, so $D=6\lambda'+4$ in place of $3\lambda'+5$.
* $E^+$ is the set of all bins that satisfy the hypotheses of Lemma 5 with some slope. They need not lie in one $p\in G$.
* The cells of kind 5 are those inside $p$ within the distance $m=w^8/(2(|G|+1)hi)$ of an end of $p$. This $m$ does not depend on $n$. If the bin of a cell is not contained in $p$, then its part in $p$ is shorter than $m$ for large $n$.
* `few_bins_sure` has the excess $\frac{3e}{16}T$ of step 8, so $\eta=3e/(16M)$.
