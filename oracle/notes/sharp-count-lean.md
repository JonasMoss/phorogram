# The sharp bin count and the bin contents in Lean

**Status.** Theorems A, B and C and Lemmas 1 to 21 are proved in Lean, in `oracle/lean/SharpCount`, with the standard axioms. This note has the statements and the idea of each proof. The details are in the files named in section 5. No human has read this.

The input is `sharp_oracle_risk` and its block comparison in [SharpRisk](../lean/SharpRisk/Main.lean), which are proved, and the tube estimates of [Count](../lean/Count.lean) and [H1Counts](../lean/H1Counts.lean).

## 1. The theorems

$f$ is a density in $H^1[0,1]$. Theorem A needs that $f$ is not uniform. Theorems B and C hold for the uniform density too, with limit zero. Zeros and flat pieces are allowed. $T=n^{1/3}$. Histograms have finitely many real knots and empirical bin masses. $L_g(H)=\|H-g\|_2^2$ and $L_g^*$ is its infimum. $m$ is the number of occupied bins and $D_k$ the number of bins with $k$ observations. $p_k=e^{-k}k^{k-1}/k!$. Pilots $g_n$ come from the same sample and satisfy

* (P') $\|g_n-f\|_2=o_P(n^{-1/3})$,
* (D) the slope condition `SlopeClose` of [Basic](../lean/GeneralPilot/Basic.lean).

A **near fit** is a histogram with $L_{g_n}(H)\le L_{g_n}^*+\tau_n$, where $\tau_n=o(n^{-7/3})$. The choice $g_n=f$ is the oracle.

**Theorem A (contents).** With probability tending to one, for all near fits at once,
$$
\sum_{k\ge1}\Bigl|\frac{D_k}{m}-p_k\Bigr|\le\varepsilon .
$$

**Theorem B (count).** There is a universal $\kappa>0$ such that, with probability tending to one, for all near fits at once,
$$
\Bigl|\frac{m}{n^{2/3}}-\kappa\int_0^1(f|f'|)^{1/3}\Bigr|\le\varepsilon .
$$

**Theorem C (means).** Suppose in addition that $n^{2/3}\mathbb E\|g_n-f\|_2^2\to0$, which holds for the oracle. Then there are integrable $R_n\ge0$ with $\mathbb ER_n\to0$ and $|m/n^{2/3}-\kappa\int(f|f'|)^{1/3}|\le R_n$ for all near fits at once.

**Theorem A does not need the sharp count.** It is proved first, in section 3. It uses the sharp *risk*, which is available.

**The upper half of B needs neither (D) nor the small tolerance.** If only $L_f(H)\le L_f^*+o(n^{-2/3})$, then $m\le(\kappa\int(f|f'|)^{1/3}+o(1))n^{2/3}$ in probability. This is Lemma 19 with $m\le S$ (`ups_limit_seq`, `occupied_le_ups`).

## 2. The route

### 2.1 Four ideas

1. **Completion.** Let $A(x)=\int_0^xH$ and $Y(x)=n(P_n[0,x)-A(x))$. Add a knot at every point of an occupied bin where $Y=0$. The histogram does not change. In the new partition $B'$ every occupied bin contains exactly one observation $x$ with $Y(x)\in(-1,0]$. So
$$m(B')=S(H):=\#\{i:\ Y(X_i)\in(-1,0]\}$$
for **every** histogram, with no optimality (Lemma 1). The set of up-crossings is a function of the curve alone.
2. **The deficit is small.** Only $S-m$ uses the small tolerance and the slope of the pilot. It is the number of interior contacts, and each second contact can be used for a profitable split. So $S-m=o(T^2)$ (Lemma 8). The Borel law holds for $B'$ by the renewal argument that is already in Lean, because contact is forced by construction.
3. **Crossings are tube mass at a fixed width.** Let $\rho_a(x)=a^{-1}\rho(x/a)$ with $\rho(x)=(1-|x|)_+$. Uniformly over all curves of energy $O(T)$,
$$S(H)=T\int_0^T\rho_a(Y/T)\,dt+\text{(small)}\,T^2,\qquad t=TF(x),$$
once $a$ is small (Lemma 5 and Lemma 6).
4. **Tube mass is a derivative of an optimal cost.** Tube mass is additive over bins and of the same order as the cost. So it can be added to the cost with a factor $\eta$. The chain optimum of SharpRisk still applies. The perturbed optimum gives two-sided bounds for the tube mass of all $H$ with excess $o(T)$. The bounds meet as $\eta\to0$ by a uniqueness statement for the Gaussian mesh model (Lemma 13).

### 2.2 The four questions

**(1) The constant.** $\kappa$ is defined from the Gaussian mesh model with slope one and density one. For each width $a$ the model has a tube density $\omega(a)$ (Lemma 14), and $\kappa=\lim_{a\to0}\omega(a)$. The limit exists by comparison with one explicit density (Lemma 18). Positivity follows from the lower bound of H1Counts.

**(2) The envelope theorem.** The idea works, but not with a price per bin.

* *Price per bin.* Let the price be $\theta$ in the scale $nL\sim T$. The count at the true problem is the derivative at prices of order $T^{-6}$, where the cost changes by $T^2T^{-6}=T^{-4}$. So the cost would be needed with absolute error below $T^{-4}$. At a price of order $1/T$ the change is visible, but then the optimal curve is approximated with far fewer bins. Near-optimality at excess $o(T)$ says nothing about $m$: mesh partitions with $Ck T$ bins have excess $o(T)$ as $k\to\infty$.
* *Perturbing the slope or the noise.* The derivatives of $C(ab)^{2/3}$ in $a$ and $b$ give the total bias and the total variance. They do not give a count.
* *Tube mass at fixed width.* This is order one per unit length, additive over bins, and a Lipschitz function of the curve. It works. The count of the mesh partition itself is never used.
* *Why differentiability at zero is not free.* The perturbed cost is concave in $\eta$, so it is differentiable off a countable set. Zero is a special point, so this is not enough. The shift argument for the noise replaces it. The noise has a density, so exceptional shifts do not matter. This is the argument of [mean-constant.md](mean-constant.md), section 5, in quantitative form.

Exact optimality on a block with given end knots is not used. The two-sided bound is uniform over all fits with small total excess, whatever their end knots.

**(3) The contents.** Separate and earlier. See section 3.

**(4) The bad set.** Needed beyond H1Counts: `Dens.majorant` restricted to a set of root cells, and the fact that the loss of any near fit on a fixed bad set is small. The second follows from the sharp risk theorem (Lemma 3). Section 2.3 lists the sets.

### 2.3 Regions

Choose finitely many closed intervals in $\{f>0\}$ with union $K$ that miss at most measure $\theta$ of $\{f>0\}$. Cut $K$ into intervals $I_i$ with numbers $a_i$ such that $\sum_i\int_{I_i}|f'-a_i|\le\varsigma$. The good region $G$ consists of the $I_i$ with $|a_i|\ge c$, the flat region $\mathcal F$ of the others, and the thin region $\mathcal Z$ is the complement of $K$. Outside a set of measure at most $32\varsigma/c$ every interval in $I_i$ has $\int|f'-a_i|\le|a_i|\,|J|/8$.

The order of choice is: accuracy $\varepsilon$ and failure probability $\delta$, then $\theta$, $c$, $\varsigma$, the constants of the lemma, and last $n\to\infty$. The regions depend on $\delta$, because Lemma 4 bounds a mean.

### 2.4 Rejected alternatives

* *Brownian ground states, Donsker and Skorokhod* ([mean-constant.md](mean-constant.md), sections 4 to 6). Correct, but it needs tools that Mathlib lacks, closed random sets, and an almost sure uniqueness theorem on the line. Here all of this becomes one inequality for finitely many Gaussian variables.
* *Exact coalescence at a random point* (Lemma 5 there). The spike construction is delicate and not uniform in the mesh. Approximate pinning at a flat window costs little and has a short proof (Lemma 11).
* *A new chaining lemma for tube mass* (Lemmas 1 and 2, Proposition 3 there). The chain of H1Counts `Weighted` already compares sign tests at a fine and a coarse scale. Averaging over levels does the rest. No unit potential is needed.
* *Coupling two blocks or two densities so that the counts agree.* The count is not stable under small changes of the loss. Only the curve is.
* *Hitting the same knots.* Contact sets of two near fits differ. Only the curves are compared.

## 3. Theorem A

$S(I)$ is the number of up-crossings at observations in $I$. An *excess* $e$ means $nL_f(H)\le nL_f^*+eT$. All near fits have an excess that tends to zero in probability.

### 3.1 Completion

**Lemma 1.** Add a knot at every zero of $Y$ inside an occupied bin. The histogram does not change, and the new partition $B'$ has $m(B')=S(H)$. The number $q$ of new knots is $S-m$, and $|D_k(B)-D_k(B')|\le2q$.

*Idea.* $Y$ falls between observations, rises by one at each, and is zero at the knots. So between two successive zeros it crosses upwards exactly once.

### 3.2 Bounds for the number of up-crossings

**Lemma 2 (one window).** For a window $W$ of length $b$ in time, $T^{-2}\le b\le T/2$, and $\mathcal A\ge1$ there are $Q_W,V_W\ge0$ with $\mathbb EQ_W^4\le C$, $\mathbb EV_W\le C$ and, for every curve of energy $E$ on $W$,
$$S(W)\le T\sqrt b\,\bigl(Q_W\mathbf 1_{E\le1}+\mathcal A^{-2}V_W+C\mathcal AE\,\mathbf 1_{E>1}\bigr).$$
The same holds for the tube mass $T\int_W\rho_a(Y/T)\,dt$ if $a\ge1/T$.

*Idea.* Bisect until the energy on a cell is at most one, and use the uniform bound for curves of energy one there. At most $2E$ cells stop at each depth.

**Corollary (few windows).** Up-crossings in any $\varsigma T$ windows of length one are at most $V$ with $\mathbb EV\le C\varsigma^{1/16}T^2$, also if the windows are chosen after seeing the data.

**Lemma 3 (loss on a bad region).** For closed $\mathcal B\subset[0,1]$ and every $H$ of excess $e$, $n\int_{\mathcal B}(H-f)^2\le R+eT$ with $\mathbb ER\le T(C_*\int_{\mathcal B}(f|f'|)^{2/3}+\varsigma)$.

*Idea.* The sharp lower bound holds on the blocks outside $\mathcal B$, and the total is the sharp risk. Only means are added, so no concentration is needed.

**Lemma 4 (thin and flat regions).** In the thin region $S(\mathcal Z)\le V+\varepsilon eT^2$, and outside $G$ $S\le V+CeT^2$, with $\mathbb EV\le\varepsilon T^2$, for all $H$ of excess $e$. *Idea.* Lemma 2 with long windows and Lemma 3. In the thin region the weight of the loss is made small at the price of a larger random term, which lives on a set of small measure.

### 3.3 The unit window

**Lemma 5.** Let $z$ be a centred Poisson path on $[0,1]$ with jumps $\varepsilon$ and rate $\varepsilon^{-2}$. With probability near one, for all curves $u$ of energy at most one: (1) $\varepsilon$ times the number of up-crossings of $z$ over $u$ is close to $\int_0^1\rho_a(z-u)$, if $a$ is small and then $\varepsilon$ is small; (2) few up-crossings are within $\beta\varepsilon$ of not being one; (3) few lie in a fixed set of small measure.

*Idea.* Write the number of crossings as a sum of two sign tests, one in each direction of time. Chaining replaces the curve by a coarse rounding at a small cost. The same rounding serves all shifts $u+h$ with $|h|$ small. The average over $h$ with weight $\rho_a$ is the tube mass.

**Lemma 6 (sample scale).** The three parts hold on an interval where $f\ge\mathrm{lo}>0$, for all $H$ with $n\int(H-f)^2\le\Lambda T$, with an error $R$, $\mathbb ER\le\delta T^2$. *Idea.* Cut the time into cells of one length $w^8$. Use Lemma 5 in each cell, and Lemma 2 where it fails or where the energy is more than one.

### 3.4 The deficit

**Lemma 7.** Let $x$ be a contact (an interior zero of $Y$) in a bin, and let the pilot have a clear slope between the neighbouring contacts $l',r'$. If no observation follows $x$ too closely on the side given by the sign of the slope, then three knots near $l',x,r'$ lower the loss by at least $c_1n^{-3}$.

**Lemma 8.** $S-m\le\varepsilon T^2$ for all near fits at once, with probability tending to one. *Idea.* $S-m$ is the number of contacts. A contact with an observation too close to it gives an up-crossing of Lemma 6(2). Those where the slope is not clear lie in few windows or in a small set. At every second one of the others a cut gains $c_1n^{-3}$, and the gains add up. So there are at most $2\tau_nn^3/c_1=o(T^2)$ of them. Here the tolerance $o(n^{-7/3})$ and (D) are used.

### 3.5 The Borel law for the completed partition

**Lemma 9.** $|D_k(B')-p_km(B')|\le\varepsilon T^2$ for all $H$ of excess at most one. *Idea.* In $B'$ the count meets the fitted line exactly at the knots. On blocks where the curve moves little this is a renewal process, and its gaps have the law $p_k$. The energy bounds the number of other blocks.

### 3.6 A lower bound for all near fits

**Lemma 10.** If $f$ is not uniform there is $c_f>0$ with $S(H)\ge c_fT^2$ for all $H$ of excess at most $c_f$. *Idea.* In each of order $T$ separate blocks there are order $T$ up-crossings, or the loss can be lowered there by $c/n$. The second case is possible in at most $CeT$ blocks.

### 3.7 Proof of Theorem A

Lemma 9 holds for $B'$. By Lemmas 1 and 8 it holds for $B$ up to $o(T^2)$. Divide by $m\ge\frac12c_fT^2$ and use that both laws have total mass one.

## 4. Theorems B and C

### 4.1 The Gaussian model

The path $W$ is a random walk with normal steps on a mesh $\delta$. The cost of a bin of length $w$ is $(\Delta W)^2/w+w^3/12$, and $\Phi$ is the time, divided by $a$, that the path spends near the fit. $V_\eta$ is the least value of cost plus $\eta\Phi$.

**Lemmas 11 and 12 (pins).** At a mesh point where the path is flat to both sides, a forced knot costs at most $6\gamma+8|\eta|/a$. Such points exist with probability bounded below, for every mesh. So the chain splits into nearly independent blocks.

**Lemma 13 (rigidity).** $\mathbb E[2V-V_\eta-V_{-\eta}]\le\vartheta\eta M$ for small $\eta$ and length $M\ge M_0$, for all small meshes. *Idea.* The left side compares the optimal partitions for the tilts $\eta$ and $-\eta$. Adding a small drift to the noise in a cell changes the law by a bounded density. So two nearly optimal partitions have nearly the same mean slope in each cell, for most paths. Then both have knots close together, their lines agree, and so do their tube masses.

**Lemmas 14 and 15.** So the tube mass per unit length has a limit $\omega(a)$ as the mesh tends to zero and the length to infinity, and scaling gives the limit for every slope and density.

### 4.2 From the model to the sample

**Lemma 16** is the block comparison of SharpRisk with the term $\eta\Phi$ added. **Lemma 17** is the limit of the tilted block optimum, in $L^2$, through first moments at one point and second moments at two points.

**Proposition.** On an interval with $f>0$ the tube mass of every $H$ of small excess, divided by $T$, is close to $\int w_a$, where $w_a=(f|f'|)^{1/3}\,\omega\bigl(a(|f'|/f^2)^{1/3}\bigr)$. *Idea.* By Lemma 16 with tilts $\eta$ and $-\eta$ the tube mass lies between two difference quotients, up to (excess)$/\eta$. By Lemma 13 the quotients meet as $\eta\to0$.

**Lemma 18.** $\kappa=\lim_{a\to0}\omega(a)$ exists and $0<\kappa<\infty$. *Idea.* For the density $f_0(x)=1/(\alpha+x)$ on $[0,1]$, $|f_0'|=f_0^2$, so $\int w_a=\omega(a)$ for every $a$. By Lemma 6 $\omega(a)$ is close to $S/T^2$ for all small $a$ on one common sample, and $S/T^2$ does not depend on $a$. Lemma 10 gives $\kappa>0$.

**Lemma 19.** $S/T^2$ is close to $\kappa\int(f|f'|)^{1/3}$ for all $H$ of small excess. Use the Proposition for one small $a$ on $K$, and Lemma 4 outside. **Theorem B** follows from $m\le S$ and Lemma 8.

**Lemmas 20 and 21** bound the tails: $S\le V+\mathcal AT\,nL_f(H)$ with $\mathbb EV\le\varrho T^2$, and $nL_f^*\le\mathcal A'T+Z$ with $\mathbb EZ\le\varrho T$. The second uses equal bins and fourth moments. So $m/T^2$ is uniformly integrable over all near fits at once, which gives **Theorem C**.

`data_driven_count` applies the three theorems to one histogram computed from the sample: a near fit to the linear spline chosen by cross-validation.

## 5. Lean statements

The theorems are in the namespace `OracleCount.SharpCount`, those on pins and on local bins in `OracleCount.SharpCount.Mesh`. The files are in `oracle/lean/SharpCount`. The definitions `WHP`, `gap`, `ups`, `Excess`, `tri`, `CloseP`, `unitUps`, `tubeStep`, `tiltRisk`, `blockTube`, `tiltOpt` and `histTube` are in `Basic.lean`, `tubeDensity` is in `TubeDensity.lean`, and the constant `countC` is in `KappaConst.lean`. The file `oracle/lean/SharpCount.lean` imports everything.

| | Theorem | File |
|---|---|---|
| Lemma 1 | `exists_completion`, `ups_eq` | `CompletionSplit` |
| Lemma 2 | `window_ups`, `window_tube`, `window_bounds` | `Window` |
| Corollary of Lemma 2 | `few_windows`, `few_windows_loss` | `FewWindows` |
| Lemma 3 | `region_loss`, `region_loss_closed` | `RegionLoss` |
| Regions (2.3) | `exists_regions`, `regions_calm` | `Regions` |
| Lemma 4(1) | `thin_region` | `ThinRegion` |
| Lemma 4(2) | `flat_region` | `RegionFlat` |
| Lemma 4(3), (4) | `thin_flat`, `thin_cover` | `ThinFlat` |
| Lemma 5(1) | `unit_tube` | `UnitWindow` |
| Lemma 5(2) | `unit_robust` | `UnitLevels` |
| Lemma 5(3) | `unit_small` | `UnitSmall` |
| Lemma 6 | `sample_tube`, `sample_robust`, `sample_small` | `SampleScale` |
| Lemma 7 | `contact_gain` | `ContactGain` |
| Lemma 8 | `deficit` | `Deficit` |
| Lemma 9 | `completed_borel` | `ContentsCompleted` |
| Lemma 10 | `ups_lower` | `LowerCount` |
| Theorem A | `contents_law` | `Contents` |
| (L1), (L2) | `short_bin`, `energy_bound` | `LocalBins` |
| Lemma 11 | `pin_cut` | `Pinning` |
| Lemma 12 | `flat_prob`, `stay_prob` | `Pins`, `Flat` |
| Lemma 13 | `rigidity` | `Rigidity` |
| Lemma 14 | `exists_tubeDensity` | `TubeDensity` |
| Lemma 15 | `tiltRisk_scale` | `TubeDensity` |
| Lemma 16, inner step | `step_tube`, `inner_step` | `InnerStep` |
| Lemma 16 | `perturbed_compare` | `Perturbed` |
| Lemma 17 | `tilt_limit`, `dens_tilt_limit` | `TwoBlocks` |
| Proposition and corollary | `tube_limit`, `tube_limit_seq` | `KappaLimit` |
| Proposition, in the mean | `tube_limit_mean` | `KappaTube` |
| Proposition, step 1 | `gain_anti`, `gainRisk_anti` | `KappaOpt` |
| Proposition, step 2 | `rate_point` | `KappaPoint` |
| Proposition, step 3 | `gain_mean_near` | `KappaMean` |
| Proposition, step 4 | `exists_split`, `split_rate` | `KappaAtlas`, `KappaCompare` |
| Proposition, step 5 | `flat_tube` | `KappaFlat` |
| Proposition, step 6 | `tilt_sandwich`, `slack_mean`, `inside_sum` | `KappaSandwich`, `KappaRisk` |
| Up-crossings on an interval | `ups_rate` | `KappaLimit` |
| Lemma 18 | `exists_kappa`, `tubeDensity_bounded` | `KappaConst` |
| Lemma 19 | `ups_limit`, `ups_limit_seq` | `UpsLimit` |
| Lemma 20 | `ups_tail` | `UpsLimitTail` |
| Lemma 21 | `oracle_tail`, `sum_fourth` | `UpsLimitLoss` |
| Theorem B | `sharp_count` | `SharpCountMain` |
| Theorem B, oracle and spline | `oracle_sharp_count`, `cv_sharp_count` | `SharpCountMain` |
| Theorem C | `sharp_count_mean` | `SharpMean` |
| Theorem C, oracle and spline | `oracle_sharp_count_mean`, `cv_sharp_count_mean` | `SharpMean` |
| One rule from the sample | `data_driven_count` | `SharpMean` |

## 6. Checks

* *Completion.* For 4000 random samples ($n<60$) and random partitions I counted up-crossings, occupied bins and interior contacts. The identity $S=m+q$ held in every case, with 28535 contacts in total.
* *Rigidity.* Dynamic programming for the unit model with $M=60$, $k=8$, $a=0.3$, bins of length at most 7, 1416 paths:

| $\eta$ | $\mathbb EA_\eta^+/M$ | $\mathbb EA^-_\eta/M$ | difference |
|---|---|---|---|
| 0.4 | 0.723 | 1.092 | 0.369 |
| 0.2 | 0.814 | 1.017 | 0.203 |
| 0.1 | 0.869 | 0.973 | 0.104 |
| 0.05 | 0.897 | 0.949 | 0.052 |
| 0.025 | 0.911 | 0.937 | 0.026 |

Standard errors are at most 0.002. The difference falls like $\eta$, as Lemma 13 needs. These values are for a coarse mesh and a wide tube. They are not estimates of $\kappa$.
