# The sharp bin count and the bin contents in Lean

**Status.** Everything in this note is verified in Lean: Theorems A, B and C and Lemmas 1 to 21. The files are in `oracle/lean/SharpCount`. There is no `sorry` and there are no further axioms. Each statement names its theorem and its file, and the written proof follows the Lean proof. Section 9 lists the packages, and section 10 lists all theorems with their files. Two small simulations are reported in section 8.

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

**(3) The contents.** Separate and earlier. See section 3. Section 7 says what in BorelCounts is general.

**(4) The bad set.** Needed beyond H1Counts: `Dens.majorant` restricted to a set of root cells, and the fact that the loss of any near fit on a fixed bad set is small. The second follows from the sharp risk theorem (Lemma 3). Section 2.3 lists the sets.

### 2.3 Regions

Fix $\theta>0$. The set $\{f>0\}$ is relatively open. Choose finitely many disjoint closed intervals in $\{f>0\}\cap[0,1]$ whose union $K$ misses at most measure $\theta$ of $\{f>0\}$. Then $f\ge\mathrm{lo}>0$ on $K$. Let $\mathrm{hi}=\sup f$.

Step functions are dense in $L^1$. So for $c,\varsigma>0$ the set $K$ can be cut into finitely many intervals $I_i$ with numbers $a_i$ such that $\sum_i\int_{I_i}|f'-a_i|\le\varsigma$. Put
$$
G=\bigcup_{|a_i|\ge c}I_i,\qquad \mathcal F=\bigcup_{|a_i|<c}I_i,\qquad \mathcal Z=[0,1]\setminus K .
$$
$G$ is the good region, $\mathcal F$ the flat region, $\mathcal Z$ the thin region. All three are fixed finite unions of intervals. On each $I_i\subset G$ let $O_i$ be the set of `Dens.exists_calm`: every subinterval of $I_i$ that is not inside $O_i$ has $\int|f'-a_i|\le|a_i|\,|J|/8$, and $\sum_i|O_i|\le32\varsigma/c$. Put $O=\bigcup O_i$.

In Lean these choices are `exists_thin_cover`, `exists_pieces`, `exists_regions` and `regions_calm` in `Regions.lean`.

**Order of choice.** First the target $\varepsilon$ and the failure probability $\delta$. Then $\theta$ (so $K$ and lo), then $c$, then $\varsigma$, then the constants of the current lemma, then $n\to\infty$. The regions depend on $\delta$, because Lemma 4 bounds a mean and Markov's inequality turns it into an event. So "with probability tending to one" is proved as follows: for each $\delta$ choose regions, and show that the failure probability is at most $\delta$ for large $n$. The regions may differ for different $\delta$. The constants $a_0$ and $\beta_0$ of Lemma 6 depend on lo and the target only, and $\delta_0$ depends on hi as well. So they may be chosen before $c$ and $\varsigma$.

### 2.4 Rejected alternatives

* *Brownian ground states, Donsker and Skorokhod* ([mean-constant.md](mean-constant.md), sections 4 to 6). Correct, but it needs tools that Mathlib lacks, closed random sets, and an almost sure uniqueness theorem on the line. Here all of this becomes one inequality for finitely many Gaussian variables.
* *Exact coalescence at a random point* (Lemma 5 there). The spike construction is delicate and not uniform in the mesh. Approximate pinning at a flat window costs little and has a short proof (Lemma 11).
* *A new chaining lemma for tube mass* (Lemmas 1 and 2, Proposition 3 there). The chain of H1Counts `Weighted` already compares sign tests at a fine and a coarse scale. Averaging over levels does the rest. No unit potential is needed.
* *Coupling two blocks or two densities so that the counts agree.* The count is not stable under small changes of the loss. Only the curve is.
* *Hitting the same knots.* Contact sets of two near fits differ. Only the curves are compared.

## 3. Theorem A

**Notation.** An excess bound $e$ means $nL_f(H)\le nL_f^*+eT$. In probability time $t=TF(x)$ the curve is $u=T^2(A-F)$, and the scaled empirical process is $Z=T^2(P_n[0,\cdot)-F)$, so $Y/T=Z-u$. Where $f>0$,
$$
\int(du/dt)^2dt=n\int\frac{(H-f)^2}{f}\,dx . \tag{3.1}
$$
On $K$ this is at most $nL_f(H)/\mathrm{lo}$. $S(I)$ is the number of up-crossings at observations in $I$. Constants $C$ do not depend on $n$ or on the partition. The sample is regular (`Reg`): no ties, no observation at 0 or 1.

**From pilots to $f$.** For a near fit to $g_n$, `PilotNear.attain` gives $\sqrt{L_f(H)}\le\sqrt{L_f^*}+2\|g_n-f\|+\sqrt{\tau_n}$. Since $nL_f^*=O_P(T)$ and (P') holds, all near fits have excess $e_n$ with $e_n\to0$ in probability (`gap_le`).

### 3.1 Completion

**Lemma 1** (`exists_completion` in `CompletionSplit.lean`). Let $B$ be a finite partition with histogram $H$. There is a finite partition $B'\supset$ (knots of $B$) with the same histogram such that $m(B')=S(H)$. Moreover $m(B')-m(B)$ is the number $q(B)$ of points $x$ in the interior of an occupied bin with $Y(x)=0$ (`ups_eq`), and $|D_k(B)-D_k(B')|\le2q(B)$ for each $k\ge1$. We call these points the **contacts** of $B$.

*Proof.* At a knot $Y=0$, because the masses are empirical and $P_n[0,\cdot)$ is the left count. Let $[l,r)$ be an occupied bin with height $h>0$. Between observations $Y$ falls strictly, with slope $-nh$. At an observation it rises by one, just after the point. So $Y$ has at most one zero between two consecutive observations, counted with the left endpoint of the jump. The number of zeros is finite. Let $x$ be an interior zero. Then $nA(x)=nP_n[0,x)$, so both parts of the bin have height $h$. Adding $x$ as a knot leaves $H$ unchanged. Add all interior zeros of all occupied bins. Between two consecutive zeros $A$ increases, so the count increases, and each part is occupied. This gives the formula for $m(B')-m(B)$. One insertion raises $D_k$ by at most two and lowers it by at most one.

Now let $[l,r)$ be an occupied bin of $B'$. There is no zero in its interior.

*At least one up-crossing.* $Y(l)=0$ and $Y(r)=0$. The function $Y$ falls strictly just before $r$, so $Y>0$ there. $Y$ is never positive before the first observation. So there is an observation $x\in[l,r)$ with $Y(x)\le0$ and $Y(x+)=Y(x)+1>0$.

*At most one.* Let $x$ be the first one. After $x$ we have $Y>0$. For another one $Y$ must reach a value at most 0 at some later observation before $r$. Between jumps $Y$ is continuous, and jumps go up. So $Y$ has a zero in the interior. This is excluded.

In an empty bin there is no observation. $\square$

### 3.2 Bounds for the number of up-crossings

**Lemma 2 (one window)** (`window_ups`, `window_tube` in `Window.lean`). There is a universal $C$ with the following property. Let $W$ be a time window of length $b$ with $T^{-2}\le b\le T/2$, and $\mathcal A\ge1$. There are $Q_W,V_W\ge0$ with $\mathbb EQ_W^4\le C$ and $\mathbb EV_W\le C$ such that almost surely, for every curve $u$ with energy $E$ on $W$,
$$
S(W)\le T\sqrt b\,\bigl(Q_W\mathbf 1_{E\le1}+\mathcal A^{-2}V_W+C\mathcal A E\,\mathbf 1_{E>1}\bigr).
$$
The same bound holds with $T\int_W\rho_a(Y/T)\,dt$ in place of $S(W)$ if $a\ge1/T$.

*Proof.* Bisect $W$. A cell of depth $p$ has length $b2^{-p}$. Stop at the first depth $J$ with $T^2b2^{-J}\le2$. For each cell $c$ take $Q_c\ge1$ from `fixed_sample_envelope`, moved to $f$ with `recode`. If the energy on $c$ is at most one, the tube bound at one observation gives $S(c)\le T\sqrt{b2^{-p}}\,Q_c$, since every up-crossing has $|Y|\le1$. For cells of depth $J$ take $Q_c$ to be also at least the number of observations in $c$. Then the bound holds for all curves. All $\mathbb EQ_c^4\le M$.

If $E\le1$ use $Q_W$. If $E>1$, stop at the first cells with energy at most one, or at depth $J$. A stopped cell of depth $p+1$ has a parent of energy more than one. So at most $2E$ cells stop at each depth. For such a cell use
$$Q\le \mathcal A2^{3p/8}+\mathcal A^{-2}2^{-3p/4}Q^3 .$$
The first terms add up to at most $T\sqrt b\cdot2\mathcal AE\sum_p2^{-p/8}\le30\,T\sqrt b\,\mathcal AE$. The second terms are bounded by the sum over all cells of depth $p+1$. So they are at most $T\sqrt b\mathcal A^{-2}V_W$ with
$$\mathbb EV_W\le\sum_p2^{p+1}2^{-p/2}2^{-3p/4}M'\le13M'.$$
For the tube mass, the time in the tube of width $a$ is bounded by the same envelope if $a^2$ is at most the length $\ell$ of the cell. If $a^2>\ell$, then $T\int_c\rho_a\le T\ell/a\le T\sqrt\ell$. Cells of depth $J$ satisfy $T\ell/a\le\sqrt2\,T\sqrt\ell$ because $\ell\le2T^{-2}$. $\square$

In Lean all moments of $Q_W$ up to order eight and the second moment of $V_W$ are bounded (`window_bounds`), and one pair $Q_W,V_W$ serves up-crossings and tubes of all widths $a\ge1/T$. The envelope with all moments is `window_constant` in `Envelope.lean`.

**Corollary (few windows)** (`few_windows`, `few_windows_loss` in `FewWindows.lean`). Let $f\ge\mathrm{lo}>0$ on $[l,r]$ and $\Lambda\ge1$. There is $C=C(\Lambda,\mathrm{lo})$ such that for $0<\varsigma\le1$ and $n\ge n_0(\varsigma)$ there is $V\ge0$ with $\mathbb EV\le C\varsigma^{1/16}T^2$ and the following property. For every $H$ with $n\int_l^r(H-f)^2\le\Lambda T$ and every choice of at most $\varsigma T$ windows of length one in time, the number of up-crossings in $[l,r]$ with times in these windows is at most $V$. The choice may depend on the data and on $H$. The same holds for the tube mass of every width $a\ge1/T$.

*Proof.* Put $w=\varsigma^{1/16}$ and cut the time interval into cells of length $b$ with $\frac12w^8\le b\le w^8$. There are at most $T/b$ cells, and at most $3\varsigma T/b$ of them meet a chosen window. Use Lemma 2 with $\mathcal A=w^{-3}$. For the chosen cells of energy at most one use $Q\le w^{-4}+w^{12}Q^4$. Only the first term is summed over the chosen cells. The second is summed over all cells, so the bound does not depend on the choice. The energies add up to at most $\Lambda T/\mathrm{lo}$. So the total is at most
$$T\sqrt b\Bigl(\frac{3\varsigma T}b\,w^{-4}+w^{12}\sum_{\rm all}Q^4+Cw^{-3}\frac{\Lambda T}{\mathrm{lo}}+w^6\sum_{\rm all}V\Bigr),$$
and its mean is at most $C(\Lambda/\mathrm{lo}+1)wT^2$. $\square$

**Lemma 3 (loss on a bad region)** (`region_loss` in `RegionLoss.lean`, for every closed subset of $[0,1]$ `region_loss_closed`). Let $\mathcal B\subset[0,1]$ be closed, for instance a finite union of closed intervals, and $\varsigma>0$. For large $n$ there is a random variable $R\ge0$ with
$$\mathbb ER\le T\Bigl(C_*\int_{\mathcal B}(f|f'|)^{2/3}+\varsigma\Bigr),\qquad n\int_{\mathcal B}(H-f)^2\le R+eT$$
for every $H$ of excess $e$, where $C_*=$ `sharpC`.

*Proof.* Use the blocks of SharpRisk that lie in the complement of $\mathcal B$. Let $V_{\mathcal J}$ be the sum of `blockOpt` over them. By `block_compare`, summed over these blocks,
$$V_{\mathcal J}\le(1+3\varepsilon)\,n\int_{\mathcal B^c}(H-f)^2+\mathrm{Err},$$
where Err does not depend on $H$ and $\mathbb E\,\mathrm{Err}\le\varsigma'T$ for suitable $M,k$ and large $n$ (this is the proof of `dens_lower_factor`). So
$$n\int_{\mathcal B}(H-f)^2\le nL_f^*+eT-\frac{V_{\mathcal J}-\mathrm{Err}}{1+3\varepsilon}.$$
Let $R$ be the positive part of $nL_f^*-(V_{\mathcal J}-\mathrm{Err})/(1+3\varepsilon)$. Apply the inequality to histograms of excess tending to zero. It shows that the expression is nonnegative, so $R$ is equal to it. Now $\mathbb EnL_f^*/T\to C_*\int_0^1(f|f'|)^{2/3}$ by `sharp_oracle_risk`. The proof of `average_limit`, applied to the blocks in $\mathcal B^c$, and `modelRisk_ge` give $\liminf\mathbb EV_{\mathcal J}/T\ge C_*\int_{\mathcal B^c}(f|f'|)^{2/3}-\varsigma'$. $\square$

All expectations are additive, so no concentration is needed.

**Lemma 4 (thin and flat regions).** In all parts $V\ge0$ depends on the sample only, and $n$ is large.

1. *Thin region* (`thin_region` in `ThinRegion.lean`). For every $\varepsilon>0$ there is $\theta>0$ with the following property. Let $K$ be closed with a boundary of measure zero and $|\{f>0\}\setminus K|\le\theta$. There is $V$ with $\mathbb EV\le\varepsilon T^2$ and $S(K^c)\le V+\varepsilon eT^2$ for all $e$ and all $H$ of excess $e$.
2. *Flat region* (`flat_region`, `flat_risk` in `RegionFlat.lean`). For $\mathrm{lo},\varepsilon>0$ there are $\kappa_0,C>0$ with the following property. Let $\mathcal F$ be a finite union of intervals with $f\ge\mathrm{lo}$ on $\mathcal F$ and $\int_{\mathcal F}(f|f'|)^{2/3}\le\kappa_0$. There is $V$ with $\mathbb EV\le\varepsilon T^2$ such that $S(\mathcal F)$ and $T\int_{TF(\mathcal F)}\rho_a(Y/T)\,dt$ are at most $V+CeT^2$ for all $a\ge1/T$, all $e$ and all $H$ of excess $e$.
3. *Both* (`thin_flat` in `ThinFlat.lean`). For every $\varepsilon>0$ there is $\theta$, and after the choice of $K$ there are $c_0,\varsigma_0,C>0$, such that for $c\le c_0$ and $\varsigma\le\varsigma_0$ there is $V$ with $\mathbb EV\le\varepsilon T^2$ and $S([0,1]\setminus G)\le V+CeT^2$ for all $e$ and all $H$ of excess $e$.
4. *An event* (`thin_cover` in `ThinFlat.lean`). For all $\varepsilon,\delta>0$ there is a set $K$ as in section 2.3 such that for large $n$, outside an event of probability at most $\delta$, $S(\mathcal Z)\le\varepsilon T^2$ for all $H$ of excess at most one.

In part 1 the factor of $e$ is small, so excess one is allowed. In part 2 the constant $C$ is large, so the bound is useful only for small $e$. The lemma bounds a mean. In part 4 the set $K$ therefore depends on $\delta$, and for a fixed $K$ the probability need not tend to one.

*Proof of part 1.* The proof is that of `Dens.majorant`, for the up-crossings in $\mathcal Z=K^c$ (`thin_majorant` in `ThinTree.lean`). Its root cells are intervals of **probability** length between $1/(2T)$ and $1/T$. Let $W$ be a fixed closed set such that for large $n$ every root cell with a time of $\mathcal Z$ lies in $W$. Since the boundary of $K$ has measure zero, $W$ can be chosen with $|W\cap\{f>0\}|\le2\theta$ (`ThinNear.lean`). Use only cells inside $W$. Three changes are needed.

* *A small factor at the loss.* Let $r$ be the level of a cell, that is, $\min f$ on the cell times $2^{p/2}$ at depth $p$. If $r\ge1$ and $f$ varies little on the cell, split the envelope $K_c$ of the cell with a factor $\mathcal A\in(0,1]$:
$$K_c\le\mathcal A\sqrt r+\frac{K_c^4}{(\mathcal A\sqrt r)^3}.$$
The first term is charged to the loss, which gets the factor $\mathcal A$. The second term is integrated, and its mean gets the factor $\mathcal A^{-3}$ (`share_small` in `ThinSums.lean`).
* *Only $\{f>0\}$ counts.* A cell on which $f$ vanishes somewhere has weight zero in the tree sum. So the sum over the tree is at most $12$ times an integral over $W\cap\{f>0\}$ (`rel_tree`). The number of root cells inside $W$ is at most $2T\int_Wf$.
* *Few levels.* The depth satisfies $2^J\le T^3$, so $J\le20\,T^{1/4}$ (`depth_small`).

The result is, for every partition,
$$S(\mathcal Z)\le V_1+24\mathcal A\,T\,n\int_W(H-f)^2,$$
$$\mathbb EV_1\le\frac C{\mathcal A^3}\Bigl(T^2\Bigl(\int_Wf+|W\cap\{f>0\}|\Bigr)+T^{7/4}\Bigl(\int_0^1|f'|+1\Bigr)\Bigr).$$
Take $\mathcal A=\min(1,\varepsilon/24)$. Then choose $\theta$ so small that the first term of the mean is at most $\varepsilon T^2/4$ and that `sharpC`$\int_W(f|f'|)^{2/3}\le\frac18$. This is possible because both integrals live on $W\cap\{f>0\}$, which has measure at most $2\theta$. Lemma 3 with error $\frac18$ gives $n\int_W(H-f)^2\le R+eT$ with $\mathbb ER\le T/4$. So $24\mathcal AT(R+eT)\le\varepsilon TR+\varepsilon eT^2$, and the first term has mean at most $\varepsilon T^2/4$. The sum of all means is below $\varepsilon T^2$ for large $n$.

*Proof of part 2.* Cut each interval of $\mathcal F$ into equal cells whose length in time is about a constant $b\ge1$. Lemma 2 with $\mathcal A=1$ gives (`flat_window` in `WindowFlat.lean`)
$$S(\mathcal F)\le V_2+C\sqrt b\,T\,\mathrm{lo}^{-1}\,n\int_{\mathcal F}(H-f)^2,\qquad\mathbb EV_2\le Cb^{-1/2}T^2,$$
and the same for the tube mass. Choose $b$ large, so that $\mathbb EV_2\le\varepsilon T^2/2$. Now Lemma 3 bounds the loss on $\mathcal F$ by $R+eT$ with $\mathbb ER\le T(C_*\kappa_0+\varsigma')$. Choose $\kappa_0$ and $\varsigma'$ small, depending on $b$ and lo. The constant in front of $eT^2$ is $C\sqrt b/\mathrm{lo}$. It does not become small.

*Proof of part 3.* If $|a_i|\le c$ on the intervals of $\mathcal F$, then for every $\delta_1>0$
$$\int_{\mathcal F}(f|f'|)^{2/3}\le\delta_1+\frac{\mathrm{hi}}{\sqrt{\delta_1}}(c+\varsigma),$$
because $y^{2/3}\le\delta_1+y/\sqrt{\delta_1}$ for $y\ge0$. Take $\delta_1=\kappa_0/2$, then $c$ and $\varsigma$ small. Add parts 1 and 2.

*Proof of part 4.* Use part 1 with $e=1$ and mean $\delta\varepsilon T^2$, and Markov's inequality (`event_of_mean`). $\square$

### 3.3 The unit window

Here $\varepsilon\in(0,1]$ and $\tau$ is a set of jumps on $[0,1]$ with `MeshLaws P ε τ`: a Poisson process of rate $\varepsilon^{-2}$ in the sense of finite meshes. $z=$ `preState`, so $z$ rises by $\varepsilon$ and falls with slope $-1/\varepsilon$. $M(h)=$ `realization`: $\varepsilon\sum_\tau h-\varepsilon^{-1}\int h$. For a curve $u$ and a weight $\chi$ let
$$S_\chi(u)=\sum_{s\in\tau}\chi(s)\mathbf 1\{-\varepsilon<z(s)-u(s)\le0\}.$$
For $0\le\beta<1/2$ let $S^\beta_\chi(u)$ count only jumps with $z-u<-\beta\varepsilon$ and $z+\varepsilon-u>\beta\varepsilon$.

**Lemma 5.** Let $\delta,\nu>0$.

1. (`unit_tube` in `UnitWindow.lean`) There is $a_0>0$, and for each $0<a\le a_0$ there is $\varepsilon_0(a)>0$, with the following property. If $\varepsilon<\varepsilon_0(a)$, there is an event of probability at least $1-\nu$ on which, for all $u$ with energy at most one,
$$\Bigl|\varepsilon S_1(u)-\int_0^1\rho_a(z-u)\,ds\Bigr|\le\delta .$$
2. (`unit_robust` in `UnitLevels.lean`) There are $\beta_0,\varepsilon_0>0$ such that for $\varepsilon<\varepsilon_0$ and $0<\beta\le\beta_0$ there is such an event on which $\varepsilon(S_1(u)-S_1^\beta(u))\le\delta$ for all these $u$.
3. (`unit_small` in `UnitSmall.lean`) There are $\delta_0,\varepsilon_0>0$ such that for $\varepsilon<\varepsilon_0$ and every deterministic $D$ of measure at most $\delta_0$ with `Weight (ind D)` there is such an event on which $\varepsilon S_{\mathbf 1_D}(u)\le\delta$ for all these $u$.

*Proof.* *Step 1, two sign tests* (`ups_sandwich` in `UnitIdentity.lean`). Let $v$ be a rounding of $u$ with $|u-v|\le\beta\varepsilon/4$, and let $v'$ be the same for the reversed path and curve, written in forward time. For a shift $b$ let
$$g_b=1-\mathbf 1\{z-v>b\}-\mathbf 1\{z+\varepsilon-v'<-b\}\ \text{at jumps},\qquad g_b=1-\mathbf 1\{z-v>b\}-\mathbf 1\{z-v'<-b\}\ \text{between jumps}.$$
Let $M_b=\varepsilon\sum_\tau\chi g_b-\varepsilon^{-1}\int\chi g_b$. This is a sum of three realizations, $M(\chi)$ and one sign test for each direction of time. With $b=\beta\varepsilon/4$ the sum of $\chi g_b$ over the jumps is at least $S_\chi(u)$. With $b=-2\beta\varepsilon$ it is at most $S^\beta_\chi(u)$, because a term equal to one then needs $z-u<-\beta\varepsilon$ and $z+\varepsilon-u>\beta\varepsilon$. Between jumps $|g_b|\le\mathbf 1\{|z-u|\le3\beta\varepsilon\}$ in both cases. So
$$M_{-2\beta\varepsilon}-\frac{|N|}\varepsilon\le\varepsilon S^\beta_\chi(u)\le\varepsilon S_\chi(u)\le M_{\beta\varepsilon/4}+\frac{|N|}\varepsilon,\qquad N=\{s:|z-u|\le3\beta\varepsilon\}. \tag{3.2}$$

*Step 2, time near the curve* (`passage_time` in `UnitPassage.lean`). Let $E\le1$, and let $Q$ be the tube constant, so that the tube mass of $u$ at radius $2\varepsilon$ is at most $2Q\varepsilon$. For $0\le r\le\varepsilon/2$
$$|\{s:|z-u|\le r\}|\le64Qr+8r\varepsilon+8\varepsilon^2 .\tag{3.3}$$
To see this, cut the time at the jumps. Let $W$ be the part of one gap between jumps in which $|z-u|\le r$.

* *Number of gaps.* If $W$ is not empty, then either the jump at the start of the gap has $|z-u|\le2\varepsilon$, or a piece of the gap of length $\varepsilon^2/4$ just before a point of $W$ lies in the tube of radius $2\varepsilon$. In both cases the gap has its own share of at least $\varepsilon^2/4$ of the tube mass at radius $2\varepsilon$. So at most $8Q/\varepsilon+1$ gaps have $W\ne\emptyset$.
* *Length of $W$.* If $|W|>8r\varepsilon$, there are $s<t$ in $W$ with $t-s>|W|/2$. Between them $z$ falls by $(t-s)/\varepsilon$, and $z-u$ changes by at most $2r\le(t-s)/(2\varepsilon)$. So $u$ falls by at least $(t-s)/(2\varepsilon)$, and
$$|W|\le8\varepsilon^2\,\frac{(u(t)-u(s))^2}{t-s}.$$
The sum of these quotients over different gaps is at most the energy of $u$. Here energy is the supremum of such sums. No derivative of $u$ is used.

The first kind of gap contributes at most $8r\varepsilon(8Q/\varepsilon+1)$, the second at most $8\varepsilon^2$. With $r=3\beta\varepsilon$ the error $|N|/\varepsilon$ in (3.2) is at most $192Q\beta+24\beta\varepsilon+8\varepsilon$.

*Step 3, from fine to coarse* (`rounded_shift` in `UnitRounding.lean`). Let $2^{-J}\approx\varepsilon$ and let $v$ be a rounding of $u$ at the scale $J+l$, with $l=l(\beta)$ so large that $|u-v|\le\beta\varepsilon/4$. Let $w=2^{-j}$ be a coarse scale and $v_j$ any rounding of $u$ at scale $j$. On the event `WeightedEvent`, of probability at least $1-12e^{-y}$,
$$|M(\chi\mathbf 1\{z-v>b\})-M(\chi\mathbf 1\{z-v_j>0\})|\le C(l)\,y^{C}\,Q\,w^{1/7}. \tag{3.4}$$
This is `weighted_shift` before its coarse step. Its proof sums `WeightedEvent.increment` from $j$ to $J+l$ and never uses that the coarse curve is constant. The same bound holds for the reversed path.

*Step 4, comparison of levels* (`level_event` in `UnitLevels.lean`). Let $|h|\le w/4$. By `exists_rounded_strong` there is a rounding $v_j$ of $u$ at scale $j$ with $|u-v_j|\le3w/4$. The other parts of `Rounded` depend on increments of $u$ only. So $v_j$ is also a rounding of $u+h$. Let $c(u)$ be $M_0$ with $v_j$ and its reversed version in place of $v$ and $v'$. By (3.2) to (3.4), on one event for all $u$ and all $|h|\le w/4$,
$$c(u)-\delta'\le\varepsilon S_\chi^\beta(u+h)\le\varepsilon S_\chi(u+h)\le c(u)+\delta',\qquad\delta'=C(l)y^CQw^{1/7}+C\beta(Q+1)+C\varepsilon . \tag{3.5}$$
Choose $y$ and a bound for $Q$ from $\nu$, then $\beta$ and $l$, then $w$, and last $\varepsilon_0$. Then $\delta'$ is as small as we like. This proves part 2, since $S^\beta_\chi$ decreases in $\beta$.

*Step 5, averaging over levels* (`average_ups` in `UnitWindow.lean`). A jump is an up-crossing of $u+h$ exactly if $h\in[z-u,z-u+\varepsilon)$. So
$$\varepsilon\int\rho_a(h)S_1(u+h)\,dh=\varepsilon\sum_\tau\int_{z-u}^{z-u+\varepsilon}\rho_a=\varepsilon^2\sum_\tau\rho_a(z-u)+O(\varepsilon^3a^{-2}\#\tau)$$
$$=\int_0^1\rho_a(z-u)\,ds+\varepsilon M(\rho_a(z-u))+O(\varepsilon^3a^{-2}\#\tau).$$
On the event $|z|\le Y$ the number $\varepsilon^2\#\tau$ is at most $Y+1$. It remains to bound $\varepsilon M(\rho_a(z-u))$ for all $u$ at once. If $|z-u|>1$ everywhere, both sides of part 1 are zero. Otherwise $|u|\le Y+2$. Replace $u$ by a rounding $\bar v$ at a fixed fine scale $j'$. This costs at most $C(Y)a^{-2}2^{-j'}$, so $j'$ is chosen from $a$. The roundings at scale $j'$ are constant on $2^{2j'+5}$ dyadic cells and take finitely many values there. A Bernstein bound for each cell and each value gives one event for all of them (`cell_event` in `UnitCells.lean`), and on it $|\varepsilon M(\rho_a(z-\bar v))|\le\varepsilon a^{-1}C(j',Y,\nu)$.

*Part 1.* Fix $w$ by step 4 and let $a_0=\min(w/4,1)$. For $a\le a_0$ the kernel $\rho_a$ lives on $|h|\le w/4$. So the average in step 5 is within $\delta'$ of $c(u)$, and so is $\varepsilon S_1(u)$. Last choose $\varepsilon_0(a)$ such that the errors in step 5 are small.

*Part 3.* By (3.5) with $\chi=\mathbf 1_D$ it is enough to bound the coarse quantity $c(u)$. For a fixed coarse scale $j$ and $|u|\le Y+2$ it is a sum of finitely many tests, and their number depends on $j$ and $Y$ only. For each test the time variance is at most $|D|\le\delta_0$. Use `cell_event` again. $\square$

This lemma generalizes `few_crossings` in three ways: energy one instead of small energy, all up-crossings instead of robust ones, and tube mass.

**Lemma 6 (sample scale)** (`sample_tube`, `sample_robust`, `sample_small` in `SampleScale.lean`). Let $\Lambda,\delta,\mathrm{lo}>0$. There are $a_0,\beta_0>0$ that depend on $\Lambda,\delta,\mathrm{lo}$ only, and $\delta_0>0$ that depends also on hi, with the following properties. Let $[l,r]\subset[0,1]$ be an interval with $f\ge\mathrm{lo}$ on it, for instance a component of $K$, and let $n$ be large. In each part there is $R\ge0$ with $\mathbb ER\le\delta T^2$ such that for all $H$ with $n\int_l^r(H-f)^2\le\Lambda T$

1. $\displaystyle\Bigl|S(I)-T\int_{TF(I)}\rho_a(Y/T)\,dt\Bigr|\le R$ for every interval $I$ of a given finite family in $[l,r]$. Here $a\le a_0$ is fixed.
2. The number of up-crossings in $[l,r]$ that are not $\beta$-robust is at most $R$, for all $\beta\le\beta_0$ at once.
3. $S(D\cap[l,r])\le R$. Here $f\le\mathrm{hi}$ on $[l,r]$, and $D$ is a finite union of intervals with $|D\cap[l,r]|\le\delta_0$. It may depend on $n$, but not on the sample.

The bounds $a_0,\beta_0,\delta_0$ do not depend on $f$ otherwise, nor on the number of intervals $I$. Only the least $n$ does.

*Proof.* *The grid* (`SampleGrid.lean`, `SampleSum.lean`). Let $w\in(0,1]$ be small. Cut the time interval $TF([l,r])$ from its left end into cells of length exactly $w^8$. The rest is shorter than one cell. It is covered by one more window of the same length that ends at the right end and overlaps the last cell (`floor_cells`). On a cell rescale time by $w^8$ and values by $w^4$. The energy does not change. The jump size becomes $\varepsilon=1/(Tw^4)$ and the width $a/w^4$. All cells have the same length, for every $n$. So Lemma 5 is used with one width $a/w^4$, and its condition $\varepsilon<\varepsilon_0(a/w^4)$ holds for all cells once $n$ is large. The quantity $\varepsilon S-\int\rho_{a/w^4}$ on the unit window is $1/(Tw^4)$ times $S-T\int\rho_a\,dt$ on the cell.

Use Lemma 5 with error $w^5$ and failure probability $w^8$. A cell is *failed* if the event of Lemma 5, moved to the sample by `iid_transfer`, does not hold. This has probability at most $Cw^8$. There are at most $Tw^{-8}$ cells, and their energies add up to at most $\Lambda T/\mathrm{lo}$. For part 1 consider the difference of the two quantities, and use Lemma 2 for each of them.

* *Energy at most one, not failed.* The contribution is at most $Tw^4\cdot w^5$ for each cell.
* *Energy at most one, failed.* By Lemma 2 it is at most a constant times $Tw^4(Q+w^6V)\le Tw^4(w^{-2}\mathbf 1_{\rm failed}+w^6Q^4+w^6V)$.
* *Energy more than one.* By Lemma 2 with $\mathcal A=w^{-3}$ it is at most $Tw^4(Cw^{-3}E+w^6V)$.
* *The last window.* It contributes at most $Tw^4(Q'+w^6V')$ and a term as in the third case.

The right sides do not depend on $H$ after summation. The mean of the sum is at most $C(1+\Lambda/\mathrm{lo})\,wT^2$ (`sum_cells`, `grid_sum`). Choose $w$ such that this is at most $\delta T^2$. Then $a_0=w^4a_0'$, where $a_0'$ is the constant of Lemma 5 for $w$.

*Given intervals.* All intervals $I$ share this one grid. A cell without an end point of an interval lies inside $I$ or outside $I$. The cells that contain an end point are treated like failed cells. Their number is bounded by twice the number of intervals, so it is at most $T$ for large $n$, and they contribute at most $Cw^2T^2$ in the mean. So $w$ and $a_0$ do not depend on the number of intervals.

*Part 2* uses Lemma 5(2) in the same way.

*Part 3.* Let $\kappa$ be the constant $\delta_0$ of Lemma 5(3) for error $w^5$ and probability $w^8$. Put $\delta_0=\kappa w^8/\mathrm{hi}$. The times $TF(D\cap[l,r])$ have measure at most $T\kappa w^8$. So at most $T$ cells are filled by $D$ to more than the fraction $\kappa$ (`full_cells`). They are treated like failed cells. In the other cells use Lemma 5(3). $\square$

The number of cells is of order $Tw^{-8}$, so the error per cell must be a small multiple of $Tw^8$. This is the reason why Lemma 5 is stated for energy one, and not only for curves that are nearly constant.

### 3.4 The deficit

**Lemma 7 (gain at a contact)** (`contact_gain` in `ContactGain.lean`). Let $B$ be a partition, $[l',r']$ an interval inside one bin of height $h\in(0,M]$ with $Y(l')=Y(r')=0$, and $x\in(l',r')$ with $Y(x)=0$. Let $g$ be a continuous integral function and $\int_{l'}^{r'}|g'-a|\le\frac{|a|}4(r'-l')$, $|a|\ge c$. Let $0<\beta<1$ and suppose that there is no observation in $[x,x+\beta/(nh))$ if $a>0$, and none in $[x-\beta/(nh),x)$ if $a<0$. There is $c_1=c_1(c,M,\beta)>0$ such that, for $n\ge n_0(c,M,\beta)$, adding knots at $l',r'$ and one more knot near $x$ lowers $L_g$ by at least $c_1n^{-3}$.

*Proof.* Knots at $l'$ and $r'$ do not change $H$. The numbers $nP_n[0,l')<nP_n[0,x)<nP_n[0,r')$ are distinct integers, and $nA$ has slope $nh$. So $x-l'$ and $r'-x$ are at least $1/(nh)\ge1/(nM)$. Let $s=\kappa_0/(n^2h)$ and $y=x+s$ if $a>0$, $y=x-s$ if $a<0$, with $\kappa_0\le\min(\beta,1/2)$. Then no observation lies between $x$ and $y$. So $\zeta:=A(y)-P_n[0,y)$ is $\kappa_0n^{-2}$ times the sign of $a$. Put $a_1=y-l'$, $b_1=r'-y$, $w=r'-l'$. Both are at least $1/(2nM)$. By `bin_gain` the split at $y$ gains
$$\frac{w\,\zeta\,(2\Delta-\zeta)}{a_1b_1},\qquad\Delta=\texttt{chordDev}\,g .$$
By `chord_slope`, $\Delta$ has the sign of $a$ and $|\Delta|\ge|a|a_1b_1/4$. If $\kappa_0\le c/(16M^2)$ then $|\zeta|\le|\Delta|$. The gain is at least $w|\zeta||\Delta|/(a_1b_1)\ge\frac c4w|\zeta|\ge\frac{c\kappa_0}{4M}n^{-3}$. $\square$

Robustness enters here. Without the condition on observations a jump may follow the contact at once. The number of such contacts is not small for free. It is small by Lemma 5(2) and Lemma 6(2).

**Lemma 8 (deficit)** (`deficit` in `Deficit.lean`). With probability tending to one, $S(H)-m(H)\le\varepsilon T^2$ for all near fits at once.

*Proof.* By Lemma 1, $S-m$ is the number of contacts of $B$. Let $B'$ be the completed partition. A contact $x$ is a knot of $B'$ between two occupied bins $[u,x)$ and $[x,v)$ of the same height $h$. We call $P=[u,v]$ the *piece* of $x$ (`Piece` in `DeficitPieces.lean`). Both bins hold at least one observation, so $x-u$ and $v-x$ are at least $1/(nh)$. Different contacts have different right bins and different left bins. So a set of contacts is at most as large as the number of up-crossings of some kind, if each of its contacts has such an up-crossing in its right bin, or each has one in its left bin. By Lemma 1 every one of these bins contains an up-crossing. A point lies in at most three pieces.

*Order of choice.* Fix $\varepsilon$ and the failure probability $\delta$. All bounds below hold outside events of total probability at most $\delta$ for large $n$. Choose $K$ by Lemma 4(3) with Markov's inequality, so after $\delta$. Choose $\Lambda$ such that $nL_f(H)\le\Lambda T$ for all near fits. On $K$ take $\beta$ and $\delta_0$ from Lemma 6 and $\varsigma'$ from the corollary of Lemma 2, for this $\Lambda$. After that choose the intervals $I_i\subset G$ with slopes $|a_i|\ge c$ such that $\frac{32}c\sum_i\int_{I_i}|f'-a_i|\le\delta_0/2$.

Sort the pieces (`contacts_card` in `DeficitCount.lean`).

1. *Pieces that are not inside one interval of $G$.* Such a piece lies outside $G$, or it contains an end point of an interval of $G$. So their number is at most $S([0,1]\setminus G)+6\,\#G$. Use Lemma 4(3). In the thin region the factor of the excess is small. In the flat region it may be large, but near fits have excess tending to zero.
2. *Bins of height $h>M:=2\,\mathrm{hi}$.* There $|H-f|\ge h/2$. A piece has $nh|P|\ge2$, so it costs at least $nh^2|P|/4\ge M/2$. A bin lies in at most two pieces. So there are at most $4nL_f(H)/M=O(T)$ such pieces.
3. *Long pieces, $|P|\ge1/T$.* There are at most $2T$ of them.
4. *Pieces with an observation too close to the contact.* If an observation lies in $[x,x+\beta/(nh))$, then the first one has $Y\in(-\beta,0]$. It is an up-crossing in the right bin that is not $\beta$-robust. If an observation lies in $[x-\beta/(nh),x)$, then the last one has $Y(x+)\in(0,\beta]$ after its jump. It is an up-crossing in the left bin that is not $\beta$-robust. Use Lemma 6(2) for both kinds.
5. *Pieces with $\int_P|g_n'-a_i|>\frac{|a_i|}4|P|$ and $2/(nM)\le|P|\le1/T$.* Let $|g_n'-f'|\le r_n+\nu_n$ as in (D), and let $\Psi_n=r_n+\sum_i\mathbf 1_{I_i}|f'-a_i|$. One of two things holds.
   * $\int_P\Psi_n>\frac c8|P|$. Then $P$ lies in a set $D_n$ that contains all intervals of length at least $2/(nM)$ with this property. By the weak type bound for the maximal function, $D_n$ can be chosen with $|D_n|\le\frac{32}c\int\Psi_n$. Because of the lower bound for the length, a finite union of intervals is enough (`exists_cover` in `DeficitCalm.lean`). $D_n$ does not depend on the sample, and $|D_n|\le\delta_0$ for large $n$ since $\int r_n\to0$. Use Lemma 6(3).
   * $\nu_n(y)>\frac c8$ for some $y\in P$. Then $W_n>\frac c8$ at all points of $[0,1]$ with distance at most $1/T$ from $y$, so on a whole cell of a grid of mesh about $1/T$. The number of such cells is at most $C_cT\int\min(1,W_n)=o_P(T)$. The times of all points with distance at most $1/T$ from such a cell lie in a bounded number of windows of length one (`exists_windows` in `DeficitGrid.lean`). These windows depend on the sample. Use the corollary of Lemma 2.
6. *All other pieces.* Lemma 7 applies with $g=g_n$. If every second contact is left out, the remaining pieces are disjoint. The changes in disjoint intervals can be made at the same time, so the gains add up. A near fit has at most $2\tau_nn^3/c_1=o(T^2)$ such pieces (`card_gain` in `DeficitGain.lean`), since $\tau_n=o(n^{-7/3})$. $\square$

### 3.5 The Borel law for the completed partition

**Lemma 9** (`completed_borel` in `ContentsCompleted.lean`). For each $k\ge1$ and $\varepsilon>0$, with probability tending to one, $|D_k(B')-p_km(B')|\le\varepsilon T^2$ for all $H$ of excess at most one.

*Proof.* *Outside $K$.* Let $\delta>0$. Choose $K$ by Lemma 4(4) for $\varepsilon/2$ and $\delta/2$. So $K$ depends on $\delta$. An occupied bin of $B'$ that is not inside a component of $K$ has its up-crossing outside $K$, or it contains an end point of a component. So there are at most $S(\mathcal Z)+2\,\#K$ such bins, where $\#K$ is the number of components (`occupied_outside` in `BorelCompleted.lean`). They contribute no more than this to the left side.

*One component* (`borel_on_interval` in `BorelCompleted.lean`). Let $f>0$ on $[l,r]$. The bins of $B'$ inside $[l,r]$ are consecutive. Let $s_0$ be the first and $s_M$ the last knot of $B'$ in $[l,r]$. We use the time interval $[nF(s_0),nF(s_M)]$, from the first to the last knot. Outside of it there is no complete bin. On it $F$ is strictly increasing. For $y$ in it let $x(y)=F^{-1}(y/n)$ and $\mathsf B(y)=nA(x(y))$. This is continuous and increasing. Let $\mathcal S$ be the set of the ranks $nP_n[0,s)$ of the knots $s\in[s_0,s_M]$, and for $\varrho\in\mathcal S$ let $y(\varrho)=nF(s)$ for the least knot $s$ of rank $\varrho$.

These data satisfy the conditions of `LocalFit` in `LocalFit.lean` (`exists_localFit` in `BorelLocal.lean`). They are the conditions of `FitData`, with $[0,n]$ replaced by $[nF(s_0),nF(s_M)]$, and with the condition `contact` only at times $y$ without an observation. At such a time $\mathsf B(y)=nP_n[0,x(y)]$ says $Y(x(y))=0$. So $x(y)$ is a knot of $B'$ or lies in an empty bin, and the left end of that bin is a knot of the same rank. The weaker condition is enough, because the block comparison uses `contact` only in intervals without an observation. The bins of $B'$ inside $[l,r]$ with $k$ observations are exactly the gaps of $\mathcal S$ equal to $k$, and the number of occupied bins inside $[l,r]$ is $|\mathcal S|-1$.

Now follow `MarkedMin.size_deviation` (`BorelCharge.lean`). Regular blocks: `BadSample` depends on the times $F(X_i)$ only, so `good_sample` holds for $f$. Blocks on which $\mathsf B(y)-y$ moves: `charge_moves`, with the energy $E$ of the curve that equals $u$ on $[l,r]$ and is constant outside (`BorelCurve.lean`). By (3.1) $E\le nL_f(H)/\mathrm{lo}$. Blocks that hold a knot: `holds_card`, where $U$ bounds the near time of all curves of this energy at once. The error for the bins inside $[l,r]$ is at most (`inside_deviation`)
$$\eta\,m(B')+18q^8+5q^{32}E+55Uq^{-2},\qquad q=\mathrm{slow}(n)\to\infty,\quad q^{64}\le T.$$
Here $E=O_P(T)$, and $U\le qT^2$ with probability tending to one. So the last three terms are $O_P(T^2/q)$. Since $m(B')=S=O_P(T^2)$ by `Dens.majorant` for $B'$, the claim follows with $\eta$ small. For fixed $\delta$ there are finitely many components. $\square$

### 3.6 A lower bound for all near fits

**Lemma 10** (`ups_lower` in `LowerCount.lean`). There is $c_f>0$ such that with probability tending to one $S(H)\ge c_fT^2$ for all $H$ of excess $e\le c_f$.

*Proof.* Near a Lebesgue point of $f'$ with $f>0$ and $f'\ne0$ the choices of [H1Counts](../lean/H1Counts/Main.lean) give an interval $[A,B]$ with a slope $a$, a calm set $O$, and constants $d,\beta,q_1>0$, $L\ge1$ and $0<\kappa_1\le1$ (`exists_site`). In time $t=TF(x)$ a block is $[p,p+2d]$, and its extended interval is $(p-4L,p+2d+4L]$. With probability tending to one there are at least $q_1T$ blocks with pairwise disjoint extended intervals in the middle half of $[A,B]$ that have three properties (`Site.blocks`): the path $Z$ is nearly constant on the two buffers of length $4L$ and grows at most linearly away from the block, the jumps in the block are good, and the extended interval contains little of $O$ and has a small $\int(f'-a)^2$. Every $H$ of small excess has a small loss, so for large $n$ its bins that meet the middle half of $[A,B]$ lie in $[A,B]$.

*One block* (`Blk.cases` in `LowerSample.lean`). For each $H$ and each of these blocks one of three things holds.

1. At least $\beta T\sqrt d$ up-crossings have their times in $[p,p+2d]$.
2. There are two knots of $H$ with times in the extended interval and a change between them that lowers $L_f$ by more than $\kappa_1/n$.
3. A bin of $H$ covers a stretch of length $2L$ of the extended interval, and a split at the middle of the stretch lowers $L_f$ by at least $\ell/(2Ln)$, where $\ell$ is the length of the bin in time.

Look at the outer half of each buffer. If both contain a knot, then the argument of `NearOn.block` between these knots gives 1 or 2 (`block_of_knots` in `LowerBlock.lean`). If one of them has no knot, a bin covers it. The bin is at least $2L$ long, the slope of $f$ is close to $a$, and the path grows at most linearly. So the bias beats the noise, and the gain of the split grows at least like the length of the bin (`cover_gain` in `LowerGain.lean`).

*Many blocks* (`moves_card` in `LowerMoves.lean`). Make the changes of case 2 and the splits of case 3 for all blocks at once. The intervals between the knots in case 2 are disjoint for different blocks. A long bin contains no knot in its interior, so it is disjoint from them. The same long bin may serve several blocks. It is split once. Their stretches are disjoint, so there are at most $\ell/(2L)$ such blocks, and this is at most $n$ times the gain. Changes on disjoint intervals between knots add up (`gains_le` in `LowerReplace.lean`), and no partition has a loss below $L_f^*$. So
$$\kappa_1\#\{\text{case 2}\}+\#\{\text{case 3}\}\le n(L_f(H)-L_f^*)\le eT .$$
At most $eT/\kappa_1$ blocks are not in case 1. Therefore (`sample_ups`)
$$S(H)\ge\Bigl(q_1-\frac e{\kappa_1}\Bigr)T\cdot\beta T\sqrt d .$$
Take $c_f=\min(\kappa_1q_1/2,\ q_1\beta\sqrt d/2)$. The excess enters directly, and no concentration of $L_f(H)$ is used. $\square$

**A long bin is expensive** (`flat_cost` in `PerturbedBlock.lean`). Let $P$ be an interval of length $w$ with $\int_P|f'-a|\le\frac{|a|}8w$. Then $\int_P(h-f)^2\ge\frac1{40}a^2w^3$ for every constant $h$. Indeed $f$ differs from a line of slope $a$ by at most $|a|w/8$, and a line of slope $a$ has distance at least $|a|w^{3/2}/\sqrt{12}$ from the constants. Finally $(12^{-1/2}-\frac18)^2>\frac1{40}$. This is used in Lemma 16.

### 3.7 Proof of Theorem A

Theorem A is `contents_law` in `Contents.lean`. Let $\varepsilon>0$, and choose $k_0$ with $\sum_{k\le k_0}p_k\ge1-\varepsilon/4$. All near fits have excess $o_P(1)$ (`near_excess` in `DeficitSetup.lean`). Let $\varepsilon'>0$. By Lemma 8, $m(B')-m(B)\le\varepsilon'T^2$ for all near fits. Lemma 1 gives
$$|D_k(B)-p_km(B)|\le|D_k(B')-p_km(B')|+3\bigl(m(B')-m(B)\bigr),$$
and by Lemma 9 the right side is at most $4\varepsilon'T^2$ for the finitely many $k\le k_0$. By Lemmas 8 and 10, $m(B)\ge\frac12c_fT^2$. So $\sum_{k\le k_0}|D_k/m-p_k|\le\varepsilon/4$ if $\varepsilon'$ is small, depending on $\varepsilon,k_0,c_f$. Both sequences sum to one, so the sum over all $k$ is at most twice this sum plus twice the tail $\sum_{k>k_0}p_k$ (`scheffe`). This is at most $\varepsilon$. All events used here have probability tending to one, and there are finitely many of them. $\square$

## 4. The Gaussian mesh model

The lemmas of this section are proved in `oracle/lean/SharpCount`. The lemmas for the unit model are in the namespace `OracleCount.SharpCount.Mesh`. Lemmas 13, 14 and 15 are `rigidity`, `exists_tubeDensity` and `tiltRisk_scale` in `OracleCount.SharpCount`.

**The model.** Let $\delta\in(0,1]$ and let $g_0,g_1,\dots$ be independent standard normal variables. The mesh points are $0,1,\dots,m$, and $x$ stands for the position $x\delta$. The path is $W_x=\sqrt\delta\sum_{l<x}g_l$ (`path`). The length of the chain is $M=m\delta$. For mesh points write $d(x,y)=|x-y|\delta$.

A **partition** $\pi$ is a finite set of mesh points, its knots. It is used between two of its knots $p<q$. A cell $x$ is the interval from $x$ to $x+1$. Its bin $[i,j]$ has as ends the last knot $i\le x$ and the first knot $j>x$ (`lo`, `hi`). Let $w=d(i,j)$ and
$$
s=\frac{W_j-W_i}w,\qquad I(x)=W_i+s\,d(i,x),\qquad \mathrm b(x)=\tfrac12d(i,x)\,d(x,j).
$$
The cost and the tube mass of the cell are
$$
\mathrm c_\pi(x)=\delta\Bigl(s^2+\frac{w^2}{12}\Bigr),\qquad \phi_\pi(x)=\delta\,\rho_a\bigl(W_x-I(x)-\mathrm b(x)\bigr)
$$
(`cst`, `tub`). The cells of one bin have the total cost $(W_j-W_i)^2/w+w^3/12$, which is `modelCost 1 1 δ`. All totals are sums over cells:
$$
\mathrm{cost}_{pq}(\pi)=\sum_{x=p}^{q-1}\mathrm c_\pi(x),\qquad \Phi_{pq}(\pi)=\sum_{x=p}^{q-1}\phi_\pi(x)
$$
(`tot`). So a statement about a part of the chain never needs a change of the partition. Since $0\le\rho_a\le1/a$, $0\le\Phi_{pq}\le d(p,q)/a$.

For real $\eta$ let $V_\eta(p,q)$ be the least value of $\mathrm{cost}_{pq}+\eta\Phi_{pq}$ over the partitions with knots $p,q$ (`best`), and $V=V_0$. It is attained, and it is the chain optimum `opt` (`best_zero`, `exists_best`). Hence $\mathbb EV(0,m)=$ `modelRisk 1 1 δ m` and $\mathbb EV_\eta(0,m)=$ `tiltRisk a 1 1 δ η m` (`modelRisk_eq`, `tiltRisk_eq`). Let $\mathrm{exc}_{pq}(\pi)=\mathrm{cost}_{pq}(\pi)-V(p,q)$. Three facts are used all the time.

* $V_\eta(p,q)\le V_\eta(p,r)+V_\eta(r,q)$ (`best_add`).
* If $s<e$ are knots of $\pi$ in $[p,q]$, then $\mathrm{exc}_{se}(\pi)\le\mathrm{exc}_{pq}(\pi)$ (`local_excess`).
* $|V_\eta(p,q)-V(p,q)|\le|\eta|\,d(p,q)/a$ (`best_til_near`).

A new knot $k$ in a bin $[i,j]$, with $\alpha=d(i,k)$, $\beta=d(k,j)$, $w=\alpha+\beta$, gives (`stepOf_split`)
$$
\text{old cost}-\text{new cost}=\frac{\alpha\beta w}4-\frac{D^2w}{\alpha\beta},\qquad D=W_k-I(k). \tag{4.1}
$$

For $\eta>0$ let
$$
A^+_\eta=\frac{V_\eta-V}\eta,\qquad A^-_\eta=\frac{V-V_{-\eta}}\eta .
$$
For every $\pi$ (`best_tilt_le`)
$$
A^+_\eta-\frac{\mathrm{exc}(\pi)}\eta\le\Phi(\pi)\le A^-_\eta+\frac{\mathrm{exc}(\pi)}\eta. \tag{4.2}
$$
$V_\eta$ is a minimum of affine functions of $\eta$, so it is concave in $\eta$. Hence $A^+_\eta$ decreases and $A^-_\eta$ increases in $\eta$. (Section 5 uses this. The Lean proof of Lemma 14 needs only `tiltRisk_concave`, which is concavity at zero.) The **second difference** is
$$
\Gamma(p,q)=2V(p,q)-V_\eta(p,q)-V_{-\eta}(p,q)=\eta(A^-_\eta-A^+_\eta)
$$
(`gapOf`). If $\pi$ and $\pi'$ attain $V_{-\eta}$ and $V_\eta$, then (`gapOf_eq`)
$$
\Gamma(p,q)=\eta\bigl(\Phi_{pq}(\pi)-\Phi_{pq}(\pi')\bigr)-\mathrm{exc}_{pq}(\pi)-\mathrm{exc}_{pq}(\pi'). \tag{4.3}
$$
In particular $0\le\Gamma(p,q)\le\eta\,d(p,q)/a$ (`gapOf_nonneg`, `gapOf_le`).

*Files.* `Chains.lean` has the partitions, `best`, (4.2) and (4.3). `MeshCost.lean` has the cost, the tube mass, (4.1) and the link with SharpRisk.

### 4.1 Local facts

**Linear growth** (`exists_growth`, `growth_tail` in `Osc.lean`). Say that $W$ has growth $Y$ at $z$ if
$$
|W_x-W_z|\le Y\,(1+d(x,z))\qquad\text{for all mesh points }x\le m
$$
(`Grow`). There is a constant $C$ such that for all $\delta\le1$, $m$ and $z$ the path has growth $Y$ at $z$ for a random variable $Y\ge0$ with $\mathbb EY^4\le C$. So growth $y$ at $z$ fails with probability at most $Cy^{-4}$.

*Proof.* Let $S_d=\sum_{l<d}g_l$ and $\mu_4=\mathbb Eg_0^4$. Then $\mathbb ES_d^4=d^2\mu_4$. Define $T_0=g_0^4$ and
$$
T_{J+1}(g)=T_J(g)+\tfrac{216}{125}T_J(g_{2^J+\cdot})+216\,S_{2^J}^4 .
$$
By $(x+y)^4\le216x^4+\frac{216}{125}y^4$ and induction, $S_d^4\le T_J$ for all $d\le2^J$. Also by induction $\mathbb ET_J\le170\mu_44^J$. Choose $j$ with $1\le2^j\delta\le2$ and put $Z=16\delta^2\sum_i16^{-i}T_{j+i}$, where the sum is finite and covers all $d\le m$. Then $\mathbb EZ\le170\cdot86\,\mu_4$. If $i$ is the least index with $d\le2^{j+i}$, then $16^i\le16(1+d\delta)^4$, so $(\sqrt\delta S_d)^4\le Z(1+d\delta)^4$. Apply this to the increments after $z$ and to the reflected increments before $z$. Let $Y^4$ be the sum of the two $Z$. $\square$

In the next statements $p,q$ are knots of $\pi$ and $\mathrm{exc}_{pq}(\pi)\le1$.

**(L1)** (`short_bin` in `LocalBins.lean`). Let $W$ have growth $Y$ at $z\in[p,q)$, and let the cell $x\in[p,q)$ satisfy $z\le x$ and $d(z,x)\le1$. Then the bin of $x$ has length at most $72(1+Y)$.

*Proof.* Let $w>72(1+Y)$ be the length. On the bin $W$ differs from $W_z$ by at most $Y(2+w)$, and so does $I$. So $|D|\le4Yw$ at every point. Split at the middle, up to one cell. Then $\alpha\beta\ge w^2/9$, and by (4.1) the gain is at least $\frac{w^3}{36}-144Y^2w\ge144w>1$. This contradicts $\mathrm{exc}\le1$ on the bin. $\square$

**(L2)** (`energy_bound` in `LocalBins.lean`). Let $w=d(p,q)$. Then
$$
\sum_{x=p}^{q-1}\delta s_\pi(x)^2\le\mathrm{cost}_{pq}(\pi)\le\frac{(W_q-W_p)^2}w+\frac{w^3}{12}+1 .
$$
*Proof.* Compare with a single bin. $\square$

Here $s_\pi(x)$ is the slope on the bin of $x$. Three consequences follow from (L1) and (L2), applied between the ends of the bins that contain the points in question.

* If $W$ has growth $Y$ at $z\in[p,q)$, then $|W_z-I_\pi(z)|\le148(1+Y)^2$ (`base_close` in `GoodWindow.lean`).
* If $W$ has growth $Y$ at $z$ and $e\subset[p,q]$ is an interval of length at most one that starts at $z$, then $\int_e|s_\pi|\le2000(1+Y)^2$ (`cell_slope`).
* If $Q\subset[p,q)$ has length between $1$ and $K'$ and $W$ has growth $Y$ at both ends of $Q$, then $\int_Qs_\pi^2\le E(Y,K')$ with an explicit polynomial $E$ (`window_energy`, `energyBound` in `GoodWindow.lean`).

Integrals over mesh intervals stand for sums over cells with weight $\delta$. No bound depends on $\delta$, on $m$ or on $p,q$.

### 4.2 Pinning

Call $c$ **$\gamma$-flat** at $x$ if $|W_x-W_c|\le\gamma$ when $d(x,c)\le2$, and $|W_x-W_c|\le d(x,c)^2/32$ when $d(x,c)\ge2$ (`Flat`).

**Lemma 11** (`pin_cut` in `Pinning.lean`). Let $0<\gamma\le\frac1{64}$, $\delta\le\frac1{64}$, and let $G$ be an integer with $\gamma/2\le G\delta\le\gamma$. Let $|\eta|\le a/10$, $s+G\le c\le e-G$, and let $c$ be $\gamma$-flat at all $x\in[s,e]$. Then
$$
V_\eta(s,c)+V_\eta(c,e)\le V_\eta(s,e)+6\gamma+8\frac{|\eta|}a . \tag{4.4}
$$

*Proof.* Let $\pi$ attain $V_\eta(s,e)$. Let $p$ be the last knot with $p\le c-G$ and $q$ the first knot with $q\ge c+G$. Put $\kappa=|\eta|/a$ and $\theta=G\delta$. Consider the left side, with $h=d(p,c)\ge\theta$. The right side is the mirror image.

*Old cost.* A cell in $[p,c-G)$ lies in the bin that starts at $p$. This bin ends after $c-G$, so its length is at least $h-\theta$. Hence the cells in $[p,c-G)$ cost at least $(h-\theta)^3/12$. The cells in $[c+G,q)$ give the same bound on the right. These are different cells, also when $[p,q]$ is a single bin.

*New cost.* Let $U=V(p,c)$. If $h\le2$, use one bin. Since $h\ge\gamma/2$, $U\le\gamma^2/h+h^3/12\le2\gamma+h^3/12$. If $h\ge2$, use two bins with lengths that differ by at most $\delta$. The value at the far end differs from $W_c$ by at most $h^2/32$, and the value in the middle by at most $h^2/118$. This gives $U\le0.03h^3$.

*Comparison.* The tilt changes the old and the new value on this side by at most $\kappa h$ each. It is enough that
$$
U+2\kappa h\le\frac{(h-\theta)^3}{12}+3\gamma+4\kappa .
$$
For $h\le2$ this holds since $h^3-(h-\theta)^3\le12\gamma$. For $h\ge2$ it holds since $(h-\theta)^3/12\ge0.08h^3$ and $0.05h^3\ge2\kappa(h-2)$. Add both sides, and use `best_add` on $[s,p]\cup[p,c]$ and on $[c,q]\cup[q,e]$. $\square$

No condition on $W$ near $c$ is needed beyond flatness, and nothing is said about knots of $\pi$ near $c$. With `best_add` for $\eta=0$ and Lemma 11 for $\pm\eta$ (`pin_gap`):
$$
\Gamma(s,e)\le\Gamma(s,c)+\Gamma(c,e)+12\gamma+16\frac\eta a . \tag{4.5}
$$

**Lemma 12** (`flat_prob` in `Pins.lean`, `stay_prob` in `Flat.lean`). For $0<\gamma\le\frac1{64}$ there are $p_0>0$ and $\delta_0>0$ that depend on $\gamma$ only, such that for $\delta\le\delta_0$ and all $\Lambda\le c$, with probability at least $p_0$, $c$ is $\gamma$-flat at all $x$ with $|x-c|\le\Lambda$.

*Proof.* The increments before and after $c$ are independent, and by reflection both sides have the same probability. So consider the sums $S_d=\sqrt\delta\sum_{l<d}g_l$ on one side.

*Near part.* Cut the cells into blocks of $2^J$ cells, where $2^J\delta\in[\iota/2,\iota]$. By $\mathbb ET_J\le170\mu_44^J$ and Markov's inequality, a block has all its partial sums below $\gamma/2$ with probability at least $\frac34$ if $\iota$ is small depending on $\gamma$. By symmetry such a block has a total $\ge0$ with probability at least $\frac38$, and a total $\le0$ with the same bound. In each block ask for the sign opposite to the sign of the current value. Then $|S|\le\gamma/2$ at the ends of the blocks and $|S|\le\gamma$ in between. For $k$ blocks the probability is at least $(3/8)^k$. Take $k=\lceil2L_0/\iota\rceil$, so that the blocks cover length $L_0$.

*Far part.* Let $d_0$ be the end of the near part. With probability at least $\frac12$ the increments after $d_0$ have growth $y$, for a constant $y$. If $L_0=64(y+1)$, then for $u=d\delta\ge L_0$
$$
|S_d|\le\gamma+y(1+u)\le\frac{u^2}{32}.
$$
The two parts are independent. In the near part $|S_d|\le\gamma\le u^2/32$ also for $u\ge2$. So $p_0=\bigl(\frac12(3/8)^k\bigr)^2$. $\square$

**Pins** (`no_pin` in `Pins.lean`, `pick` in `Block.lean`, `closed_flat` and `pin_constants` in `Constants.lean`). A *row* is an interval of $2N\Lambda$ cells with the $N$ candidates $c_k=b+(2k+1)\Lambda$. Their $\Lambda$-neighbourhoods are disjoint. The *pin* of the row is a candidate that is $\gamma$-flat at all points of its neighbourhood, by a fixed rule if there are several, and some fixed candidate if there is none. It depends on the increments in the row only. The row is *closed* if there is such a candidate and $W$ has growth $\Lambda\delta/64$ at all candidates.

* If the row is closed and $\Lambda\delta\ge2$, the pin $c$ is $\gamma$-flat at all points of the chain. For $u=d(x,c)\ge\Lambda\delta$ the growth gives $|W_x-W_c|\le\frac{\Lambda\delta}{64}(1+u)\le\frac{u^2}{32}$.
* The row is not closed with probability at most $(1-p_0)^N+NC(\Lambda\delta/64)^{-4}$. For given $\gamma$ this is as small as wanted if $N$ is large, and then $\Lambda\delta$ is large.

### 4.3 Rigidity

**Lemma 13** (`rigidity` in `Rigidity.lean`). For $a,\vartheta>0$ there are $\eta,M_0,\delta_0>0$ such that for all $\delta\le\delta_0$ and all chains of length $M=m\delta\ge M_0$
$$
\mathbb E\bigl[2V-V_\eta-V_{-\eta}\bigr]\le\vartheta\,\eta\,M .
$$

The left side is $\mathbb E\,\Gamma(0,m)$ (`risk_gap`). The proof bounds $\Gamma(0,m)$ for each path. It uses two scales. A *cell interval*, or $e$, has $H$ cells and length $r'=H\delta\in[r/2,r]$. A *window* $Q$ has $2n$ cell intervals. A *block* has two rows of candidates and $N_w$ windows between them.

**Constants**, in the order in which they are chosen (`window_constants`, `pin_constants` in `Constants.lean`). Put $\tau=\vartheta/8$ and $\vartheta'=a\vartheta/16$.

1. The growth constant $Y$.
2. The window length $K$, with $288(1+Y)/a\le\frac\tau2K$. Windows have length between $K$ and $3K$.
3. The tolerance $\sigma=a^2\tau/24$ for the interpolations.
4. The length $r\le1$ of a cell interval, with $6\sqrt{rE}\le\sigma/3$ for the energy bound $E=E(Y,3K)$, then $n=\lceil K/r\rceil$.
5. The slope tolerance $\rho$ with $2n^2\rho\le1$ and $4n\rho\le\sigma/3$.
6. The shift $t\le1$.
7. The excess tolerance $x_*\le\min(1,\frac12t\rho,\frac{5\sigma^2}{12K})$.
8. $\gamma=\min(\frac1{64},\frac{\vartheta ax_*}{576})$.
9. The number $N$ of candidates and the length $L$. The neighbourhoods have $\Lambda\delta\in[L,2L]$.
10. The number $N_w$ of windows in a block. Let $\ell$ be the length of a block and $R=8NL+3KN_w$. Then $R/3\le\ell\le R$.
11. $\eta=ax_*/R$, and last $\delta_0$ and $M_0=8R/(a\vartheta)$.

The shift $t$ is chosen before $\gamma$ and before the block length. This is possible since the bound in step 1 does not depend on the block.

*Step 1, slopes* (`ShiftCost.lean`, `Shift.lean`). Let $e$ be a cell interval of length $r'\le1$, and let $p\le e\le q$. Let $E(x)$ be the length of the part of $e$ before $x$. For a partition $\pi$ with knots $p,q$ (`cost_bend`)
$$
\mathrm{cost}^{W+uE}_{pq}(\pi)=\mathrm{cost}^W_{pq}(\pi)+2u\int_es_\pi+u^2r_\pi,\qquad0\le r_\pi\le r'. \tag{4.6}
$$
Let $V^u$ be the least cost on $[p,q]$ for the path $W+uE$, and
$$
\mathcal D_e=2V^0-V^t-V^{-t}+2r't^2 .
$$
Use $\pi$ for $u=-t$ and $\pi'$ for $u=t$. This gives (`slope_compare`)
$$
2t\Bigl(\int_es_\pi-\int_es_{\pi'}\Bigr)\le\mathcal D_e+\mathrm{exc}_{pq}(\pi)+\mathrm{exc}_{pq}(\pi'). \tag{4.7}
$$
With $\pi=\pi'$ optimal, $\mathcal D_e\ge0$ (`second_nonneg`).

*Claim* (`second_mean`). Let $p=P$ and $q=P'$ be random mesh points on the two sides of $e$ that do not change when a constant is added to the increments in $e$. Then $\mathbb E\mathcal D_e\le C_1t^2$ for $0<t\le1$. The constant $C_1$ is absolute.

*Proof of the claim.* Let $\mathcal A(W)=V^0-V^{-t}$. Then $V^t-V^0=\mathcal A(W+tE)$, since the ends do not change. So $\mathcal D_e=\mathcal A(W)-\mathcal A(W+tE)+2r't^2$. The law of $W+tE$ has the density $\Psi=\exp(t\int_edW-t^2r'/2)$ with respect to the law of $W$. Therefore
$$
\mathbb E\bigl[\mathcal A(W)-\mathcal A(W+tE)\bigr]=\mathbb E\bigl[\mathcal A(1-\Psi)\bigr]\le\tfrac12\mathbb E\mathcal A^2+\tfrac12\mathbb E(1-\Psi)^2\le\tfrac12\mathbb E\mathcal A^2+t^2r',
$$
since $\mathbb E(1-\Psi)^2=e^{t^2r'}-1\le2t^2r'$ (`shift_diff`). To bound $\mathcal A$, use the optimal partition of each of the two paths for the other path, with (4.6). If $W$ has growth $Y$ at the start of $e$, then $W-tE$ has growth $Y+1$ there. By `cell_slope`, $|\mathcal A|\le4001\,t\,(2+Y)^2$ (`first_diff`). The fourth moment of $Y$ is bounded, so $\mathbb E\mathcal A^2\le Ct^2$. $\square$

*Step 2, good windows* (`Window` in `GoodWindow.lean`, `window_prob` in `WindowProb.lean`). Let $Q$ be a window with left end $y$, middle $y'$ and right end $y''$. It is good if

* (a) $W$ has growth $Y$ at $y$, $y'$ and $y''$,
* (b) $|W_y-2W_{y'}+W_{y''}|>4\cdot148(1+Y)^2+1$,
* (c) $|W_j-W_{j'}|\le\sigma/3$ for $j,j'$ in the interior of the union of two neighbouring cell intervals of $Q$,
* (d) $\mathcal D_e\le t\rho$ for all $2n$ cell intervals $e$ of $Q$.

It fails to be good with probability at most $2\vartheta'$ (`window_constants`):

* (a) fails with probability at most $3CY^{-4}$. Choose $Y$ large.
* The second difference in (b) is $N(0,|Q|)$ with $|Q|\ge K$. So (b) fails with probability at most $(4\cdot148(1+Y)^2+1)K^{-1/2}$. Choose $K$ large.
* By the fourth moment bound of 4.1, (c) fails for one pair of cell intervals with probability at most $Cr^2\sigma^{-4}$. There are at most $2n$ pairs and $2nr'\le3K$. So the total is at most $CKr\sigma^{-4}$. Choose $r$ small.
* By the claim and Markov's inequality (d) fails with probability at most $2n\,C_1t/\rho$. Choose $t$ small.

*Step 3, two partitions on a good window* (`window_tube` in `GoodWindow.lean`). Let $p\le y$ and $q>y''$ be knots of $\pi$ and $\pi'$, let both partitions have excess at most $z\le1$ on $[p,q]$, and let $|\int_e(s_\pi-s_{\pi'})|\le\rho$ for all cell intervals $e$ of $Q$. Let $E=E(Y,3K)$. By `window_energy`, $\int_Qs^2\le E$ for both. The proof uses $6\sqrt{rE}\le\sigma/3$, which is a condition on $r$.

(i) *There are two close knots* (`close_knots` in `TwoChains.lean`). There are two neighbouring cell intervals whose union contains a knot of $\pi$ and a knot of $\pi'$ in its interior. Suppose not. Then for each pair of neighbours $e,e^+$ one of $\pi,\pi'$ has no knot there, and its slope is constant on $e\cup e^+$. The integrals of $s_\pi$ over $e$ and $e^+$ then differ by at most $2\rho$. Let $A_k$ be the integral of $s_\pi$ over the $k$-th cell interval. Then $|A_{n+k}-A_k|\le2n\rho$, and
$$
|I_\pi(y)-2I_\pi(y')+I_\pi(y'')|=\Bigl|\sum_{k<n}(A_{n+k}-A_k)\Bigr|\le2n^2\rho\le1 .
$$
By (a) and `base_close`, $|W-I_\pi|\le148(1+Y)^2$ at $y,y',y''$. This contradicts (b).

(ii) *The interpolations agree* (`itp_close` in `TwoChains.lean`). Let $j,j'$ be the two knots in (i). There $I_\pi(j)=W_j$ and $I_{\pi'}(j')=W_{j'}$. By (c) and the energy bound
$$
|I_\pi(j)-I_{\pi'}(j)|\le|W_j-W_{j'}|+|I_{\pi'}(j')-I_{\pi'}(j)|\le\tfrac\sigma3+2\sqrt{rE}.
$$
Between the left end of $Q$ and any other point of $Q$ the difference $I_\pi-I_{\pi'}$ changes by at most $2n\rho+2\sqrt{rE}$: whole cell intervals contribute at most $\rho$ each, and a part of one contributes at most $2\sqrt{rE}$. So on all of $Q$
$$
|I_\pi-I_{\pi'}|\le\tfrac\sigma3+4n\rho+6\sqrt{rE}\le\sigma .
$$

(iii) *Knots of one partition in a bin of the other* (`inner_knot`, `cross_knot`). Let $k$ be a knot of $\pi'$ inside a bin of $\pi$ of length $w\le3K$ in $Q$, at distances $\alpha,\beta$ from its ends. Then $W_k-I_\pi(k)=I_{\pi'}(k)-I_\pi(k)$ has absolute value at most $\sigma$. The gain in (4.1) is at most $z$. So
$$
\alpha\beta\le\zeta:=\sqrt{12zK+4\sigma^2}.
$$
The same holds with $\pi,\pi'$ exchanged.

(iv) *The bumps agree* (`bump_close`, `cell_tube`). Let $x$ be a cell whose bins $[i,j]$ in $\pi$ and $[i',j']$ in $\pi'$ lie in $Q$. In units of length
$$
2(\mathrm b-\mathrm b')=(i'-i)(j-x)+(x-i')(j-j').
$$
If $i\le i'$ and $j'\le j$, both terms are nonnegative. They are at most $(i'-i)(j-i')$ and $(j'-i)(j-j')$, so at most $\zeta$ by (iii). If $i\le i'$ and $j\le j'$, the terms have opposite signs, and their absolute values are at most $(i'-i)(j-i')\le\zeta$ and $(j-i')(j'-j)\le\zeta$. The other two cases follow by exchange. So $|\mathrm b-\mathrm b'|\le\zeta$. Since $\rho_a$ has Lipschitz constant $a^{-2}$, the tube masses of the cell $x$ differ by at most $\delta(\sigma+\zeta)a^{-2}$.

The other cells of $Q$ lie in a bin that contains an end of $Q$. By (L1) their total length is at most $4\cdot72(1+Y)$ for both partitions together. So
$$
|\Phi_Q(\pi)-\Phi_Q(\pi')|\le3K\,\frac{\sigma+\zeta}{a^2}+\frac{288(1+Y)}a .
$$
For $z\le x_*$ we have $\zeta\le3\sigma$. With the choice of $\sigma$ and $K$ the right side is at most $\tau K$.

*Step 4, between two pins* (`core_gap` in `Block.lean`). Let $c<c'$ be the pins of the two rows of one block. Let $\pi,\pi'$ attain $V_{-\eta}(c,c')$ and $V_\eta(c,c')$, with excess $z,z'$ on $[c,c']$. By (4.3) there are two cases.

* $z+z'>x_*$. Since $\eta\,d(c,c')/a\le\eta R/a=x_*$, (4.3) gives $\Gamma(c,c')<0$.
* $z+z'\le x_*$. Then (4.7) in both orders and (d) give $2t|\int_e(s_\pi-s_{\pi'})|\le t\rho+x_*\le2t\rho$ on good windows, so step 3 applies. On the other windows and outside the windows use $0\le\phi\le\delta/a$.

In both cases
$$
\Gamma(c,c')\le\frac\eta a\bigl(\text{length of }[c,c']\text{ outside the windows}\bigr)+\eta N_w\tau K+\frac\eta a\sum_{Q\text{ not good}}|Q| . \tag{4.8}
$$
In (d) the ends are the pins $c,c'$. They depend on the increments in the rows only, so the claim applies to them (`pick_shift`).

*Step 5, sum over the blocks* (`BlockMean.lean`). Let the blocks be $[jB,(j+1)B]$ with $j<N_b=\lfloor m/B\rfloor$ and $B\delta=\ell$. Write $\lambda(i,j)=\eta\,d(i,j)/a$. For block $j$ let
$$
Z_j=24\gamma+32\frac\eta a+\frac\eta a4N\Lambda\delta+\eta N_w\tau K+\frac\eta a\sum_{Q\text{ not good}}|Q|+\frac{\eta\ell}a\,\#\{\text{rows of the block that are not closed}\}.
$$
Then for all $j\le N_b$ and all $s\le jB$ (`chain_blocks`)
$$
\Gamma(s,m)\le\lambda(s,jB)+\sum_{i\ge j}Z_i+\lambda(N_bB,m). \tag{4.9}
$$
The proof is by induction from $j=N_b$ downwards. For $j=N_b$ this is `gapOf_le`. Let $j<N_b$. If a row of block $j$ is not closed, then $Z_j\ge\lambda(jB,(j+1)B)$, and (4.9) for $j+1$ with the same $s$ is enough. If both rows are closed, the pins $c,c'$ are flat on the whole chain. Use (4.5) at $c$ and at $c'$:
$$
\Gamma(s,m)\le\Gamma(s,c)+\Gamma(c,c')+\Gamma(c',m)+24\gamma+32\frac\eta a .
$$
Here $\Gamma(s,c)\le\lambda(s,c)$, $\Gamma(c,c')$ is bounded by (4.8), and $\Gamma(c',m)$ is bounded by (4.9) for $j+1$ and $s=c'$. The lengths in the rows add up to $4N\Lambda\delta$ (`block_case`).

*Step 6, the mean* (`block_mean`, `block_total`). Each of the following is at most $\frac\vartheta8\eta\ell$.

* $24\gamma$, by the choice of $\gamma$ and $\eta\ell\ge\eta R/3=ax_*/3$.
* $32\eta/a$ and $\frac\eta a4N\Lambda\delta\le\frac\eta a8NL$, since $N_wK\ge(64NL+256)/(a\vartheta)$ and $\ell\ge N_wK$.
* $\eta N_w\tau K$, since $\tau=\vartheta/8$.
* The mean of the term with the windows that are not good. It is at most $2\vartheta'\eta\ell/a$.
* The mean of the term with the rows that are not closed. It is at most $2\vartheta'\eta\ell/a$, since $N$ and $L$ are chosen such that a row is not closed with probability at most $\vartheta'$.

So $\mathbb EZ_j\le\frac68\vartheta\eta\ell$. The remainder is $\lambda(N_bB,m)\le\eta R/a\le\frac\vartheta8\eta M$ for $M\ge M_0$. Now (4.9) with $j=0$, $s=0$ proves the lemma. $\square$

No limit $M\to\infty$ or $\delta\to0$ is taken. The constants do not depend on $\delta$ and $M$.

### 4.4 The tube density

**Lemma 14** (`exists_tubeDensity` in `TubeDensity.lean`). For $a>0$ there is $\omega(a)\in[0,1/a]$ with the following property. For every $\vartheta>0$ there are $\eta,M_0,\delta_0>0$ such that $|\mathbb EA^\pm_\eta/M-\omega(a)|\le\vartheta$ for all $\delta\le\delta_0$ and $M=m\delta\ge M_0$.

The number $\omega(a)$ is `tubeDensity a`. For real $\eta$ let $v_\eta(\delta,m)=\mathbb EV_\eta(0,m)$.

*Step 1, refinement* (`cell_refine`, `best_refine`, `tiltRisk_refine` in `Refine.lean`). Join $q$ cells of width $\delta$ to one cell of width $D=q\delta$. The path at the coarse mesh points is a path of the model with mesh $D$ (`path_group`). Let $\pi$ be a partition of the coarse mesh. As a partition of the fine mesh it has the same cost. In a coarse cell with left end $p$, in a bin of length $w$ and slope $s$, the argument of $\rho_a$ at a fine mesh point $x$ differs from the argument at $p$ by at most
$$
|W_x-W_p|+D|s|+\tfrac12Dw\le|W_x-W_p|+D\Bigl(1+3\Bigl(s^2+\frac{w^2}{12}\Bigr)\Bigr).
$$
Sum over the cells with weight $\delta a^{-2}$. The two tube masses of $\pi$ differ by at most
$$
\frac1{a^2}\Bigl(D\bigl(mD+3\,\mathrm{cost}(\pi)\bigr)+\sum_x\delta\,|W_x-W_{p(x)}|\Bigr).
$$
Take $\pi$ optimal for $V_\eta$ on the coarse mesh with $m$ cells. Then $\mathrm{cost}(\pi)\le V+2|\eta|mD/a$. The mean of $|W_x-W_{p(x)}|$ is at most $\sqrt D$ (`rough_mean`). So
$$
v_\eta(\delta,qm)\le U_\eta(q\delta,m), \tag{4.10}
$$
$$
U_\eta(D,m)=v_\eta(D,m)+\frac{|\eta|}{a^2}\Bigl(D\bigl(1+\tfrac{6|\eta|}a\bigr)mD+3D\,v_0(D,m)+\sqrt D\,mD\Bigr)
$$
(`tiltUp`). By `modelRisk_near`, $v_0(D,m)\le(C_*+1)mD$ if $D$ is small and $mD$ is large, where $C_*$ is `sharpC`. For such grids with $D\le1$
$$
U_\eta(D,m)\le v_\eta(D,m)+c_\eta\sqrt D\,mD . \tag{4.11}
$$

*Step 2, the limit for fixed $\eta$* (`grid_limit` in `GridLimit.lean`, `tiltRisk_lim` in `TubeDensity.lean`). For every real $\eta$ there is a number $\mathsf v_\eta$ such that $v_\eta(\delta,m)/(m\delta)\to\mathsf v_\eta$ as $\delta\to0$ and $m\delta\to\infty$. That is, for every $\varepsilon>0$ the difference is at most $\varepsilon$ if $\delta\le\delta_1(\varepsilon)$ and $m\delta\ge M_1(\varepsilon)$.

*Proof.* Add $\frac{|\eta|}am\delta$ to $v_\eta(\delta,m)$ and to $U_\eta(\delta,m)$. This changes the ratio by a constant, keeps (4.10) and (4.11), and makes $v_\eta\ge0$ (`tiltRisk_near`). Three more facts are used.

* $v_\eta(\delta,m+m')\le v_\eta(\delta,m)+v_\eta(\delta,m')$, by `opt_add` and since the increments are identically distributed (`tiltRisk_add`).
* $v_\eta(\delta,m)$ is bounded for $m\delta$ bounded, by the cost of a single bin.
* $U_\eta(D,m)$ is continuous in $D>0$ for fixed $m$, by dominated convergence (`tiltUp_continuousAt`).

Let $\mathsf v$ be the infimum of $v_\eta(D,m)/(mD)+c_\eta\sqrt D$ over the grids for which (4.11) is known. Every such grid has $v_\eta(\delta,m)\ge(\mathsf v-c_\eta\sqrt\delta)m\delta$. This is the lower bound.

For the upper bound take a grid $(D,m_0)$ whose value is below $\mathsf v+\varepsilon/4$. By (4.11) $U_\eta(D,m_0)<(\mathsf v+\frac\varepsilon2)m_0D$. For small $\delta$ let $q=\lceil D/\delta\rceil$. Then $D\le q\delta\le D+\delta$, and by (4.10) and continuity $v_\eta(\delta,qm_0)\le(\mathsf v+\frac\varepsilon2)m_0D$. Write $m=uqm_0+m_1$ with $m_1<qm_0$. By subadditivity
$$
v_\eta(\delta,m)\le u\bigl(\mathsf v+\tfrac\varepsilon2\bigr)m_0D+v_\eta(\delta,m_1)\le\bigl(\mathsf v+\tfrac\varepsilon2\bigr)m\delta+C(m_0D).
$$
The second inequality uses $\mathsf v\ge0$ and $um_0D\le m\delta$. The last term is at most $\frac\varepsilon2m\delta$ if $m\delta$ is large. $\square$

*Step 3, the density.* For $\eta>0$ put
$$
\mathsf A^+_\eta=\frac{\mathsf v_\eta-\mathsf v_0}\eta,\qquad\mathsf A^-_\eta=\frac{\mathsf v_0-\mathsf v_{-\eta}}\eta .
$$
Inequalities between the $v_\eta$ that hold for every grid pass to the limits.

* $0\le\mathsf A^+_\eta\le1/a$, since $0\le\Phi\le M/a$ (`tiltRisk_ge`, `tiltRisk_near`).
* $\mathsf A^+_\eta\le\mathsf A^-_{\eta'}$ for all $\eta,\eta'>0$. Test $V_\eta$ and $V_{-\eta'}$ with an optimal partition for $V$. This gives $\eta'V_\eta+\eta V_{-\eta'}\le(\eta+\eta')V$ (`tiltRisk_concave`).

Let $\omega(a)=\sup_{\eta>0}\mathsf A^+_\eta$. Then $0\le\omega(a)\le1/a$ and $\mathsf A^+_\eta\le\omega(a)\le\mathsf A^-_\eta$ for all $\eta>0$.

Let $\vartheta>0$, and take $\eta$ from Lemma 13 for $\vartheta/4$. In the limit Lemma 13 says $\mathsf A^-_\eta-\mathsf A^+_\eta\le\vartheta/4$. So both numbers are within $\vartheta/4$ of $\omega(a)$. By step 2 with $\varepsilon=\eta\vartheta/8$ for $\eta$, $0$ and $-\eta$, $\mathbb EA^\pm_\eta/M$ is within $\vartheta/4$ of $\mathsf A^\pm_\eta$ if $\delta$ is small and $M$ is large. $\square$

**Lemma 15 (scaling)** (`tiltRisk_scale` in `TubeDensity.lean`). Let the slope be $a_1>0$ and the density $b>0$: the cost is `modelCost a_1 b δ`, the path is $\sqrt bW$, the bump is $\frac{a_1}2(x-s)(e-x)$ and the tube mass is $b\delta\sum\rho_a$ (`tubeStep`). Let $t>0$ with $bt^3=a_1^2$. Then for all $\delta,\eta,m$
$$
\texttt{tiltRisk}\;a\;a_1\;b\;\delta\;\eta\;m=b\cdot\texttt{tiltRisk}\;\Bigl(a\frac{t^2}{a_1}\Bigr)\;1\;1\;(t\delta)\;\Bigl(\eta\frac t{a_1}\Bigr)\;m .
$$
Hence, by Lemma 14, the limits per unit of length are $(a_1b)^{1/3}\,\omega(a/v)$ with $v=(b^2/a_1)^{1/3}$.

*Proof.* Put $\lambda=t^2/a_1$. The cost is $b$ times the cost of the unit model with mesh $t\delta$ (`modelRisk_scale`). The argument of $\rho_{\lambda a}$ in that model is $\lambda$ times the argument of $\rho_a$, since $\lambda\sqrt{b\delta}=\sqrt{t\delta}$ and $\lambda a_1=t^2$. Also $\rho_{\lambda a}(\lambda y)=\rho_a(y)/\lambda$. So the tube mass of the unit model is $\frac{t}{b\lambda}$ times the tube mass here, and
$$
b\cdot\eta\frac t{a_1}\cdot\frac t{b\lambda}=\eta .
$$
The two optimization problems agree up to the factor $b$. For the limits divide by $\eta$ and by the length. The factor is $b\cdot\frac t{a_1}\cdot t=(a_1b)^{1/3}$, and $\lambda=1/v$. $\square$

## 5. Theorem B

**Blocks.** $N=\lceil T/M\rceil$ blocks, each with $m=Mk$ cells, and mesh points $z_0,\dots,z_m$ in block $J$, as in SharpRisk. (There $M$ is called $T$.) Let $c_J(i,j)=$ `blockCost`. For $z_i<z_j$ let $H_{ij}$ be the height of the bin $[z_i,z_j)$. Put
$$
\varphi_J(i,j)=\sum_{l=i}^{j-1}T(F(z_{l+1})-F(z_l))\,\rho_a\bigl(T^2(P_n[z_i,z_l)-(z_l-z_i)H_{ij})\bigr).
$$
$V_J^\eta=\mathrm{opt}(c_J+\eta\varphi_J,m)$ for real $\eta$, $V_J=V_J^0$. For a histogram $H$ let $\Phi_J(H)=\int_{J}\rho_a(Y/T)\,Tf\,dx$ and $\Phi_{\mathcal J}(H)=\sum_{J\in\mathcal J}\Phi_J(H)$ for a set $\mathcal J$ of blocks.

**Atlas** (`Atlas` in `PerturbedSum.lean`). An atlas with constants $c,\varsigma>0$ is a finite set of intervals $I_i\subset[0,1]$ with numbers $|a_i|\ge c$ and $\sum_i\int_{I_i}|f'-a_i|\le\varsigma$. The intervals need not be disjoint, and $f>0$ is not needed. The intervals of $G$ in section 2.3 are an atlas. A block is *inside* the atlas if it lies in one of the intervals. The calm sets of the intervals give one set $O$ with $|O|\le32\varsigma/c$ such that every subinterval $P$ of some $I_i$ lies in $O$ or satisfies $\int_P|f'-a_i|\le|a_i||P|/8$.

**Lemma 16 (perturbed comparison)** (`perturbed_compare` in `Perturbed.lean`). Let $a,c,\varsigma_1>0$ and $0<\varepsilon\le\frac13$. There are $\varsigma>0$ and $M_0$, and for each $M\ge M_0$ there is $k_0$, such that for $k\ge k_0$, for every atlas with constants $c,\varsigma$ and for large $n$ there are random variables $\mathrm{Err},\mathrm{Err}'\ge0$ with means at most $\varsigma_1T$ and the following property. Almost surely, for every $H$ of excess at most one, every set $\mathcal J$ of blocks inside the atlas and every real $\eta$
$$
\sum_{J\notin\mathcal J}V_J+\sum_{J\in\mathcal J}V_J^\eta\le(1+3\varepsilon)\,nL_f(H)+\eta\,\Phi_{\mathcal J}(H)+\mathrm{Err}+|\eta|\,\mathrm{Err}' .
$$
The constants $\varsigma,M_0,k_0$ do not depend on the atlas. The errors do not depend on $H$, $\mathcal J$ and $\eta$. The bound for Err involves neither $\eta$ nor $a$.

*Proof.* For $J\notin\mathcal J$ this is `block_compare`. Let $J\in\mathcal J$. Let $U=1/(NM)$ be the unit of length, so $TU\le1$, and $D=U/k$ the length of a cell. `block_compare` gives, by the induction `from_knot`, a chain of mesh points and bounds each of its steps. It uses a merging length $\lambda\le1$, in units of $U$, with $1\le\varepsilon\lambda k$. An inner step starts at a knot $s$ of $H$. It ends at a knot $s'\ge s+\lambda U$ such that no knot lies in $(s+\lambda U,s')$. Both are rounded down to the mesh, $z_i\le s<z_{i+1}$ and $z_j\le s'<z_{j+1}$. So knots closer than $\lambda U$ after $s$ are merged, and the step need not be a single bin of $H$. The first and the last step of the chain are different. They correspond to the parts of the block before the first and after the last knot that is not within one unit of the end.

*The induction with tilted costs* (`PerturbedChain.lean`). Add $\eta\varphi_J$ to the cost of each step. Suppose that
$$
\Bigl|\varphi_J(i,j)-\int_{z_i}^{z_j}\rho_a(Y/T)Tf\,dx\Bigr|\le q\cdot T(F(z_j)-F(z_i)) \tag{5.1}
$$
with one number $q$ for all inner steps of the block. Then the changed cost of a step is at most the old cost plus the increment of a function of the mesh point. Such increments add up along every chain (`opt_potential`). So the induction goes through, and the inner steps cost at most $|\eta|q$ times the scaled mass of the block, which is at most $T\mathrm{hi}/N$. For the first and the last step use $0\le\rho_a\le1/a$, that is, (5.1) with $1/a$ in place of $q$.

*Inner steps* (`step_tube` in `InnerStep.lean`). Let $\rho=\lambda U$. Let $\mathcal E$ be a bound for $n\int_{z_i}^{s'}(H-f)^2$ and for $c_J(i,j)$, let $r\ge T(\rho+D)$, and let $\mu$ be a bound for $T^2|(P_n-F)[z_l,y)|$ for all $y$ in the cell that starts at $z_l$, for all cells of the step. Then (5.1) holds with
$$q=\frac{2\mu+3\sqrt{r\mathcal E}}{a^2}. \tag{5.2}$$
To see this, let $x$ lie in the cell $[z_l,z_{l+1})$ of $[z_i,z_j]$. Put $\psi(x)=T^2(P_n[z_i,x)-(x-z_i)H_{ij})$. The argument of $\rho_a$ in $\varphi_J$ is $\psi(z_l)$. By Cauchy and Schwarz, $T^2|\int_P(H-f)|$ and $T^2|\int_P(H_{ij}-f)|$ are at most $\sqrt{r\mathcal E}$ on intervals $P$ of length at most $\rho+D$. So
$$|\psi(x)-\psi(z_l)|\le\mu+\sqrt{r\mathcal E}.$$
The function
$$\sigma(x)=Y(x)/T-\psi(x)=T^2\bigl(P_n[0,z_i)+(x-z_i)H_{ij}-A(x)\bigr)$$
is continuous. Since $s$ is a knot, $A(s)=P_n[0,s)$, and
$$\sigma(x)=-T^2(P_n-F)[z_i,s)+T^2\int_{z_i}^x(H_{ij}-f)-T^2\int_s^x(H-f).$$
So $|\sigma|\le\mu+2\sqrt{r\mathcal E}$ on $[z_i,s+\rho]$. Since $s'$ is a knot and $\psi(z_j)=0$,
$$\sigma(z_j)=-T^2(P_n-F)[z_j,s')+T^2\int_{z_j}^{s'}(H-f),$$
so $|\sigma(z_j)|\le\mu+\sqrt{r\mathcal E}$. Between $s+\rho$ and $z_j$ there is no knot, so $\sigma$ is affine there and its absolute value is largest at an end. Together $|Y(x)/T-\psi(z_l)|\le2\mu+3\sqrt{r\mathcal E}$ on $[z_i,z_j]$. The kernel $\rho_a$ has Lipschitz constant $a^{-2}$. Integrate over $[z_i,z_j]$ with the density $Tf$.

Only count errors within one cell enter, and $r\le2\lambda$. So the error is small when $\lambda$ and $1/k$ are small. The case $\rho=0$ of a single bin is `inner_step`. It needs two hypotheses that hold here: the observations are not negative, since $Y$ counts all observations before $x$, and $s'$ lies in the block, since $\mathcal E$ and $\mu$ say nothing about the next block.

*Good and bad blocks* (`tilt_good`, `tilt_bad` and `tilt_block` in `PerturbedBlock.lean`). Let $0<\varsigma_2\le\frac12$ and $Q=M/\varsigma_2$. Put $q_J=n\int_J(H-f)^2$. The block $J$ is *bad* for $H$ if $q_J>Q$, or if some interval without knots of $H$ inside $J$ is longer than $\varsigma_2M$ units.

* *Bad blocks.* Use (5.1) with $1/a$ in place of $q$ for all steps. The error is at most $|\eta|\,T\mathrm{hi}/(Na)$. An interval $P\subset J\subset I_i$ without knots lies in $O$, or it costs $n\int_P(H-f)^2\ge\frac{c^2}{40}n|P|^3$ (section 3.6). So
$$\mathbf 1\{J\text{ bad}\}\le\frac{q_J}Q+\frac{N|O\cap J|}{\varsigma_2}+\frac{40N^3q_J}{nc^2\varsigma_2^3}.$$
This is linear in $q_J$, as in Markov's inequality.
* *Good blocks.* The first and the last step have at most $\varsigma_2M+3$ units of length. Their error is at most $2|\eta|\,T\mathrm{hi}(\varsigma_2+3/M)/(Na)$. For the inner steps let $\omega_J$ bound the squares of the count errors in the block. By `block_compare`, (5.2) holds with $\mu=\sqrt{\omega_J}$, $r=2\lambda$ and $\mathcal E_J=2Q+\frac{8M}{\varepsilon\lambda^2}\omega_J+\frac{2\lambda n}{N^2M}\int_Jf'^2$. This does not depend on $H$.

*Sum* (`tilt_sum` in `PerturbedSum.lean`, means in `PerturbedMean.lean`). Let $\mathcal L=nL_f^*+T$. Then $nL_f(H)\le\mathcal L$ for all $H$ of excess at most one. Let $\Omega=\sum_J\omega_J$ and $\gamma=\int_0^1f'^2$. Use $2\sqrt{\omega_J}\le\delta+\omega_J/\delta$ and $3\sqrt{r\mathcal E_J}\le\frac32\sqrt{2\lambda}(1+\mathcal E_J)$. The factor of $|\eta|$ is at most
$$\mathrm{Err}'=\frac{T\mathrm{hi}}{Na}\Bigl(\frac{\mathcal L}Q+\frac{N|O|}{\varsigma_2}+\frac{40N^3\mathcal L}{nc^2\varsigma_2^3}\Bigr)+\frac{2T\mathrm{hi}}a\Bigl(\varsigma_2+\frac3M\Bigr)$$
$$\qquad+\frac{T\mathrm{hi}}{Na^2}\Bigl(N\delta+\frac\Omega\delta+\frac32\sqrt{2\lambda}\Bigl(N(1+2Q)+\frac{8M}{\varepsilon\lambda^2}\Omega+\frac{2\lambda n}{N^2M}\gamma\Bigr)\Bigr).$$
All bounds are linear in the $q_J$. So one random variable serves all $H$ of excess at most one, all $\eta$ and all $\mathcal J$. The other error is that of `block_compare`,
$$\mathrm{Err}=\frac{8M}{\varepsilon\lambda^2}\Omega+\sum_JR_J+\frac{2\lambda n}{N^2M}\gamma+\frac{18n}{(NM)^2}\varsigma',$$
where $R_J$ are the errors at the ends of the blocks and $\varsigma'$ bounds $\int f'^2$ over the end pieces of all blocks. It involves neither $\eta$ nor $a$.

*Order of choice.* First $\varsigma_2$ and $\varsigma=c\varsigma_2^2/32$, so that $|O|\le\varsigma_2^2$. Then $\delta$, then $M$, then $\lambda$, then $k$, then $n\to\infty$. Since $NM\approx T$ and $\mathbb E\mathcal L=O(T)$, the first bracket has mean of order $\varsigma_2T+T/(c^2\varsigma_2^3M^2)$. In the last bracket $N\delta$ gives $\delta T$, the terms with $\sqrt\lambda$ are small after the choice of $M$, and $\mathbb E\Omega/N$ tends to zero as $k\to\infty$. $\square$

**Lemma 17 (limit)** (`tilt_limit` in `TwoBlocks.lean`). Let $\Gamma\subset[0,1]$ be the union of the intervals of an atlas, and let $\mathcal J$ be the set of all blocks inside it. For fixed $M,k,a$ and $\eta\ne0$
$$
\frac1T\sum_{J\in\mathcal J}\frac{V_J^\eta-V_J}\eta\longrightarrow\int_\Gamma d_\eta(|f'|,f)\,dx\quad\text{in }L^2,
$$
where $d_\eta(a_1,b)=\mathbb EA^+_\eta/M$ for $\eta>0$ and $\mathbb EA^-_{|\eta|}/M$ for $\eta<0$, in the model with slope $a_1$, density $b$, length $M$ and mesh $1/k$. The same holds for every measurable $\Gamma$ and all sets $\mathcal J_n$ of blocks such that for almost every $x$ and large $n$ the block of $x$ is in $\mathcal J_n$ if and only if $x\in\Gamma$ (`dens_tilt_limit`).

*Proof.* The summands $A_J=(V_J^\eta-V_J)/\eta$ are bounded by a constant that does not depend on $n$. By `step_integral` the first moment of the left side is an integral over $x$ of the mean of $A_{J(x)}$, and by `double_step` its second moment is a double integral of $\mathbb EA_{J(x)}A_{J(y)}$. By dominated convergence it is enough to find the limits for almost every $x$ and almost every pair $(x,y)$. If the second moment tends to the square of the limit of the first, the convergence holds in $L^2$.

*One point* (`gain_limit` in `TwoBlocksMean.lean`). Let $x$ be a point where $f$ is differentiable. Let $\xi_l$ be the normalized count of the cell $l$ of the block of $x$, that is, the number of observations minus its mean, times $\sqrt{NMk/n}$. As in `block_limit` the vector $\xi$ converges in law to independent normal variables with variance $f(x)$. The costs and the tube masses are functions of $\xi$ up to small errors. The argument of $\rho_a$ in $\varphi_J(i,j)$ has two parts.

* *Random part.* It is a linear function of $\xi$ with the factor $\sqrt{T/(NMk)}$. The model has the factor $\sqrt{1/k}$. The ratio tends to one, but the difference is a multiple of $\sum_l|\xi_l|$, which is random and not bounded. It tends to zero in the mean, because $\mathbb E\sum_l|\xi_l|\le Mk(1+\sup f)$ by the second moments (`vecSum_mean`, `tube_near`).
* *Deterministic part.* It is $T^2$ times the deviation of $F$ from its chord. The Taylor formula of second order for $F$ at $x$ shows that it converges to the parabola of the model with slope $f'(x)$ (`prim_taylor`, `chordDev_tendsto` in `TwoBlocksPoint.lean`).

The optimum is continuous in the costs (`opt_lip`), so $A_J$ is close in mean to a fixed bounded continuous function of $\xi$. Its limit is the mean of this function in the model. If $f'(x)<0$, change the sign of the path. This does not change the normal law or $\rho_a$.

*Two points* (`pair_limit` in `TwoBlocksMean.lean`, `pair_tendsto` in `TwoBlocksLaw.lean`). For $x\ne y$ the blocks are different for large $n$. The vector of the $2Mk$ normalized counts converges to a vector of independent normal variables. Its characteristic function is that of a sum of $n$ functions of single observations, and `charFun_row` applies to it. The variance in one block is computed as in `cellLin_var_tendsto`. An observation lies in at most one cell. So for cells of the two blocks with probabilities $p_l,q_l$ and weights $t_l,s_l$ the mixed second moment is $-(\sum_lt_lp_l)(\sum_ls_lq_l)$ for each observation (`cellLin_mixed`). After normalization it is of order $1/N$. So the limit of $\mathbb EA_{J(x)}A_{J(y)}$ is the product of the limits. $\square$

### 5.1 The tube mass of near fits

For $x$ with $f(x)>0$ put
$$
w_a(x)=(f|f'|)^{1/3}\,\omega\Bigl(a\,\bigl(|f'|/f^2\bigr)^{1/3}\Bigr)
$$
and $w_a(x)=0$ where $f'(x)=0$ (`tubeRate` in `KappaPoint.lean`). Since $\omega(a)\le1/a$, we have $0\le w_a\le f/a$.

**Proposition** (`tube_limit` in `KappaLimit.lean`). Let $f>0$ on $[l,r]\subset[0,1]$, and let $a,\vartheta,\delta>0$. There is $e>0$ such that for large $n$, outside an event of probability at most $\delta$, for all $H$ of excess at most $e$
$$
\Bigl|\frac1T\int_{TF([l,r])}\rho_a(Y/T)\,dt-\int_l^rw_a\,dx\Bigr|\le\vartheta .
$$

The excess $e$ is chosen after $\delta$. The proof does not give one $e$ for all $\delta$.

**Corollary** (`tube_limit_seq` in `KappaLimit.lean`). If $e_n\to0$, the supremum of the left side over all $H$ of excess at most $e_n$ tends to zero in probability.

*Proof of the corollary.* Given $\vartheta$ and $\delta$ take $e$ from the Proposition. For large $n$ we have $e_n\le e$. $\square$

**The bound in the mean** (`tube_limit_mean` in `KappaTube.lean`). Let $f,l,r,a$ be as in the Proposition. For every $\vartheta>0$ there is $D\ge0$ such that for large $n$ there is a random variable $W\ge0$ with $\mathbb EW\le\vartheta$ and the following property. Almost surely, for all $e\in[0,1]$ and all $H$ of excess at most $e$, the left side is at most $W+De$.

This implies the Proposition. Use it with $\delta\vartheta/2$ in place of $\vartheta$. By Markov's inequality $W\le\vartheta/2$ outside an event of probability at most $\delta$. Then take $e\le1$ with $De\le\vartheta/2$. The number $D$ depends on $\delta$, so $e$ does.

*Proof of the bound in the mean.* Let $\varrho>0$ be small. Let $f\ge\mathrm{lo}>0$ on $[l,r]$ and $f\le\mathrm{hi}$ on $[0,1]$. All sets $\mathcal J$ below are sets of blocks inside an atlas.

*Step 1, monotonicity in the tilt* (`gain_anti`, `gainRisk_anti` in `KappaOpt.lean`). Let $V^\theta=\mathrm{opt}(c+\theta\varphi,m)$ for real $\theta$, and $A_\theta=(V^\theta-V^0)/\theta$ for $\theta\ne0$. So $A_\theta=A^+_\theta$ for $\theta>0$ and $A_\theta=A^-_{|\theta|}$ for $\theta<0$. The function $\theta\mapsto V^\theta$ is a minimum of affine functions, hence concave. So $A_\theta$ decreases in $\theta$ on $\mathbb R\setminus\{0\}$. The same holds for the means $d_\theta$ of Lemma 17. Since $0\le\rho_a\le1/a$, also $0\le d_\theta(a_1,b)\le b/a$.

*Step 2, one point* (`rate_point` in `KappaPoint.lean`). Let $f(x)>0$ and $f'(x)\ne0$. By Lemma 14 for the width $a(|f'|/f^2)^{1/3}$ and Lemma 15, for each $\vartheta_1>0$ there are $\eta_0>0$ and $M_0,k_0$ such that $d_{\eta_0}(|f'|,f)$ and $d_{-\eta_0}(|f'|,f)$ are within $\vartheta_1$ of $w_a(x)$ for all $M\ge M_0$ and $k\ge k_0$. By step 1, for $0<|\theta|\le\eta_0$
$$
d_{\eta_0}\le d_\theta\le d_{-\eta_0}.
$$
So the same $M_0$ and $k_0$ serve all $\theta$ with $0<|\theta|\le\eta_0$. In other words, $d_\theta(|f'|,f)\to w_a(x)$ as $\theta\to0$ and $M,k\to\infty$ jointly.

*Step 3, all points* (`gain_mean_near` in `KappaMean.lean`). All functions are at most $f/a$. By dominated convergence there are $\eta>0$ and $M_0$ such that for $0<|\theta|\le\eta$ and $M,k\ge M_0$
$$
\int_{[l,r]\cap\{f'\ne0\}}|d_\theta(|f'|,f)-w_a|\,dx\le\varrho .
$$
The function $w_a$ is measurable as a limit of the $d_\theta$. Nothing about the regularity of $\omega$ is needed.

*Step 4, steep and flat pieces* (`exists_split` in `KappaAtlas.lean`, `split_rate` in `KappaCompare.lean`). There is $c>0$ such that for every $\varsigma>0$ the interval $[l,r]$ is a finite union of intervals $I_i$ without common interior points, with numbers $\alpha_i$ and $\sum_i\int_{I_i}|f'-\alpha_i|\le\varsigma$. For $G=\bigcup_{|\alpha_i|\ge c}I_i$ and $\mathcal F=\bigcup_{|\alpha_i|<c}I_i$
$$
|G\cap\{f'=0\}|\le\varrho,\qquad|\mathcal F\cap\{f'\ne0\}|\le\varrho,\qquad\int_{\mathcal F}(f|f'|)^{2/3}\le\varrho .
$$
To see this, choose $c$ such that $|\{x\in[l,r]:0<|f'|<2c\}|\le\varrho/2$ and $(2c\,\mathrm{hi})^{2/3}\le\varrho/2$. We may make $\varsigma$ smaller. On $G\cap\{f'=0\}$ and on $\mathcal F\cap\{|f'|\ge2c\}$ we have $|f'-\alpha_i|\ge c$. By Markov's inequality these sets have measure at most $\varsigma/c\le\varrho/2$. This gives the first two bounds. On $\mathcal F$ the third integrand is at most $\varrho/2$ where $|f'|<2c$, and elsewhere it is at most a constant that depends on $c$ and hi times $|f'-\alpha_i|$.

Since $w_a=0$ on $\{f'=0\}$, step 3 gives for $0<|\theta|\le\eta$ and $M,k\ge M_0$
$$
\Bigl|\int_Gd_\theta(|f'|,f)\,dx-\int_l^rw_a\,dx\Bigr|\le\varrho+\frac{2\,\mathrm{hi}}a\,\varrho . \tag{5.3}
$$
The numbers $c,\eta,M_0$ do not depend on $\varsigma$. This is needed in step 7.

*Step 5, the flat part* (`flat_tube` in `KappaFlat.lean`). Let $b\ge1$. Cut $\mathcal F$ into cells whose length in time is about $b$, as in the proof of Lemma 4(2). For large $n$ there is $V\ge0$ with $\mathbb EV\le Cb^{-1/2}T$ such that for every partition
$$
\int_{TF(\mathcal F)}\rho_a(Y/T)\,dt\le V+L\,n\int_{\mathcal F}(H-f)^2,\qquad L=\frac{C\sqrt b}{\mathrm{lo}} .
$$
Choose $b$ with $Cb^{-1/2}\le\varrho$. This fixes $L$. By Lemma 3 the loss on $\mathcal F$ is at most $R_{\mathcal F}+eT$ with $\mathbb ER_{\mathcal F}\le T\bigl(C_*\int_{\mathcal F}(f|f'|)^{2/3}+\varsigma'\bigr)$. Use step 4 with a smaller $\varrho$, depending on $L$, and a small $\varsigma'$, so that $L\,\mathbb ER_{\mathcal F}\le\varrho T$. Then the tube mass on $\mathcal F$ is at most $V+LR_{\mathcal F}+LeT$, and the first two terms have mean at most $2\varrho T$.

*Step 6, the two-sided bound on $G$* (`tilt_sandwich` in `KappaSandwich.lean`, `slack_mean` and `inside_sum` in `KappaRisk.lean`). Let $\mathcal J$ be the set of the blocks inside the atlas of $G$. Put
$$
\mathcal R=(1+3\varepsilon)nL_f^*-\sum_JV_J+\mathrm{Err}.
$$
Lemma 16 with $\mathcal J=\emptyset$ and partitions of excess tending to zero gives $\mathcal R\ge0$. Let $H$ have excess at most $e\le1$. Then $(1+3\varepsilon)nL_f(H)\le(1+3\varepsilon)nL_f^*+2eT$. Lemma 16 with the tilts $\eta$ and $-\eta$ gives
$$
\sum_{J\in\mathcal J}\frac{V_J^\eta-V_J}\eta-\frac{\mathcal R+2eT}\eta-\mathrm{Err}'\le\Phi_{\mathcal J}(H)\le\sum_{J\in\mathcal J}\frac{V_J-V_J^{-\eta}}\eta+\frac{\mathcal R+2eT}\eta+\mathrm{Err}' .
$$
By `oracle_tendsto`, `blockSum_tendsto` and `mesh_ge`
$$
\mathbb E\mathcal R\le\Bigl(3\varepsilon\,C_*\int_0^1(f|f'|)^{2/3}+4\varsigma_1\Bigr)T
$$
for large $n$. The blocks that meet $G$ and are not inside have total length at most $2|I|/N$, where $|I|$ is the number of intervals. So $\Phi_{\mathcal J}(H)$ differs from the tube mass on $G$ by at most $\frac{\mathrm{hi}}a\cdot\frac{2|I|}NT$, which is at most $\varrho T$ for large $n$. By Lemma 17 the two sums, divided by $T$, converge in $L^2$ to $\int_Gd_{\pm\eta}(|f'|,f)\,dx$. By (5.3) these limits are close to $\int_l^rw_a$. For a deviation $y$ in Lemma 17 use $|y|\le\varrho+y^2/\varrho$.

*Step 7, order of choice.* First $\varrho$, then $b$, then $c,\eta,M_0$ from step 4. Then $\varepsilon\le\frac13$ and $\varsigma_1\le\varrho$ with $\mathbb E\mathcal R\le\varrho\eta T$. Lemma 16 now gives $\varsigma$ and the lengths. Choose $M\ge M_0$, then $k\ge M_0$. Then choose the intervals $I_i$ for this $\varsigma$, and let $n\to\infty$. Add the bounds for $G$ and $\mathcal F$ (`tube_assemble`). The factor of $e$ is $D=2/\eta+L$. All other terms have a mean of at most $C\varrho$, where $C$ depends on $a$ and hi. $\square$

### 5.2 The constant

**Up-crossings on an interval** (`ups_rate` in `KappaLimit.lean`). Let $f>0$ on $[l,r]$ and $\vartheta,\delta>0$. There is $a_0>0$ such that for each $a\in(0,a_0]$ there is $e>0$ with the following property. For large $n$, outside an event of probability at most $\delta$, $|S([l,r])/T^2-\int_l^rw_a|\le\vartheta$ for all $H$ of excess at most $e$.

*Proof.* Since $nL_f^*/T$ is bounded in probability (`budget_tight`), there is $\Lambda$ such that $nL_f(H)\le\Lambda T$ for all $H$ of excess at most one, outside an event of probability at most $\delta/3$. Lemma 6 for this $\Lambda$ gives $a_0$, and $|S([l,r])/T^2-\frac1T\int_{TF([l,r])}\rho_a(Y/T)dt|\le\vartheta/2$ outside another such event. Use the Proposition with $\vartheta/2$ and $\delta/3$. $\square$

**Lemma 18 (the constant)** (`exists_kappa` in `KappaConst.lean`). The limit $\kappa=\lim_{a\to0}\omega(a)$ exists, and $0<\kappa<\infty$. Moreover $\omega$ is bounded (`tubeDensity_bounded`).

In Lean $\kappa$ is `countC`.

*Proof.* Let $f_0(x)=1/(\alpha+x)$ on $[0,1]$ with $\alpha=1/(e-1)$, where here $e$ is Euler's number. This is a density in $H^1[0,1]$ with $|f_0'|=f_0^2$ (`expDens_h1`). So $w_a=f_0\,\omega(a)$ and $\int_0^1w_a=\omega(a)$ (`expDens_rate`).

Let $\vartheta>0$, and take $a_0$ from `ups_rate` for $f_0$, $[0,1]$ and $\delta=\frac14$. Let $a,a'\le a_0$. The two events have a common sample for some large $n$, since each fails with probability at most $\frac14$. For this sample take one $H$ whose excess is below both bounds. It exists, because $L_f^*$ is an infimum (`exists_excess`). Then $S(H)/T^2$ is within $\vartheta$ of $\omega(a)$ and of $\omega(a')$. So $|\omega(a)-\omega(a')|\le2\vartheta$. The left side does not depend on $H$ or $n$, and $\omega$ has a finite limit at zero by Cauchy's criterion.

The density $f_0$ is not uniform. By Lemma 10 there is $c>0$ such that $S(H)\ge cT^2$ for all $H$ of excess at most $c$, with probability tending to one. The same argument with $\vartheta=c/2$ gives $\omega(a)\ge c/2$ for all small $a$. So $\kappa\ge c/2>0$.

Finally $\omega\le\kappa+1$ on some $(0,a_1]$, and $\omega(a)\le1/a\le1/a_1$ for $a>a_1$. $\square$

### 5.3 All up-crossings

**Lemma 19 (crossings)** (`ups_limit` in `UpsLimit.lean`). Let $\varepsilon,\delta>0$. There is $e>0$ such that for large $n$, outside an event of probability at most $\delta$, for all $H$ of excess at most $e$
$$
\Bigl|\frac{S(H)}{T^2}-\kappa\int_0^1(f|f'|)^{1/3}\Bigr|\le\varepsilon .
$$
If $e_n\to0$, the supremum of the left side over all $H$ of excess at most $e_n$ tends to zero in probability (`ups_limit_seq`).

*Proof.* *One interval* (`tubeRate_lim`, `ups_piece`). Let $f>0$ on $[l,r]$. As $a\to0$, $w_a\to\kappa(f|f'|)^{1/3}$ at every point of $[l,r]$. Since $\omega$ is bounded, $w_a\le C(f|f'|)^{1/3}$, which is integrable. So $\int_l^rw_a\to\kappa\int_l^r(f|f'|)^{1/3}$. Choose one small $a$ and use `ups_rate`. This gives the lemma with $S([l,r])$ and $\int_l^r$ in place of $S(H)$ and $\int_0^1$.

*All intervals.* By Lemma 4(1) and the choice of $K$ in section 2.3 there are finitely many disjoint closed intervals in $\{f>0\}$ with union $K$ such that

* $S([0,1]\setminus K)\le\frac\varepsilon4T^2$ for large $n$, outside an event of probability at most $\delta/2$, for all $H$ of excess at most one. The set $K$ depends on $\delta$, because Lemma 4(1) bounds a mean.
* $\kappa\int_{[0,1]\setminus K}(f|f'|)^{1/3}\le\frac\varepsilon4$. This holds if $|\{f>0\}\setminus K|$ is small, since the integrand is zero where $f=0$ (`countRate_split`).

Let $q$ be the number of intervals. Use the result for one interval on each of them, with accuracy $\varepsilon/(4(q+1))$ and failure probability $\delta/(2(q+1))$. Let $e\le1$ be the smallest of the $q$ bounds for the excess. The intervals are disjoint, so the up-crossings add up (`ups_split`). The flat part of $K$ needs no separate treatment here. It is contained in the Proposition. The second statement follows as in the corollary of the Proposition. $\square$

### 5.4 Theorem B

**Theorem B** (`sharp_count` in `SharpCountMain.lean`). *Proof.* By Lemma 1, $m\le m(B')=S$ for every partition (`occupied_le_ups`). By Lemma 8, $S-m\le\frac\varepsilon2T^2$ for all near fits, with probability tending to one. For each $e>0$ all near fits have excess at most $e$, with probability tending to one (`near_excess`). Let $\delta>0$ and take $e$ from Lemma 19 for $\varepsilon/2$ and $\delta/2$. Then the error is at most $\varepsilon$ outside an event of probability at most $\delta$ for large $n$. $\square$

The upper half uses only $m\le S$ and Lemma 19. So it holds for all partitions whose excess tends to zero.

The cases of the oracle and of the spline chosen by cross-validation are `oracle_sharp_count` and `cv_sharp_count` in the same file.

### 5.5 Theorem C

The two lemmas of this section give uniform integrability for all near fits at once.

**Lemma 20 (tail of the up-crossings)** (`ups_tail` in `UpsLimitTail.lean`). For every $\varrho>0$ there is $\mathcal A\ge0$ such that for large $n$ there is $V\ge0$ with $\mathbb EV\le\varrho T^2$, and almost surely, for every partition,
$$
S(H)\le V+\mathcal A\,T\,nL_f(H).
$$

*Proof.* Every $H$ has excess at most $nL_f(H)/T$, since $L_f^*\ge0$. Take $\theta$ from Lemma 4(1) with $\varrho/2$ in place of $\varepsilon$, and $K$ as in section 2.3 for this $\theta$. Then
$$S([0,1]\setminus K)\le V_1+\tfrac\varrho2\,T\,nL_f(H),\qquad\mathbb EV_1\le\tfrac\varrho2T^2 .$$
On each of the finitely many intervals of $K$ use windows of length $b$ in time, as in the proof of Lemma 4(2) (`ups_long`). Their noise has mean at most $Cb^{-1/2}T^2$, and the factor of $T\,nL_f(H)$ is $C\sqrt b/\mathrm{lo}$. Choose $b$ so large that the sum of the means is at most $\frac\varrho2T^2$. $\square$

**Lemma 21 (tail of the oracle loss)** (`oracle_tail` in `UpsLimitLoss.lean`). For every $\varrho>0$ there is $\mathcal A'\ge0$ such that for every $n\ge1$ there is $Z\ge0$ with $\mathbb EZ\le\varrho T$ and $nL_f^*\le\mathcal A'T+Z$.

*Proof.* *Fourth moments* (`sum_exp`, `sum_fourth`). Let $\xi_1,\dots,\xi_n$ be independent with the same law, $|\xi_i|\le1$, $\mathbb E\xi_i=0$ and $\mathbb E\xi_i^2\le p$. Let $\Xi=\sum\xi_i$. Since $e^x\le1+x+x^2$ for $|x|\le1$, $\mathbb Ee^{s\Xi}\le e^{ns^2p}$ for $|s|\le1$. Take $s=\pm(1+np)^{-1/2}$ and use $x^4\le24e^{|x|}$. This gives
$$\mathbb E\,\Xi^4\le144(1+np)^2 .$$

*Equal bins* (`dens_loss_tail`). Let $N=\lceil T\rceil$, so $T\le N\le2T$. Let $J_1,\dots,J_N$ be the equal bins and $y_i=nN\,((P_n-F)(J_i))^2$. The scaled loss of the equal bins is at most
$$\frac n{N^2}\int_0^1f'^2+\sum_{i=1}^Ny_i,$$
and the first term is at most $T\int f'^2$. The probability of $J_i$ is at most $\mathrm{hi}/N$, and $N\le2n$. So the fourth moments give $\mathbb Ey_i^2\le\mathcal M:=144(2+\mathrm{hi})^2$. For $\mathcal A_0>0$ we have $y_i\le\mathcal A_0+y_i^2/\mathcal A_0$. Hence
$$\sum_iy_i\le2\mathcal A_0T+Z,\qquad Z=\frac1{\mathcal A_0}\sum_iy_i^2,\qquad\mathbb EZ\le\frac{2\mathcal M}{\mathcal A_0}T .$$
Take $\mathcal A_0=2\mathcal M/\varrho$ and $\mathcal A'=\int f'^2+2\mathcal A_0$. $\square$

**Theorem C** (`sharp_count_mean` in `SharpMean.lean`). *Proof.* Let $I=\int(f|f'|)^{1/3}$ and $\varrho>0$. We construct one bound with mean at most $5\varrho$ for large $n$ (`count_mean_step`).

By `PilotNear.loss_le` every near fit satisfies
$$nL_f(H)\le2nL_f^*+8nP,\qquad P=2\|g_n-f\|_2^2+\tfrac12\tau_n .$$
Insert this in Lemma 20 and use Lemma 21 with $\varrho/(2(\mathcal A+1))$ in place of $\varrho$. Since $m\le S$ and $n=T^3$, almost surely for all near fits
$$
\frac m{T^2}\le2\mathcal A\mathcal A'+U,\qquad U=\frac V{T^2}+\frac{2\mathcal A}TZ+8\mathcal A\,T^2P .
$$
By assumption $T^2\,\mathbb E\|g_n-f\|_2^2\to0$, and $T^2\tau_n\to0$. So $\mathbb EU\le3\varrho$ for large $n$. The number $\mathcal K=2\mathcal A\mathcal A'+\kappa I$ depends on $\varrho$ and not on $n$.

Let $\delta=\varrho/(\mathcal K+1)$. By Theorem B there is, for large $n$, an event $E$ with $\mathbb P(E^c)\le\delta$ on which $|m/T^2-\kappa I|\le\varrho$ for all near fits. Off $E$ the error is at most $m/T^2+\kappa I\le\mathcal K+U$. So
$$
R=\varrho+\mathcal K\,\mathbf 1_{E^c}+U
$$
bounds the error of all near fits, and $\mathbb ER\le\varrho+\mathcal K\delta+3\varrho\le5\varrho$.

*One sequence* (`exists_diag`). For each $n$ consider all integrable $R\ge0$ that bound the error of all near fits almost surely. Let $R_n$ be one whose mean is within $1/(n+1)$ of the infimum of the means. By the first part the infimum tends to zero. So $\mathbb ER_n\to0$. $\square$

The proof uses joint measurability of the pilot nowhere. So it also covers $g_n=f$ for every $f$ (`oracle_sharp_count_mean`). The case of the spline is `cv_sharp_count_mean`.

**One rule from the sample** (`data_driven_count` in `SharpMean.lean`). There is one histogram computed from the sample alone, the same for all densities, such that for every density $f\in H^1[0,1]$

* $T^2\,\mathbb E\|H-f\|_2^2\to C_*\int(f|f'|)^{2/3}$,
* $\mathbb E\,m/T^2\to\kappa\int(f|f'|)^{1/3}$, and $m/T^2$ converges to the same limit in probability,
* if $f$ is not uniform, $\sum_k|D_k/m-p_k|\to0$ in probability.

*Proof.* Take a measurable near fit to the spline chosen by cross-validation, with $\tau_n=n^{-3}$. It has the sharp risk (`data_driven_histogram`). Use Theorems A, B and C for this pilot. $\square$

## 6. Dependencies

```text
 completion (1) ------------------------------+---------------------+
                                              |                     |
 envelopes (Count) -> window bound (2) --+    |                     |
                                         |    |                     |
 SharpRisk -> loss on bad regions (3) -> thin and flat (4) ---+     |
                                         |                    |     |
 chain (H1Counts/Weighted) -> unit window (5) -> sample (6) --+     |
                                                   |          |     |
              gain at a contact (7) ------------> deficit (8) |     |
                                                   |          |     |
 BorelCounts blocks -> local FitData -> Borel for B' (9)      |     |
 H1Counts Setup, NearOn -> lower bound (10) ----+             |     |
                                                v             |     |
                                           THEOREM A          |     |
                                                              |     |
 pinning (11, 12) -> rigidity (13) -> tube density (14, 15)   |     |
                                        |                     |     |
 SharpRisk -> perturbed comparison (16) + two blocks (17)     |     |
                                        |                     |     |
                                   Proposition -> kappa (18) -+     |
                                                      |             |
                                            crossings (19) -> THEOREM B
                                                              |
 thin region (4) + long windows -> tail of crossings (20) --+ |
 equal bins, fourth moments -> tail of the loss (21) -------+ |
                                                            v v
                                                         THEOREM C
```

The Proposition also uses Lemma 3 and the long windows of Lemma 4(2) for the flat pieces. Lemma 18 uses Lemma 10. Lemma 19 uses Lemma 4(1), Lemma 6 and the Proposition. Theorem B uses Lemmas 1, 8 and 19.

## 7. What exists and what is new

**BorelCounts.**

| File | Status for general $f$ and a pilot |
|---|---|
| `Renewal`, `FirstReturn`, `Gaps`, `ReturnDeviation` | No density in them. Use as they are. |
| `BlockCompare`, `BlockRanks` | No density. Repeated on a subinterval, with `contact` only at times without an observation, in `LocalFit.lean` and `LocalFitRanks.lean`. |
| `GoodEvent`, `good_sample` | About times. Transferred in `BorelScale.lean`. |
| `TubeTime`, `near_time_majorant` | About times and arbitrary curves. Transferred in `BorelScale.lean`. |
| `SampleCharge`: `moves_card`, `quiet_near`, `holds_card` | The proofs use only the curve. Restated for any curve on $[0,1]$ in `BorelCharge.lean`. |
| `MarkedCurve` | Specific to the linear density. Replaced by a construction for $B'$ on an interval where $f>0$, in `BorelCurve.lean` and `BorelLocal.lean`. |
| `Contact`, `Closure`, `Marked`, `Enumerate` (marks) | **Not needed.** Completion replaces forced contact, and there are no limiting minimizers. |
| `sizeCount`, `sum_sizeCount`, `sum_abs_le` | General already. |

`BorelCounts.Closure` and `H1Counts.Local` both declare `OracleCount.Near`. Do not import both. The new files need only `Enumerate`, `Renewal`, `BlockRanks`, `GoodEvent` and `TubeTime`.

**H1Counts and LineUpper.** Used: `Weighted` (its last theorem before the coarse step is `rounded_shift` in `UnitRounding.lean`), `ConstTest`, `Exceptional` (pattern of step 2 in Lemma 5), `Split` (`bin_gain`, `chord_slope` hold for any continuous integral function, so also for the pilot), `Localize.exists_calm`, `Major`, `Tree`, `Bound`, `Setup`, `NearOn.block`.

**SharpRisk.** Used: the final theorem, `block_compare` (its induction with one more term is in `PerturbedChain.lean`), `average_limit` for a subset of blocks, `charFun_row`, `opt_lip`, `Model`, `Constant`.

## 8. Checks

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

## 9. Work packages

Difficulty is relative: 1 is routine, 3 is like a typical file of H1Counts, 5 is as hard as the block comparison and the constant of SharpRisk together. A package is *proved* if its theorems are verified in Lean without `sorry` and without further axioms. The files are in `oracle/lean/SharpCount`. The last column names the files of the final theorems.

| | Content | Needs | Difficulty | Status |
|---|---|---|---|---|
| W1 | Lemma 1 and the change of $D_k$ | nothing | 2 | proved: `CompletionSplit` |
| W2 | Lemma 2 and its corollary, all moments of the envelope | nothing | 3 | proved: `Envelope`, `Window`, `WindowFlat`, `FewWindows` |
| W3 | Lemma 3, Lemma 4: local majorant, loss on regions, choice of regions | W2 | 3 | proved: `RegionLoss`, `Regions`, `ThinRegion`, `RegionFlat`, `ThinFlat` |
| W4 | Lemma 5 | nothing | 4 | proved: `UnitWindow`, `UnitLevels`, `UnitSmall` |
| W5 | Lemma 6 | W2, W4 | 3 | proved: `SampleScale` |
| W6 | Lemmas 7 and 8 | W1, W3, W5 | 3 | proved: `ContactGain`, `Deficit` |
| W7 | Lemma 9: local `FitData`, Borel law for $B'$ | W1, W3 | 3 | proved: `ContentsCompleted` |
| W8 | Lemma 10 | nothing | 3 | proved: `LowerCount` |
| W9 | Theorem A | W6, W7, W8 | 1 | proved: `Contents` |
| W10 | Lemmas 11 and 12, facts (L1), (L2) | nothing | 3 | proved: `Pinning`, `Pins`, `Flat`, `LocalBins` |
| W11 | Lemma 13 | W10 | 5 | proved: `Rigidity` |
| W12 | Lemmas 14 and 15 | W11 | 2 | proved: `TubeDensity` |
| W13 | Lemma 16 | nothing | 4 | proved: `InnerStep`, `Perturbed` |
| W14 | Lemma 17 | nothing | 3 | proved: `TwoBlocks` |
| W15 | Proposition, Lemmas 18 to 21, Theorems B and C | all | 3 | proved: `KappaLimit`, `KappaConst`, `UpsLimit`, `UpsLimitTail`, `UpsLimitLoss`, `SharpCountMain`, `SharpMean` |

## 10. Lean statements

The theorems are in the namespace `OracleCount.SharpCount`, those of sections 4.1 and 4.2 in `OracleCount.SharpCount.Mesh`. The files are in `oracle/lean/SharpCount`. The definitions `WHP`, `gap`, `ups`, `Excess`, `tri`, `CloseP`, `unitUps`, `tubeStep`, `tiltRisk`, `blockTube`, `tiltOpt` and `histTube` are in `Basic.lean`, `tubeDensity` is in `TubeDensity.lean`, and the constant `countC` is in `KappaConst.lean`. The file `oracle/lean/SharpCount.lean` imports everything.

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
