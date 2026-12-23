# The sharp bin count and the bin contents in Lean

**Status.** Design, being formalized in `oracle/lean/SharpCount`. The proof below is complete on paper to the best of my knowledge: I know of no missing lemma. A second reader went through all lemmas and found one false side remark in Lemma 5, corrected here, and no gap. No human has read it. Three steps carry the risk and should be refereed first: Lemma 5 (the unit window), Lemma 13 (rigidity of near-optimal chains) and Lemma 16 (the perturbed block comparison). The Lean statements in section 9 compile with `sorry`. Two small simulations are reported in section 8.

The input is `sharp_oracle_risk` and its block comparison in [SharpRisk](../lean/SharpRisk/Main.lean), which are proved, and the tube estimates of [Count](../lean/Count.lean) and [H1Counts](../lean/H1Counts.lean).

## 1. The theorems

$f$ is a density in $H^1[0,1]$, not uniform. Zeros and flat pieces are allowed. $T=n^{1/3}$. Histograms have finitely many real knots and empirical bin masses. $L_g(H)=\|H-g\|_2^2$ and $L_g^*$ is its infimum. $m$ is the number of occupied bins and $D_k$ the number of bins with $k$ observations. $p_k=e^{-k}k^{k-1}/k!$. Pilots $g_n$ come from the same sample and satisfy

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

**The upper half of B needs neither (D) nor the small tolerance.** If only $L_f(H)\le L_f^*+o(n^{-2/3})$, then $m\le(\kappa\int(f|f'|)^{1/3}+o(1))n^{2/3}$.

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

**Order of choice.** $\theta$ (so lo), then $c$, then $\varsigma$, then the constants of the current lemma, then $n\to\infty$. The width $a$ of Lemma 6 depends on lo, hi and the target only, so it may be chosen before $c$ and $\varsigma$.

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

**Lemma 1.** Let $B$ be a finite partition with histogram $H$. There is a finite partition $B'\supset$ (knots of $B$) with the same histogram such that $m(B')=S(H)$. Moreover $m(B')-m(B)$ is the number $q(B)$ of points $x$ in the interior of an occupied bin with $Y(x)=0$, and $|D_k(B)-D_k(B')|\le2q(B)$ for each $k$.

*Proof.* At a knot $Y=0$, because the masses are empirical and $P_n[0,\cdot)$ is the left count. Let $[l,r)$ be an occupied bin with height $h>0$. Between observations $Y$ falls strictly, with slope $-nh$. At an observation it rises by one, just after the point. So $Y$ has at most one zero between two consecutive observations, counted with the left endpoint of the jump. The number of zeros is finite. Let $x$ be an interior zero. Then $nA(x)=nP_n[0,x)$, so both parts of the bin have height $h$. Adding $x$ as a knot leaves $H$ unchanged. Add all interior zeros of all occupied bins. Between two consecutive zeros $A$ increases, so the count increases, and each part is occupied. This gives the formula for $m(B')-m(B)$. One insertion raises $D_k$ by at most two and lowers it by at most one.

Now let $[l,r)$ be an occupied bin of $B'$. There is no zero in its interior.

*At least one up-crossing.* $Y(l)=0$ and $Y(r)=0$. The function $Y$ falls strictly just before $r$, so $Y>0$ there. $Y$ is never positive before the first observation. So there is an observation $x\in[l,r)$ with $Y(x)\le0$ and $Y(x+)=Y(x)+1>0$.

*At most one.* Let $x$ be the first one. After $x$ we have $Y>0$. For another one $Y$ must reach a value at most 0 at some later observation before $r$. Between jumps $Y$ is continuous, and jumps go up. So $Y$ has a zero in the interior. This is excluded.

In an empty bin there is no observation. $\square$

### 3.2 Bounds for the number of up-crossings

**Lemma 2 (one window).** There is a universal $C$ with the following property. Let $W$ be a time window of length $b$ with $T^{-2}\le b\le T/2$, and $\mathcal A\ge1$. There are $Q_W,V_W\ge0$ with $\mathbb EQ_W^4\le C$ and $\mathbb EV_W\le C$ such that almost surely, for every curve $u$ with energy $E$ on $W$,
$$
S(W)\le T\sqrt b\,\bigl(Q_W\mathbf 1_{E\le1}+\mathcal A^{-2}V_W+C\mathcal A E\,\mathbf 1_{E>1}\bigr).
$$
The same bound holds with $T\int_W\rho_a(Y/T)\,dt$ in place of $S(W)$ if $1/T\le a\le1$.

*Proof.* Bisect $W$. A cell of depth $p$ has length $b2^{-p}$. Stop at the first depth $J$ with $T^2b2^{-J}\le2$. For each cell $c$ take $Q_c\ge1$ from `fixed_sample_envelope`, moved to $f$ with `recode`. If the energy on $c$ is at most one, the tube bound at one observation gives $S(c)\le T\sqrt{b2^{-p}}\,Q_c$, since every up-crossing has $|Y|\le1$. For cells of depth $J$ take $Q_c$ to be also at least the number of observations in $c$. Then the bound holds for all curves. All $\mathbb EQ_c^4\le M$.

If $E\le1$ use $Q_W$. If $E>1$, stop at the first cells with energy at most one, or at depth $J$. A stopped cell of depth $p+1$ has a parent of energy more than one. So at most $2E$ cells stop at each depth. For such a cell use
$$Q\le \mathcal A2^{3p/8}+\mathcal A^{-2}2^{-3p/4}Q^3 .$$
The first terms add up to at most $T\sqrt b\cdot2\mathcal AE\sum_p2^{-p/8}\le30\,T\sqrt b\,\mathcal AE$. The second terms are bounded by the sum over all cells of depth $p+1$. So they are at most $T\sqrt b\mathcal A^{-2}V_W$ with
$$\mathbb EV_W\le\sum_p2^{p+1}2^{-p/2}2^{-3p/4}M'\le13M'.$$
For the tube mass, the time in the tube of width $a$ is bounded by the same envelope if $a^2$ is at most the length $\ell$ of the cell. If $a^2>\ell$, then $T\int_c\rho_a\le T\ell/a\le T\sqrt\ell$. Cells of depth $J$ satisfy $T\ell/a\le\sqrt2\,T\sqrt\ell$ because $\ell\le2T^{-2}$. $\square$

**Corollary (few windows).** Let $\Lambda\ge1$. There is $C=C(\Lambda,\mathrm{lo},\mathrm{hi})$ such that for $0<\varsigma\le1$ and $n\ge n_0(\varsigma)$ there is $V\ge0$ with $\mathbb EV\le C\varsigma^{1/16}T^2$ and the following property. For every curve on $K$ with energy at most $\Lambda T$ and every choice of at most $\varsigma T$ windows of length one in $K$, the number of up-crossings in these windows is at most $V$. The choice may depend on the data and on the curve.

*Proof.* Cut each window into cells of length $b\approx\varsigma^{1/2}$. At most $N'=2\varsigma T/b$ of the $N_0\le CT/b$ cells are chosen. Use Lemma 2 with $\mathcal A=b^{-3/8}$. By Hölder $\sum_{\rm chosen}Q_W\le N'^{3/4}(\sum_{\rm all}Q_W^4)^{1/4}$, with mean at most $CN'^{3/4}N_0^{1/4}$. The three terms are at most $C T^2$ times $\varsigma^{3/4}b^{-1/2}$, $b^{-1/2}\mathcal A^{-2}=b^{1/4}$ and $\Lambda b^{1/2}\mathcal A=\Lambda b^{1/8}$. $\square$

**Lemma 3 (loss on a bad region).** Let $\mathcal B\subset[0,1]$ be a finite union of intervals and $\varsigma>0$. For large $n$ there is a random variable $R\ge0$ with
$$\mathbb ER\le T\Bigl(C_*\int_{\mathcal B}(f|f'|)^{2/3}+\varsigma\Bigr),\qquad n\int_{\mathcal B}(H-f)^2\le R+eT$$
for every $H$ of excess $e$, where $C_*=$ `sharpC`.

*Proof.* Use the blocks of SharpRisk that lie in the complement of $\mathcal B$. Let $V_{\mathcal J}$ be the sum of `blockOpt` over them. By `block_compare`, summed over these blocks,
$$V_{\mathcal J}\le(1+3\varepsilon)\,n\int_{\mathcal B^c}(H-f)^2+\mathrm{Err},$$
where Err does not depend on $H$ and $\mathbb E\,\mathrm{Err}\le\varsigma'T$ for suitable $M,k$ and large $n$ (this is the proof of `dens_lower_factor`). So
$$n\int_{\mathcal B}(H-f)^2\le nL_f^*+eT-\frac{V_{\mathcal J}-\mathrm{Err}}{1+3\varepsilon}.$$
Let $R$ be the positive part of $nL_f^*-(V_{\mathcal J}-\mathrm{Err})/(1+3\varepsilon)$. Apply the inequality to histograms of excess tending to zero. It shows that the expression is nonnegative, so $R$ is equal to it. Now $\mathbb EnL_f^*/T\to C_*\int_0^1(f|f'|)^{2/3}$ by `sharp_oracle_risk`. The proof of `average_limit`, applied to the blocks in $\mathcal B^c$, and `modelRisk_ge` give $\liminf\mathbb EV_{\mathcal J}/T\ge C_*\int_{\mathcal B^c}(f|f'|)^{2/3}-\varsigma'$. $\square$

All expectations are additive, so no concentration is needed.

**Lemma 4 (thin and flat regions).** For every $\varepsilon>0$ there is $\theta$, then $c$, then $\varsigma$ in section 2.3 such that for large $n$ there is $V\ge0$ with $\mathbb EV\le\varepsilon T^2$ and $S(\mathcal Z)+S(\mathcal F)\le V+C_\varepsilon eT^2$ for every $H$ of excess $e\le1$.

*Proof, thin region.* Apply the proof of `Dens.majorant` to $B'$. Its root cells are intervals of **probability** length between $1/(2T)$ and $1/T$, so a set where $f=0$ carries no cells. Keep only the root cells that meet $\mathcal Z$. Their number is at most $2TF(\mathcal Z)+C\le2T\,\mathrm{hi}\,\theta+C$. Two changes are needed.

* In `rate_le` and `tree_sum` replace the measure $dx$ by $\mathbf 1_{f>0}dx$. If $\phi(\mathrm{level})>0$ then $\min f>0$ on the cell, so the products do not change. The sum over the descendants of a root cell $r$ is then at most $12\,|r\cap\{f>0\}|$.
* Use $J\le C\log T$ instead of $J\le10\sqrt T$. This is true since $2^J\le T^3$. The error term $T\sqrt T\,J(\int|f'|+1)$ is then $o(T^2)$.

The result is $S(\mathcal Z)\le V_1+24T\,n\int_{\mathcal Z^+}(H-f)^2$, where $\mathcal Z^+$ is the union of the root cells that meet $\mathcal Z$ and
$$\mathbb EV_1\le CT\,\#\{\text{root cells}\}+CT^2|\mathcal Z^+\cap\{f>0\}|+o(T^2)\le C\,(1+\mathrm{hi})\,\theta T^2+o(T^2).$$
(The number of up-crossings and the number of first observations of bins of $B'$ in an interval differ by at most one. $\mathcal Z$ has finitely many components.) For large $n$ the set $\mathcal Z^+$ lies in a fixed finite union of intervals $\mathcal Z'$ with $|\mathcal Z'\cap\{f>0\}|\le2\theta$. Lemma 3 with $\mathcal B=\mathcal Z'$ bounds the loss. Its integral is at most $\mathrm{hi}^{2/3}\int_{\mathcal Z'}|f'|^{2/3}\le\mathrm{hi}^{2/3}\|f'\|_2^{2/3}(2\theta)^{2/3}$, because $f'=0$ almost everywhere on $\{f=0\}$.

*Flat region.* Use Lemma 2 with $\mathcal A=1$ on windows of length $b\ge1$ that meet $\mathcal F$. This gives
$$S(\mathcal F)\le V_2+C\sqrt b\,T\,\mathrm{lo}^{-1}n\int_{\mathcal F'}(H-f)^2,\qquad\mathbb EV_2\le Cb^{-1/2}T^2+o(T^2),$$
where $\mathcal F'$ is a slightly larger fixed finite union of intervals. By Lemma 3 the mean of the last term is at most $C\sqrt b\,\mathrm{lo}^{-1}T^2(\int_{\mathcal F'}(f|f'|)^{2/3}+\varsigma)$. Here $\int_{\mathcal F}|f'|^{2/3}\le c^{2/3}+\varsigma^{2/3}$ by Jensen, and $\mathcal F'\setminus\mathcal F$ is as small as we like. Choose $b$ large, then $c$ and $\varsigma$ small. $\square$

### 3.3 The unit window

Here $\varepsilon\in(0,1]$ and $\tau$ is a set of jumps on $[0,1]$ with `MeshLaws P ε τ`: a Poisson process of rate $\varepsilon^{-2}$ in the sense of finite meshes. $z=$ `preState`, so $z$ rises by $\varepsilon$ and falls with slope $-1/\varepsilon$. $M(h)=$ `realization`: $\varepsilon\sum_\tau h-\varepsilon^{-1}\int h$. For a curve $u$ and a weight $\chi$ let
$$S_\chi(u)=\sum_{s\in\tau}\chi(s)\mathbf 1\{-\varepsilon<z(s)-u(s)\le0\}.$$
For $0\le\beta<1/2$ let $S^\beta_\chi(u)$ count only jumps with $z-u<-\beta\varepsilon$ and $z+\varepsilon-u>\beta\varepsilon$.

**Lemma 5.** Let $\delta,\nu>0$.

1. There are $\beta_0,a_0>0$ such that for $0<a\le a_0$ there is $\varepsilon_0(a)$ with the following property. If $\varepsilon<\varepsilon_0$, there is an event of probability at least $1-\nu$ on which, for all $u$ with energy at most one,
$$\Bigl|\varepsilon S_1(u)-\int_0^1\rho_a(z-u)\,ds\Bigr|\le\delta .$$
2. If $\varepsilon<\varepsilon_0$ and $\beta\le\beta_0$, there is such an event on which $\varepsilon(S_1(u)-S_1^\beta(u))\le\delta$ for all these $u$.
3. There are $\delta_0,\varepsilon_0>0$ such that for $\varepsilon<\varepsilon_0$ and every deterministic $D$ of measure at most $\delta_0$ with `Weight (ind D)` there is such an event on which $\varepsilon S_{\mathbf 1_D}(u)\le\delta$ for all these $u$.

*Proof.* *Step 1, exact identity.* Let $\alpha=\mathbf 1\{z-u>0\}$ and $\alpha'=\mathbf 1\{z+\varepsilon-u<0\}$ at jumps. At a jump $1-\alpha-\alpha'=\mathbf 1\{-\varepsilon\le z-u\le0\}$. Between jumps read $\alpha'$ as $\mathbf 1\{z-u<0\}$. Then $1-\alpha-\alpha'=\mathbf 1\{z=u\}$. This set can have positive measure, but only where $u'=-1/\varepsilon$, so its measure is at most $\varepsilon^2E$ and it contributes at most $\varepsilon E$ to the compensator. Up to this error the compensators cancel and
$$\varepsilon S_\chi(u)=M(\chi)-M(\chi\alpha)-M^-(\chi\alpha') \tag{3.2}$$
up to jumps with $z-u=-\varepsilon$. The weight $\chi$ has values in $[0,1]$. Here $M^-(\chi\alpha')$ is the realization of the reversed path (`MeshLaws.reverse`), with the reversed curve and weight. This is the identity behind `crossings_in_le`. The latter handles the exceptional jumps by robustness. So use (3.2) through step 2 only.

*Step 2, rounding.* Take $l$ large and let $v$ be a rounding of $u$ at the scale $J+l$, where $2^{-J}\approx\varepsilon$, so that $|u-v|\le\beta\varepsilon/4$. Do the same for the reversed curve. Replace $\alpha$ by $\mathbf 1\{z-v>b\}$ and $\alpha'$ by $\mathbf 1\{z+\varepsilon-v'<-b\}$. With $b=\beta\varepsilon/4$ the sum of $\chi(1-\alpha-\alpha')$ over the jumps is at least $S_\chi(u)$. With $b=-2\beta\varepsilon$ it is at most $S_\chi^\beta(u)$, because a term equal to one then needs $z-u<-\beta\varepsilon$ and $z+\varepsilon-u>\beta\varepsilon$. Between jumps $|1-\alpha-\alpha'|\le\mathbf 1\{|z-u|\le3\beta\varepsilon\}$. So the compensator changes the right side by at most
$$\varepsilon^{-1}\,|\{s:|z-u|\le3\beta\varepsilon\}|\le C\beta(Q+\varepsilon)+C\varepsilon E .\tag{3.3}$$
Here $E\le1$ is the energy and $Q$ the tube constant. To see (3.3), split the time by whether $u'<-1/(2\varepsilon)$. This part has length at most $4\varepsilon^2E$. In the other part $z-u$ falls with slope at least $1/(2\varepsilon)$, so one passage takes at most $12\beta\varepsilon^2$. Between two passages there is a jump with $|z-u|\le2\varepsilon$. There are at most $4Q/\varepsilon$ such jumps.

*Step 3, from fine to coarse.* Let $w=2^{-j}$ be a coarse scale and $v_j$ any rounding of $u$ at scale $j$. On the event `WeightedEvent`, of probability at least $1-12e^{-y}$,
$$|M(\chi\mathbf 1\{z-v>b\})-M(\chi\mathbf 1\{z-v_j>0\})|\le C(l)\,y^{C}\,Q\,w^{1/7}. \tag{3.4}$$
This is `weighted_shift` before its coarse step. Its proof sums `WeightedEvent.increment` from $j$ to $J+l$ and never uses that the coarse curve is constant. The same bound holds for the reversed path.

*Step 4, comparison of levels.* Let $|h|\le w/4$. By `exists_rounded_strong` there is a rounding $v_j$ of $u$ at scale $j$ with $|u-v_j|\le3w/4$. The other parts of `Rounded` depend on increments of $u$ only. So $v_j$ is also a rounding of $u+h$. Then (3.2) to (3.4) for $u$ and $u+h$ have the same coarse terms, and
$$|\varepsilon S_\chi(u)-\varepsilon S_\chi(u+h)|\le C(l)y^CQw^{1/7}+C\beta(Q+1)+C\varepsilon . \tag{3.5}$$

*Step 5, averaging over levels.* A jump is an up-crossing of $u+h$ exactly if $h\in[z-u,z-u+\varepsilon)$. So, for $a\le1$,
$$\varepsilon\int\rho_a(h)S_1(u+h)\,dh=\varepsilon\sum_\tau\int_{z-u}^{z-u+\varepsilon}\rho_a=\varepsilon^2\sum_\tau\rho_a(z-u)+O(\varepsilon^3a^{-2}\#\tau)$$
$$=\int_0^1\rho_a(z-u)\,ds+\varepsilon M(\rho_a(z-u))+O(\varepsilon a^{-2})$$
on the event $\#\tau\le2\varepsilon^{-2}$. The term $\varepsilon M(\rho_a(z-u))$ tends to zero in probability as $\varepsilon\to0$ with $a$ fixed, uniformly in $u$: if $|u|>Y+3$ and $|z|\le Y$, everything vanishes. The curves with $|u|\le Y+3$ and energy at most one have a finite net in the sup norm, by step functions. For one step function $\bar v$ the variance of $\varepsilon M(\rho_a(z-\bar v))$ is at most $\varepsilon^2a^{-2}$. Replacing $u$ by the net costs at most $C a^{-2}\|u-\bar v\|_\infty$.

*Part 1.* Given $a$, choose $j$ with $w/8<a\le w/4$. Combine (3.5) with step 5. Choose $y$ and a bound for $Q$ from $\nu$, then $\beta$ and $l$, then $a_0$, and last $\varepsilon_0(a)$.

*Part 2.* The upper and the lower choice of $b$ in step 2 have the same coarse terms.

*Part 3.* By steps 2 and 3 it is enough to bound $M(\mathbf 1_D)$ and $M(\mathbf 1_D\mathbf 1\{z-v_j>0\})$, and their reversals. For a fixed coarse scale $j$ and $|u|\le Y+3$ the curve $v_j$ ranges over a finite family whose size depends on $j$ and $Y$. For each member the time variance is at most $|D|\le\delta_0$. Use `weighted_bernstein` and a union bound. $\square$

This lemma generalizes `few_crossings` in three ways: energy one instead of small energy, all up-crossings instead of robust ones, and tube mass.

**Lemma 6 (sample scale).** Let $\Lambda,\delta>0$. There is $a_0$, depending on $\Lambda,\delta,\mathrm{lo},\mathrm{hi}$ only, such that for $a\le a_0$ and $n\ge n_0(a)$ there is $R\ge0$ with $\mathbb ER\le\delta T^2$ and, for every interval $I$ among finitely many given ones in $K$ and every $H$ with $n\int_K(H-f)^2\le\Lambda T$,
$$\Bigl|S(I)-T\int_{TF(I)}\rho_a(Y/T)\,dt\Bigr|\le R .$$
Likewise there are $\beta_0$, and $\delta_0$, such that the up-crossings in $K$ that are not $\beta_0$-robust, and the up-crossings in a deterministic $D\subset K$ of measure at most $\delta_0$, are at most $R$. For $D$ assume that it is a finite union of intervals. It may depend on $n$.

*Proof.* Cut $TF(K)$ into windows of length $b<1$. On a window rescale time by $b$ and values by $\sqrt b$. The jump size becomes $\varepsilon=1/(T\sqrt b)$ and the width $a/\sqrt b$. The energy does not change. One checks that $T\sqrt b$ times $\varepsilon S-\int\rho_{a/\sqrt b}$ is $S-T\int\rho_a\,dt$.

* *Windows of energy more than one.* There are at most $N'=\Lambda T/\mathrm{lo}$. By Lemma 2 with $\mathcal A=b^{-3/8}$, for both quantities, their total is at most $C_\Lambda b^{1/8}T^2$ in the mean, with a bound that does not depend on the curve. The term with $Q_W$ is not needed here.
* *Windows of energy at most one.* On the event of Lemma 5 the difference is at most $\delta_1T\sqrt b$. Off the event it is at most $CT\sqrt bQ_W$. By `iid_transfer` the events of one window have iid probability at most $C\nu$. So the sum over all $CT/b$ windows has mean at most $CT^2b^{-1/2}(\delta_1+\nu^{3/4})$.

Choose $b$ first, then $\delta_1,\nu$, then $a$. For the last claim, at most $\delta_0^{1/2}T$ windows of length one contain more than a fraction $\delta_0^{1/2}$ of $D$. They are covered by the corollary of Lemma 2. In the other windows use part 3 of Lemma 5 on the cells of length $b$, with the same rule. The finitely many windows at ends of intervals contribute $O(T)$ in the mean. $\square$

The order of choice matters. The factor $b^{-1/2}$ is the reason why Lemma 5 is stated for energy one, and not only for curves that are nearly constant.

### 3.4 The deficit

**Lemma 7 (gain at a contact).** Let $B$ be a partition, $[l',r']$ an interval inside one bin of height $h\in(0,M]$ with $Y(l')=Y(r')=0$, and $x\in(l',r')$ with $Y(x)=0$. Let $g$ be a continuous integral function and $\int_{l'}^{r'}|g'-a|\le\frac{|a|}4(r'-l')$, $|a|\ge c$. Let $0<\beta<1$ and suppose that there is no observation in $[x,x+\beta/(nh))$ if $a>0$, and none in $[x-\beta/(nh),x)$ if $a<0$. There is $c_1=c_1(c,M,\beta)>0$ such that, for $n\ge n_0(c,M,\beta)$, adding knots at $l',r'$ and one more knot near $x$ lowers $L_g$ by at least $c_1n^{-3}$.

*Proof.* Knots at $l'$ and $r'$ do not change $H$. The numbers $nP_n[0,l')<nP_n[0,x)<nP_n[0,r')$ are distinct integers, and $nA$ has slope $nh$. So $x-l'$ and $r'-x$ are at least $1/(nh)\ge1/(nM)$. Let $s=\kappa_0/(n^2h)$ and $y=x+s$ if $a>0$, $y=x-s$ if $a<0$, with $\kappa_0\le\min(\beta,1/2)$. Then no observation lies between $x$ and $y$. So $\zeta:=A(y)-P_n[0,y)$ is $\kappa_0n^{-2}$ times the sign of $a$. Put $a_1=y-l'$, $b_1=r'-y$, $w=r'-l'$. Both are at least $1/(2nM)$. By `bin_gain` the split at $y$ gains
$$\frac{w\,\zeta\,(2\Delta-\zeta)}{a_1b_1},\qquad\Delta=\texttt{chordDev}\,g .$$
By `chord_slope`, $\Delta$ has the sign of $a$ and $|\Delta|\ge|a|a_1b_1/4$. If $\kappa_0\le c/(16M^2)$ then $|\zeta|\le|\Delta|$. The gain is at least $w|\zeta||\Delta|/(a_1b_1)\ge\frac c4w|\zeta|\ge\frac{c\kappa_0}{4M}n^{-3}$. $\square$

Robustness enters here. Without the condition on observations a jump may follow the contact at once. The number of such contacts is not small for free. It is small by Lemma 5(2).

**Lemma 8 (deficit).** With probability tending to one, $S(H)-m(H)\le\varepsilon T^2$ for all near fits at once. 
*Proof.* In an occupied bin let $x_1<\dots<x_q$ be the interior contacts, $x_0=l$, $x_{q+1}=r$. Use the pieces $[x_{2j},x_{2j+2}]$ with $2j+2\le q+1$. There are at least $q/2$ of them. They are disjoint, and the middle contact of each is $x_{2j+1}$. So $S-m$ is at most twice the number of pieces. Each piece contains two bins of $B'$, hence an up-crossing. Sort the pieces.

1. *Pieces that are not inside one interval $I_i\subset G$.* Those inside $\mathcal Z$ or $\mathcal F$ are at most $S(\mathcal Z)+S(\mathcal F)$. The others contain one of finitely many points. Use Lemma 4.
2. *Bins of height $h>M:=4\,\mathrm{hi}+4$.* There $H\le2(H-f)$, so $H\le4(H-f)^2/M$. The bins contain at most $4nL_f(H)/M=O(T)$ observations. The number of contacts is not larger.
3. *Pieces with an observation too close to the middle contact.* Let $a_i>0$. If an observation lies in $[x,x+\beta/(nh))$, then the first one has $Y\in(-\beta,0]$. It is an up-crossing that is not $\beta$-robust. Let $a_i<0$. If an observation lies in $[x-\beta/(nh),x)$, then the last one has $Y(x+)\in(0,\beta]$ after its jump. Again it is an up-crossing that is not $\beta$-robust. Different contacts give different observations. Use Lemma 6.
4. *Pieces $P$ with $\int_P|g_n'-a_i|>\frac{|a_i|}4|P|$.* Let $|g_n'-f'|\le r_n+\nu_n$ as in (D). One of three things holds.
   * $\int_P|f'-a_i|>\frac{|a_i|}8|P|$. Then $P\subset O_i$.
   * $\int_Pr_n>\frac c{16}|P|$. Then $P\subset E_n$, the set where the maximal function of $r_n$ exceeds $c/16$. It is deterministic and $|E_n|\le\frac Cc\int r_n\to0$.
   * $\int_P\nu_n>\frac c{16}|P|$. There are at most $T$ disjoint pieces with $|P|>1/T$. Let $|P|\le1/T$. Some $y\in P$ has $\nu_n(y)>c/16$. Then $W_n>c/16$ on $[y-1/T,y+1/T]\cap[0,1]$. So the cell of the grid of mesh $1/T$ that contains $y$ lies in $\{W_n>c/16\}$. The number of such cells is at most $T\cdot\frac{16}c\int\min(1,W_n)=o_P(T)$, since $c\le16$. Each cell meets a bounded number of windows of length one in time. Use the corollary of Lemma 2.

   For the first two cases let $D_n$ be the union of all cells of the grid of mesh $h_n=1/(32nM)$ that have distance at most $8h_n$ from a cell inside $O\cup E_n$. A piece $P$ has length at least $2/(nM)$, so $P\subset O\cup E_n$ implies $P\subset D_n$. Moreover $|D_n|\le C|O\cup E_n|\le C\varsigma/c+o(1)$, and $D_n$ is a finite union of intervals. Use Lemma 6.
5. *All other pieces.* Lemma 7 applies with $g=g_n$. The changes are in disjoint intervals, so the gains add up. A near fit has at most $\tau_nn^3/c_1=o(T^2)$ such pieces, since $\tau_n=o(n^{-7/3})$. $\square$

### 3.5 The Borel law for the completed partition

**Lemma 9.** For each $k$ and $\varepsilon>0$, with probability tending to one, $|D_k(B')-p_km(B')|\le\varepsilon T^2$ for all $H$ of excess at most one.

*Proof.* Fix one of the finitely many components $I=[x_0,x_1]$ of $K$. Bins of $B'$ that are not inside $K$ contribute at most $2S(\mathcal Z)+C$ to the left side, by Lemma 4 small. On $I$ the function $F$ is strictly increasing. For $y\in[nF(x_0),nF(x_1)]$ let $x(y)=F^{-1}(y/n)$ and $B(y)=nA(x(y))$. This is continuous and increasing. Let $\bar K$ be the set of knots of $B'$ together with the closures of its empty bins. On $\bar K$ we have $Y=0$. Let
$$R_I=\{nP_n[0,x):x\in\bar K\cap I\},\qquad y(r)=nF(\text{least }x\in\bar K\cap I\text{ of rank }r).$$
These data satisfy the conditions of `FitData`, with $[0,n]$ replaced by $[nF(x_0),nF(x_1)]$ and with the condition `contact` only at times $y$ without an observation. Indeed at such a time $B(y)=nP_n[0,x(y)]$ says $Y(x(y))=0$. So $x(y)$ is a knot of $B'$ or lies in an empty bin. The proof of `FitData.block_compare` uses `contact` at one place, in [BlockCompare](../lean/BorelCounts/BlockCompare.lean) (`h.contact t`), for a time $t$ in an interval that contains no observation (`hf` there). So the weaker condition is enough. The gaps of $R_I$ equal to $k$ are the bins of $B'$ inside $I$ with $k$ observations, up to two.

Now follow `MarkedMin.size_deviation`. Regular blocks: `BadSample` depends on the times $F(X_i)$ only, so `good_sample` holds for $f$ by `recode`. Blocks on which $B(y)-y$ moves: `moves_card`, with the energy on $I$ from (3.1). Blocks that hold a knot: `holds_card`, with `near_time_majorant` applied to the curve that equals $u$ on $I$ and is constant outside. Its energy is at most $nL_f(H)/\mathrm{lo}$. One random variable $U$ serves all curves, so finitely many intervals cost a constant factor. The error is
$$\eta\,m(B')+9q^8+5q^{32}E+55Uq^{-2},\qquad q=\mathrm{slow}(n)\to\infty,\quad q^{64}\le T,$$
with $E=O_P(T)$ and $U=O_P(T^2)$. Since $m(B')=S=O_P(T^2)$ by `Dens.majorant` for $B'$, the claim follows with $\eta$ small. $\square$

### 3.6 A lower bound for all near fits

**Lemma 10.** There is $c_f>0$ such that with probability tending to one $S(H)\ge c_fT^2$ for all $H$ of excess $e\le c_f$.

*Proof.* Use the `Setup` of [H1Counts](../lean/H1Counts/Main.lean) near a Lebesgue point of $f'$ with $f>0$ and $f'\ne0$. It gives an interval $[A,B]$, a calm set $O$ and, with probability tending to one, at least $q_1T$ disjoint blocks $p$ with the properties `LocalBlock`, `CoreOff` and `Keep`. By `NearOn.block` a block carries at least $\beta T\sqrt d$ robust up-crossings if $H$ is optimal up to $\kappa_1/n$ for changes in an interval $[A_p,B_p]$ around the block, and if every bin that meets the middle part of the block lies in $[A_p,B_p]$. Let $\Lambda'$ be large and $A_p,B_p$ at distance $2\Lambda'/T$ from the block.

* *Blocks that meet a bin longer than $\Lambda'/T$.* A bin of length $w$ in $[A,B]$ that is not inside $O$ costs $n\int(H-f)^2\ge\frac1{40}a^2nw^3$. So the total length of such bins is at most $C\Lambda'^{-2}$. The total length of bins inside $O$ is at most $|O|$. (A bin that leaves $[A,B]$ is cut at $A$ or $B$.) These bins meet at most $CT(\Lambda'^{-2}+|O|)$ blocks. This is at most $q_1T/4$ for $\Lambda'$ large and $|O|/(B-A)$ small. The latter can be arranged after $q_1/(B-A)$ is fixed, because the interval shrinks to a Lebesgue point.
* *The others.* Keep a fraction $c(\Lambda')$ of them such that the intervals $[A_p,B_p]$ are disjoint. If $H$ is not optimal up to $\kappa_1/n$ inside $[A_p,B_p]$, there is a change inside it that gains more than $\kappa_1/n$. Such changes can be made at the same time. So at most $eT/\kappa_1$ blocks fail.

For small $e$ at least $c'T$ blocks remain. $\square$

The bound $\frac1{40}a^2w^3$: on such a bin $f$ differs from a line of slope $a$ by at most $|a|w/8$, and a line of slope $a$ has distance $|a|w^{3/2}/\sqrt{12}$ from the constants. Finally $(12^{-1/2}-\frac18)^2>\frac1{40}$.

### 3.7 Proof of Theorem A

All near fits have excess $o_P(1)$. By Lemmas 1, 8 and 9, $|D_k-p_km|\le\varepsilon T^2$ for each fixed $k$. By Lemmas 8 and 10, $m\ge\frac12c_fT^2$. So $|D_k/m-p_k|$ is small for $k<k_0$. The $p_k$ sum to one, so `sum_abs_le` gives the sum over all $k$. $\square$

## 4. The Gaussian mesh model

Fix $\delta=1/k$ for an integer $k\ge16$, or any $\delta\le1/16$ with the obvious changes. The chain is $\{0,\delta,\dots,M\}$. $W$ is the partial sum process with independent increments $N(0,\delta)$ between neighbours. A **partition** $\pi$ is a finite set of mesh points that contains $0$ and $M$. Its cost is
$$
\mathrm{cost}(\pi)=\sum_{\text{bins}}\Bigl(\frac{(\Delta W)^2}w+\frac{w^3}{12}\Bigr).
$$
This is `modelCost 1 1 δ`. $V$ is the minimum and $\mathrm{exc}(\pi)=\mathrm{cost}(\pi)-V$. $I_\pi$ is the interpolation of $W$ at the knots, $s_\pi$ its slope, and $u_\pi(x)=I_\pi(x)+\frac12(x-s)(e-x)$ on a bin $[s,e]$. The tube mass is
$$
\Phi(\pi)=\delta\sum_{x}\rho_a(W(x)-u_\pi(x)),
$$
over mesh points $x<M$. It is a sum over the bins. $0\le\Phi\le M/a$. For a bin of length $w=\alpha+\gamma$, a split at distances $\alpha,\gamma$ gives
$$
\text{old cost}-\text{new cost}=\frac{\alpha\gamma w}4-\frac{D^2w}{\alpha\gamma},\qquad D=W-I_\pi\text{ at the new knot}. \tag{4.1}
$$

For $\eta>0$ let $V_{\pm\eta}=\min_\pi(\mathrm{cost}\pm\eta\Phi)$ and
$$
A^+_\eta=\frac{V_\eta-V}\eta,\qquad A^-_\eta=\frac{V-V_{-\eta}}\eta .
$$
Directly from the definitions, for every $\pi$,
$$
A^+_\eta-\frac{\mathrm{exc}(\pi)}\eta\le\Phi(\pi)\le A^-_\eta+\frac{\mathrm{exc}(\pi)}\eta. \tag{4.2}
$$
In particular $A^+_\eta\le A^-_\eta$. If $\pi_\pm$ minimize the two perturbed costs, then
$$
A_\eta^--A_\eta^+=\Phi(\pi_-)-\Phi(\pi_+)-\frac{\mathrm{exc}(\pi_-)+\mathrm{exc}(\pi_+)}\eta. \tag{4.3}
$$

### 4.1 Local facts

For a set $e$ let $R_e\ge11$ be the least integer such that every mesh interval $J$ that meets $e$ and has length $w\ge R_e$ satisfies $\operatorname{osc}_JW\le w^2/11$. By Doob's inequality with moment 14, $\mathbb P(R_e>R)\le C(1+|e|)R^{-20}$. The constant does not depend on $k,M$.

**(L1)** Let a bin of $\pi$ meet $e$ and have length $w\ge R_e$. Then one split lowers the cost by at least $w^3/100$. *Proof.* Split near the middle, so $\alpha\gamma\ge\frac29w^2$. By (4.1) the gain is at least $\frac{w^3}{18}-\frac92\frac{w^3}{121}\ge\frac{w^3}{100}$.

**(L2)** Let $Q$ be an interval of length $\ge1$, and let the part of $\pi$ between two knots $p,q$, with $Q\subset[p,q]$ and $q-p\le|Q|+2R$, $R\ge R_Q$, be optimal up to $x\ge0$ for changes inside $[p,q]$. Then $\int_Qs_\pi^2\le C(|Q|+R)^5+x$. *Proof.* Compare with steps of length between $\frac12$ and one. (If $q-p$ is large, use the bound for the oscillation of $W$ on an interval of length $q-p\ge R_Q$. If $q-p<R$, use an interval of length $R$.)

### 4.2 Pinning

**Lemma 11.** Let $0<\gamma\le1/64$, and let $c$ be a mesh point with $|W(s)-W(c)|\le\gamma$ for $|s-c|\le2$ and $|W(s)-W(c)|\le|s-c|^2/32$ for $|s-c|\ge2$. Assume that $c$ has distance at least two from the ends of the chain and that $\delta\le\gamma/8$. For every partition $\pi$ there is a partition $\pi^c$ that contains $c$, with
$$\mathrm{cost}(\pi^c)\le\mathrm{cost}(\pi)+5\gamma-\tfrac1{50}\sum_{h>4}h^3 .$$
Let $p$ be the last knot of $\pi$ with $p\le c-\gamma$ and $q$ the first with $q\ge c+\gamma$. The partitions agree outside $(p,q)$. The sum is over $h\in\{c-p,q-c\}$ with $h>4$.

*Proof.* Remove the knots in $(p,q)$ and add $c$. If $h=c-p>2$, add also a mesh point nearest to the midpoint of $[p,c]$. Do the same on the right. Compare the left side with the bin of $\pi$ that starts at $p$.

*Case $h\le2$.* The new bin costs at most $\gamma^2/h+h^3/12\le\gamma+h^3/12$.

*Case $h>2$.* The new bins have length $h/2$ up to $\delta$. $|W(p)-W(c)|\le h^2/32$. At the midpoint the difference is at most $\max(\gamma,(h/2+\delta)^2/32)$. So the variance part is at most $\frac2h(1+\frac1{16})\bigl((\frac{h^2}{32}+\gamma')^2+\gamma'^2\bigr)$ with $\gamma'=\max(\gamma,h^2/120)$. This is at most $0.004h^3$ for $h\ge2$. The bias part is at most $0.0215h^3$. The total is at most $0.026h^3$.

*Old cost.* If $\pi$ has a knot in $(c-\gamma,c+\gamma)$, the old bin on the left has length at least $h-\gamma$, and its cost is at least $(h-\gamma)^3/12$. The old bin on the right is a different one. If there is no such knot, the old bin is $(p,q)$. Its cost is at least $((c-p)^3+(q-c)^3)/12$. In both cases the new cost minus the old cost is, for each side, at most $2\gamma$ if $h\le2$, since $h^3-(h-\gamma)^3\le12\gamma$. It is at most $0.026h^3-0.081h^3<-h^3/50$ if $h>2$. $\square$

The knot nearest to $c$ may be arbitrarily close to $c$, and $W$ may oscillate there. This is why the proof removes all knots in $(c-\gamma,c+\gamma)$. No local modulus at $c$ is needed.

**Lemma 12.** Let $\mathrm{Flat}_L(c)$ be the condition of Lemma 11 for $|s-c|\le L$ only. There is $p_0(\gamma)>0$ with $\mathbb P(\mathrm{Flat}_L(c))\ge p_0(\gamma)$ for all $L\ge2$ and $\delta\le\delta_0(\gamma)$.

*Proof.* Take a fixed $L_0$. By Doob's inequality the probability that $|W(s)-W(L_0)|\le\frac{s^2}{32}-\gamma$ for all $s\ge L_0$ is at least $\frac12$ if $L_0$ is large. It remains to bound from below the probability that $|W|\le\gamma$ on $[0,L_0]$. The left side is the same and independent. Cut $[0,L_0]$ into steps of length $\iota$. By Doob's inequality a step has oscillation at most $\gamma/2$ with probability at least $\frac34$ if $\iota$ is small. By symmetry such a step has nonnegative increment with probability at least $\frac38$, and the same for nonpositive increments. After each step choose the sign that is opposite to the sign of the current value. Then $|W|\le\gamma/2$ at the ends of the steps and $|W|\le\gamma$ in between. The steps are independent, so the probability is at least $(3/8)^{L_0/\iota+1}$. $\square$

### 4.3 Rigidity

**Lemma 13.** For $a,\vartheta>0$ there are $\eta,M_0,\delta_0>0$ such that for all $\delta\le\delta_0$ and all chains of length $M\ge M_0$
$$
\mathbb E\bigl[2V-V_\eta-V_{-\eta}\bigr]\le\vartheta\,\eta\,M .
$$

By (4.3) it is enough to find a random variable $\mathcal X$ with $\mathbb E\mathcal X\le\vartheta M$ and, for all partitions $\pi,\pi'$,
$$
|\Phi(\pi)-\Phi(\pi')|\le\mathcal X+\frac{\mathrm{exc}(\pi)+\mathrm{exc}(\pi')}\eta. \tag{4.4}
$$

**Constants**, chosen in this order. $\vartheta_1$ small depending on $\vartheta,a$. Then the window length $K$, $R=K^{1/10}$. Then $\alpha_2=\vartheta_1/R$, $\sigma_2=\alpha_2^2/4$, then $\alpha$, then $\sigma_1$, then the cell length $r$, then the slope tolerance $\rho_*$, then the shift $t$, then the excess tolerance $x_*$, then $\gamma$, then the block length $\bar M$, then $\delta_0,M_0,\eta$. The important point is that $t$ is fixed before $\gamma$ and $\bar M$.

*Step 0, blocks and pins.* Cut the chain into blocks of length $\bar M$. The remainder is at most $\bar M\le\vartheta_1M$. In each block the *sides* are the two end pieces of length $\vartheta_1\bar M$, and the *core* is the rest. Put $L=\lceil\bar M^{1/2}\rceil$. Each side contains at least $c\vartheta_1\bar M^{1/2}$ points whose $L$-neighbourhoods are disjoint and lie in the side. Let $c_j$ be the first of them on the left side that satisfies $\mathrm{Flat}_L$, and $c_j'$ the same on the right side. They exist with probability at least $1-2(1-p_0(\gamma))^{c\vartheta_1\bar M^{1/2}}$. **They depend on the increments of $W$ in the sides only.** Call the block *closed* if they exist and if $|W(s)-W(c)|\le|s-c|^2/32$ for both pins $c$ and all mesh points $s$ of the chain with $|s-c|\ge L$. By Doob's inequality the second condition fails for some possible pin with probability at most $C\bar ML^{-20}$. For large $\bar M$ a block is closed with probability at least $1-\vartheta_1$.

For a partition $\pi$ let $\hat\pi$ be the result of Lemma 11 at all pins of all closed blocks, one after the other. If a bin contains several pins the lemma is applied to the current partition, so this makes sense. A pin that has been added is not removed, since pins have distance at least $L$. Let $J\le M/\bar M$ be the number of closed blocks. Let $x_j(\pi)$ be the cost of $\hat\pi$ on $[c_j,c_j']$ minus the least cost $V_j$ of partitions of $[c_j,c_j']$. Replacing $\hat\pi$ by the best ones on all $[c_j,c_j']$ gives a partition. So
$$
\sum_jx_j(\pi)+\tfrac1{50}\sum h^3\le\mathrm{exc}(\pi)+10\gamma J. \tag{4.5}
$$
The second sum is over all $h>4$ in the applications of Lemma 11. Outside the changed intervals $u_\pi=u_{\hat\pi}$. Their total length is at most $16J+2\sum h\le16J+C(\mathrm{exc}(\pi)+\gamma J)$. So
$$|\Phi(\pi)-\Phi(\hat\pi)|\le\tfrac Ca(J+\mathrm{exc}(\pi)),\qquad J\le M/\bar M\le\vartheta_1M . \tag{4.6}$$

*Step 1, slopes.* Let $e$ be a mesh interval of length $r$ in the core of a closed block, $E(x)=|e\cap(-\infty,x]|$. For $|h|\le t\le1$ let $U(h)$ be the least cost on $[c_j,c_j']$ for the path $W+hE$, with the same pins. For a partition $\pi$ of $[c_j,c_j']$
$$
\mathrm{cost}_{W+hE}(\pi)=\mathrm{cost}_W(\pi)+2h\int_es_\pi+h^2\sum_{\text{bins}}\frac{(\Delta E)^2}w,\qquad\sum\frac{(\Delta E)^2}w\le r .
$$
Use $\hat\pi$ for $h=-t$ and $\hat\pi'$ for $h=t$, and the reverse. This gives
$$
2t\Bigl|\int_es_{\hat\pi}-\int_es_{\hat\pi'}\Bigr|\le\mathcal D_e+x_j(\pi)+x_j(\pi'),\qquad \mathcal D_e=2U(0)-U(t)-U(-t)+2rt^2 . \tag{4.7}
$$
*Claim:* $0\le\mathcal D_e$ and $\mathbb E[\mathcal D_e;\text{pins exist}]\le C_rt^2$, where $C_r$ depends on $r$ only. The sign follows from (4.7) with $\pi=\pi'$ optimal. For the mean condition on the increments outside $e$. Then the pins are fixed and the increments in $e$ are independent normal. Let $G=\int_edW$. The law of $W+tE$ has density $e^{tG-t^2r/2}$ with respect to the law of $W$. Put $\mathcal A(W)=U(0)-U(-t)$. Then $U(t)-U(0)=\mathcal A(W+tE)$, so
$$
\mathbb E[2U(0)-U(t)-U(-t)]=\mathbb E\bigl[\mathcal A(W)(1-e^{tG-t^2r/2})\bigr]\le(\mathbb E\mathcal A^2)^{1/2}(e^{t^2r}-1)^{1/2}.
$$
Compare each of the two minima with the minimizer of the other one. This gives $|\mathcal A|\le2t\int_e|s|+rt^2$, where $s$ is the slope of an optimal partition for $W$ or for $W-tE$. By (L1) and (L2), $\int_e|s|\le C(r+R_e)^3$. For the path $W-tE$ the oscillation changes by at most $tr\le1$, which (L1) and (L2) allow after replacing 11 by 10.5. The moments of $R_e$ are bounded, so $\mathbb E\mathcal A^2\le C_rt^2$. This proves the claim.

**The bound does not depend on the length of the block.** That is why $t$ can be chosen before $\gamma$ and $\bar M$.

*Step 2, good windows.* Cut the cores into windows $Q$ of length $K$ and the windows into cells $e$ of length $r$. The window is good if

* (a) $R_Q\le R$,
* (b) $|W(x)-W(y)|\le\sigma_2/4$ for $x,y\in Q$, $|x-y|\le\alpha$,
* (c) there is no affine function $\ell$ and no points $z_0,z_1,z_2$ within $R$ of the left end, the middle and the right end of $Q$ with $|W(z_i)-\ell(z_i)|\le1$ for all $i$,
* (d) $\mathcal D_e\le t\rho_*$ for all cells $e$ of $Q$.

Its probability is at least $1-\vartheta_1$. For (a) the failure probability is at most $CKR^{-20}=C/K$. For (c), on (a) the oscillation of $W$ on intervals of length $R$ is at most $R^2/11\le K^{1/5}$. Outside an event of probability $CK^{-1/5}$ the total increment on $Q$ is at most $K^{0.6}$. If (c) fails, then the second difference $W(\text{mid})-\frac12(W(\text{left})+W(\text{right}))$ is at most $CK^{1/5}$. It is $N(0,K/4)$, so this has probability at most $CK^{-0.3}$. For (b) use fourth moments on a grid of mesh $\alpha$: the failure probability is at most $CK\alpha/\sigma_2^4$, so $\alpha$ is small depending on $K,\sigma_2$. For (d) use Markov's inequality: at most $\frac Kr\cdot\frac{C_rt}{\rho_*}$, so $t$ is small depending on $K,r,\rho_*$.

*Step 3, two partitions on a good window.* Let $Q$ be a good window in block $j$, and $x_j(\pi),x_j(\pi')\le x_*$ with $x_*\le\min(1,\frac12t\rho_*,\alpha_2^3/16)$. Write $\pi,\pi'$ for $\hat\pi,\hat\pi'$. By (L1) all bins that meet $Q$ are shorter than $R$. By (L2) $\int_Qs^2\le Y:=CK^5$ for both. By (4.7) $|\int_e(s_\pi-s_{\pi'})|\le\rho_*$ for every cell.

(i) *The interpolations differ by a constant.* Let $\Delta I=I_\pi-I_{\pi'}$. Between ends of cells in $Q$ it changes by at most $\frac Kr\rho_*$. Inside a cell each interpolation changes by at most $\sqrt{rY}$. Choose $r$, then $\rho_*$, such that $\Delta I=\bar\beta+O(\sigma_1)$ on $Q$ for some number $\bar\beta$.

(ii) *The constant is small.* Suppose first that no knot of $\pi$ in $Q$ is within $\alpha$ of a knot of $\pi'$ in $Q$. Consider intervals of length $\alpha/2$ in $Q$, each shifted by $\alpha/4$ from the previous one. Each contains no knot of $\pi$ or no knot of $\pi'$. So one of the two interpolations is affine on it. Hence $I_\pi$ is within $2\sigma_1$ of an affine function. Two consecutive affine functions differ by at most $4\sigma_1$ on an overlap of length $\alpha/4$, so their slopes differ by at most $32\sigma_1/\alpha$. There are at most $4K/\alpha$ intervals. So $I_\pi$ is within $C\sigma_1K^2/\alpha^2\le1$ of one affine function on $Q$, for $\sigma_1$ small. But $I_\pi=W$ at the knots of $\pi$, and there are knots within $R$ of the left end, the middle and the right end. This contradicts (c). So there are knots $p$ of $\pi$ and $p'$ of $\pi'$ in $Q$ with $|p-p'|\le\alpha$. Then
$$|\Delta I(p)|=|W(p)-I_{\pi'}(p)|\le|W(p)-W(p')|+|I_{\pi'}(p')-I_{\pi'}(p)|\le\tfrac{\sigma_2}4+\sqrt{\alpha Y}.$$
With $\alpha$ and $\sigma_1$ small, $|\Delta I|\le\sigma_2$ on $Q$.

(iii) *Long bins agree.* Let $[s,e]$ be a bin of $\pi$ and $q'\in(s,e)\cap Q$ a knot of $\pi'$ with distance at least $\alpha_2$ from $s$ and $e$. A new knot of $\pi$ at $q'$ has $D=W(q')-I_\pi(q')=-\Delta I(q')$, so $|D|\le\sigma_2$. With $\alpha\gamma\ge\alpha_2w/2$ and $w\ge2\alpha_2$ the gain in (4.1) is at least
$$\frac{\alpha_2w^2}8-\frac{2\sigma_2^2}{\alpha_2}\ge\frac{\alpha_2^3}2-\frac{\alpha_2^3}8>x_* .$$
This is impossible. So every knot of $\pi'$ in $[s,e]\cap Q$ is within $\alpha_2$ of $s$ or $e$. The same holds with $\pi,\pi'$ exchanged.

(iv) *The bumps agree.* Let $x\in Q$ have distance at least $2R$ from the ends of $Q$. Let $[s,e]\ni x$ and $[s',e']\ni x$ be the bins, and $\mathrm{b}=\frac12(x-s)(e-x)$, $\mathrm{b}'$ the same for $\pi'$. If $x$ is within $2\alpha_2$ of $\{s,e\}$ and within $2\alpha_2$ of $\{s',e'\}$, both bumps are at most $\alpha_2R$. Otherwise let $x$ have distance more than $2\alpha_2$ from $s$ and $e$. By (iii) $s'\le s+\alpha_2$ and $e'\ge e-\alpha_2$, so $x$ has distance more than $\alpha_2$ from $s'$ and $e'$. By (iii) for the other partition $s\le s'+\alpha_2$ and $e\ge e'-\alpha_2$. So $|\mathrm b-\mathrm b'|\le2\alpha_2R$. The remaining case is symmetric.

So $|u_\pi-u_{\pi'}|\le\sigma_2+2\alpha_2R\le3\vartheta_1$ on $Q$ except near its ends. Since $\rho_a$ has Lipschitz constant $a^{-2}$, the tube masses on $Q$ differ by at most $3\vartheta_1a^{-2}K+4Ra^{-1}$.

*Step 4, sum.* The density of $\Phi$ is at most $1/a$. The following parts are not covered by step 3: the remainder, the sides, blocks that are not closed, windows that are not good, and blocks with $x_j(\pi)>x_*$ or $x_j(\pi')>x_*$. The first four have mean total length at most $C\vartheta_1M$ and do not depend on $\pi,\pi'$. By (4.5) the number of blocks of the last kind is at most
$$\frac{\mathrm{exc}(\pi)+\mathrm{exc}(\pi')+20\gamma J}{x_*}.$$
Their length is at most $\bar M$ times this. Choose $\gamma\le\vartheta_1x_*/20$. Then $\bar M\cdot20\gamma J/x_*\le\vartheta_1M$. With (4.6) this proves (4.4) with $\mathbb E\mathcal X\le C(a^{-2}\vartheta_1+a^{-1}\vartheta_1+a^{-1}RK^{-1})M$ and
$$\frac1\eta=\frac{\bar M}{ax_*}+\frac Ca .\qquad\square$$

**Remark.** (4.4) holds for all pairs of partitions, so it says that every partition with excess at most $\eta\vartheta M$ has nearly the same tube mass. No limit $M\to\infty$ or $\delta\to0$ is taken. The constants are uniform.

### 4.4 The tube density

**Lemma 14.** For $a>0$ there is $\omega(a)\in[0,1/a]$ with the following property. For every $\vartheta$ there are $\eta,M_0,\delta_0$ such that $|\mathbb EA^\pm_\eta/M-\omega(a)|\le\vartheta$ for $\delta\le\delta_0$, $M\ge M_0$.

*Proof.* Let $\vartheta_2>0$ and take $\eta$ from Lemma 13. $\mathbb EV/M\in[C_*,C_*+\eta\vartheta_2]$ for $\delta\le\delta_1$, $M\ge M_1$ (`modelRisk_near`, `sharpC_mul_le`). It is enough to compare two pairs $(M,\delta)$ and $(M',\delta')$, and we may do it in two steps.

*Length.* Let $M'=uM$ with the same $\delta$. Join the optimal partitions of the $u$ parts to a partition $\pi$. Then $\mathbb E\,\mathrm{exc}(\pi)\le\eta\vartheta_2uM$, and $\Phi(\pi)$ is the sum of the tube masses of the parts. By (4.2) and Lemma 13, $\mathbb EA_\eta^\pm(M')/M'$ and $\mathbb EA^\pm_\eta(M)/M$ differ by at most $4\vartheta_2$. Two lengths $M,M''$ are compared through $u$ with $uM$ close to a multiple of $M''$. The remainder costs at most $M''/a$.

*Mesh.* Let $\delta'=\delta/q$ and use the same path $W$ (`modelCost_group`). An optimal partition for mesh $\delta$ is a partition for mesh $\delta'$ with $\mathbb E\,\mathrm{exc}\le\eta\vartheta_2M$. Its two tube masses are Riemann sums of the same function. They differ by at most $a^{-2}$ times $\delta'\sum_x|(W-u_\pi)(x)-(W-u_\pi)(\bar x)|$, where $\bar x$ is $x$ rounded down to the coarse mesh. The mean of this is at most $CM\delta^{1/2}$, by the energy bound $\int s_\pi^2\le V$. Two meshes with a rational ratio are compared through a common refinement. For other pairs use that both sides are continuous in $\delta$ for a fixed number of cells, by `opt_lip` and dominated convergence. The values of $\omega$ found for different $\vartheta$ agree, since $A^+_\eta$ decreases and $A^-_\eta$ increases in $\eta$. $\square$

**Lemma 15 (scaling).** Let the slope be $a_1>0$ and the density $b>0$: the cost is `modelCost a_1 b δ`, the path is $\sqrt bW$, the bump is $\frac{a_1}2(x-s)(e-x)$ and the tube mass is $b\delta\sum\rho_a$. Then the limits in Lemma 14, per unit of length, are $(a_1b)^{1/3}\,\omega(a/v)$ with $v=(b^2/a_1)^{1/3}$.

*Proof.* Put $\ell=(b/a_1^2)^{1/3}$. Use length unit $\ell$ and value unit $v=a_1\ell^2=\sqrt{b\ell}$. The cost becomes $b$ times the normalized cost (`modelRisk_scale`). The tube mass per unit length becomes $\frac bv\,\omega(\frac av)$, and $b/v=(a_1b)^{1/3}$. The factor $\eta$ is multiplied by a constant that depends on $a_1,b$. $\square$

## 5. Theorem B

**Blocks.** $N=\lceil T/M\rceil$ blocks, each with $m=Mk$ cells, and mesh points $z_0,\dots,z_m$ in block $J$, as in SharpRisk. (There $M$ is called $T$.) Let $c_J(i,j)=$ `blockCost`. For $z_i<z_j$ let $H_{ij}$ be the height of the bin $[z_i,z_j)$. Put
$$
\varphi_J(i,j)=\sum_{l=i}^{j-1}T(F(z_{l+1})-F(z_l))\,\rho_a\bigl(T^2(P_n[z_i,z_l)-(z_l-z_i)H_{ij})\bigr).
$$
$V_J^\eta=\mathrm{opt}(c_J+\eta\varphi_J,m)$ for real $\eta$, $V_J=V_J^0$. For a histogram $H$ let $\Phi_J(H)=\int_{J}\rho_a(Y/T)\,Tf\,dx$. Let $\mathcal J$ be the set of blocks inside one interval $I_i\subset G$, and $\Phi_{\mathcal J}(H)=\sum_{J\in\mathcal J}\Phi_J(H)$.

**Lemma 16 (perturbed comparison).** Let $\varsigma_1,\eta_1>0$ and $|\eta|\le\eta_1$. For $\varsigma$ small, $M$ large, $\varepsilon$ small, $k$ large and $n$ large there are random variables $\mathrm{Err},\mathrm{Err}'\ge0$ with means at most $\varsigma_1T$ such that for every $H$ of excess $e\le1$
$$
\sum_{J\notin\mathcal J}V_J+\sum_{J\in\mathcal J}V_J^\eta\le(1+3\varepsilon)\,nL_f(H)+\eta\,\Phi_{\mathcal J}(H)+\mathrm{Err}+\eta_1\mathrm{Err}' .
$$
The bound for Err does not involve $\eta$ or $a$.

*Proof.* For $J\notin\mathcal J$ this is `block_compare`. Let $J\in\mathcal J$. `block_compare` gives, by the induction `from_knot`, a chain of mesh points and bounds each of its steps. The knots of $H$ in the interior of the block are rounded down to the mesh. Among several knots in one cell only the last one $s$ is kept. The next step ends at the cell of the next knot $s'$. So the step $(i,j)$ with $z_i\le s<z_{i+1}$, $z_j\le s'<z_{j+1}$, $i<j$, corresponds to a single bin $[s,s')$ of $H$. The first and the last step of the chain are different. They correspond to the parts of the block before the first and after the last knot that is not within one unit of the end. Add $\eta\varphi_J$ to the cost of each step. The induction goes through if each step satisfies
$$
\Bigl|\varphi_J(i,j)-\int_{z_i}^{z_j}\rho_a(Y/T)Tf\,dx\Bigr|\le\text{error of the step}. \tag{5.1}
$$

*Inner steps.* Let $\mu$ be the largest value of $|Z(x)-Z(y)|$ for $x,y$ in one cell or in neighbouring cells of the block, plus $1/T$. Let $\mathcal E$ be $n\int_J(H-f)^2+c_J(i,j)$. The comparison of costs gives $c_J(i,j)\le2n\int_J(H-f)^2+$ (the errors in `block_compare`). In units of $1/T$ of physical length the curve $u=T^2(A-F)$ satisfies $|u(x)-u(y)|\le(|x-y|T\mathcal E)^{1/2}$, by Cauchy and Schwarz. The same holds for the curve $u_{ij}=T^2((x-z_i)H_{ij}+P_n[0,z_i)-F(x))$ on $[z_i,z_j]$. On $[s,z_j]$ both $A$ and the chord are affine, so $u-u_{ij}$ is affine. Its largest absolute value is attained at $s$ or $z_j$. At $s$: $u(s)=Z(s)$ and $u_{ij}(z_i)=Z(z_i)$. At $z_j$: $u_{ij}(z_j)=Z(z_j)$ and $u(s')=Z(s')$. So $|u-u_{ij}|\le\mu+2\sqrt{\mathcal E/k}$ on $[s,z_j]$. On $[z_i,s]$ both $Y/T$ and the argument of $\rho_a$ in $\varphi_J$ are at most $\mu+\sqrt{\mathcal E/k}$, since they vanish at $s$ and $z_i$. Together, for $x$ in the cell $l$, the two arguments of $\rho_a$ differ by at most $C(\mu+\sqrt{\mathcal E/k})$. So the error of the step is at most $C\,\mathrm{hi}\,a^{-2}(\mu+\sqrt{\mathcal E/k})$ times the length of the step in units. The sum over the steps of a block is at most
$$C\,\mathrm{hi}\,a^{-2}M\bigl(\mu+\sqrt{\mathcal E/k}\bigr). \tag{5.2}$$

*Outer steps.* Their error is at most $2\,\mathrm{hi}/a$ times their length in units.

*Bad blocks.* Let $\varsigma_2>0$ be small. Call $J$ bad for $H$ if $n\int_J(H-f)^2>\varsigma_2^{-1}M$, or if one of the bins of $H$ in the outer steps has more than $\varsigma_2M$ units of length inside $J$. For a bad block use $V_J^\eta\le V_J+\eta_1\mathrm{hi}M/a$, the inequality `block_compare` for $V_J$, and $\eta\Phi_J\ge-\eta_1\mathrm{hi}M/a$. The error is $2\eta_1\mathrm{hi}M/a$. The number of blocks that are bad for the first reason is at most $\varsigma_2nL_f(H)/M\le C\varsigma_2T/M$, up to a random variable with a small mean. For the second reason: a bin with $w\ge\varsigma_2M$ units inside $J\subset I_i$ either has this part inside $O_i$ or costs at least $\frac{c^2}{40}w^3$ on $J$ (section 3.6). Each block has at most two such bins. So the number of bad blocks is at most
$$\frac{2T|O|}{\varsigma_2M}+\frac{C\,nL_f(H)}{c^2\varsigma_2^3M^3}.$$

*Sum.* The outer steps of the other blocks contribute at most $C\eta_1\mathrm{hi}a^{-1}(\varsigma_2+M^{-1})T$. Bad blocks contribute at most $C\eta_1\mathrm{hi}a^{-1}(\varsigma_2+|O|\varsigma_2^{-1}+(c^2\varsigma_2^3M^2)^{-1})T$. The inner errors (5.2) contribute, for fixed $M,\varsigma_2$ and $n\to\infty$, then $k\to\infty$, a sum with mean $o(T)$: the mean of $\mu$ tends to zero by `window_pairs`, and $\mathcal E$ is bounded. Choose $\varsigma_2$, then $\varsigma$ (so that $|O|\le32\varsigma/c\le\varsigma_2^2$), then $M$, then $\varepsilon$ and the merging parameter, then $k$. $\square$

**Lemma 17 (limit).** Let $\Gamma\subset[0,1]$ be the union of the blocks in $\mathcal J$. For fixed $M,k,\eta$
$$
\frac1T\sum_{J\in\mathcal J}\frac{V_J^\eta-V_J}\eta\longrightarrow\int_Gd_\eta(|f'|,f)\,dx\quad\text{in }L^2,
$$
where $d_\eta(a_1,b)=\mathbb EA^+_\eta/M$ for $\eta>0$ and $\mathbb EA^-_{|\eta|}/M$ for $\eta<0$, in the model with slope $a_1$, density $b$, length $M$ and mesh $1/k$.

*Proof.* The summands $A_J$ lie in $[0,\mathrm{hi}'M/a]$. By `step_integral` the first moment of the left side is an integral over $x$ of the mean of $A_{J(x)}$, and its second moment is a double integral of $\mathbb EA_{J(x)}A_{J(y)}$. By dominated convergence it is enough to find the limits for almost every $x$ and almost every pair $(x,y)$. For one point the proof is that of `block_limit`: $A_J$ is a bounded function of the vector `cellVec`, up to deterministic terms that converge, and it is continuous by `opt_lip`. The argument of $\rho_a$ converges to the argument in the model. If $f'(x)<0$ change the sign of the path. For two points $x\ne y$ the blocks are different for large $n$. The vector of the $2m$ normalized counts converges to a vector of independent normal variables. Its characteristic function is that of a sum of $n$ functions of single observations, and `charFun_row` applies to it. The variance is computed as in `cellLin_var_tendsto`. The cells of the two blocks are disjoint, and the mixed terms are of order $1/N$. So the limit of $\mathbb EA_{J(x)}A_{J(y)}$ is the product of the limits. $\square$

**Proposition.** For every fixed $a$
$$
\sup\Bigl\{\Bigl|\frac1T\int_{TF(G)}\rho_a(Y/T)\,dt-\lambda_a(G)\Bigr|:\ H\text{ has excess }\le e_n\Bigr\}\to0\text{ in probability if }e_n\to0,
$$
$$\lambda_a(G)=\int_G(f|f'|)^{1/3}\,\omega\Bigl(a\,\bigl(|f'|/f^2\bigr)^{1/3}\Bigr)dx .$$

*Proof.* Lemma 16 and $nL_f(H)\le nL_f^*+e_nT$ give for $\eta>0$
$$
\Phi_{\mathcal J}(H)\ge\sum_{\mathcal J}\frac{V_J^\eta-V_J}\eta-\frac{\mathcal R+2e_nT}\eta-\frac{\eta_1}{\eta}\mathrm{Err}',\qquad \mathcal R=(1+3\varepsilon)nL_f^*-\sum_JV_J+\mathrm{Err}\ge0 .
$$
By `sharp_oracle_risk`, `average_limit` and `mesh_ge`, $\mathbb E\mathcal R\le(C\varepsilon+2\varsigma_1)T$ for large $n$. The same with $-\eta$ gives the upper bound for $\Phi_{\mathcal J}(H)$ with $V_J-V_J^{-\eta}$.

Fix $\vartheta$. For almost every $x\in G$ the function $f$ is positive, and where $f'(x)\ne0$ Lemmas 13 and 15 give a number $\eta(x)>0$ such that $d_{\pm\eta}(|f'|,f)$ is within $\vartheta$ of the integrand of $\lambda_a$ for all $\eta\le\eta(x)$ and all $M\ge M_0(x,\eta)$, $k\ge k_0(x,\eta)$. (For $\eta<\eta(x)$ use that $A^+_\eta$ decreases and $A_\eta^-$ increases with $\eta$, by concavity.) The set $G\cap\{f'=0\}$ has measure at most $\varsigma/c$. All functions are at most $\mathrm{hi}/a$. Choose $\eta$ so small that $\eta(x)<\eta$ on a set of small measure only. Then $M_0$ and $k_0$ are bounded off another small set. Now take $\eta_1=\eta$ in Lemma 16 and choose $\varsigma_1$ and $\varepsilon$ so small that $\varsigma_1/\eta$ and $\varepsilon/\eta$ are small. This needs a small $\varsigma$, that is, a finer choice of the intervals $I_i$. The region $G$ then depends on $\varsigma$. This is harmless: two choices of $G$ with the same $K$ and $c$ differ by a set of measure at most $C\varsigma/c$ plus $\{|\,|f'|-c|\le\varsigma^{1/2}\}$, and the integrands are bounded. For fixed $G$ one may also refine the intervals $I_i$ inside $G$. $\square$

*Remark on the choice of $G$.* To avoid the last point in Lean, fix $K$, $c$ and a finite union $G$ first, and call a refinement of $G$ into intervals $I_i$ with numbers $|a_i|\ge c/2$ and $\sum\int|f'-a_i|\le\varsigma$ an *atlas*. A refinement with small $\varsigma$ exists after removing from $G$ a finite union of intervals of measure at most $C\varsigma/c$. Lemma 16 is then used with $\mathcal J$ the blocks inside the atlas. The removed part has at most $C\varsigma T/(ac)$ of tube mass.

**Corollary (flat parts).** The Proposition holds with $G$ replaced by any interval $[l,r]$ on which $f>0$.

*Proof.* Take $K=[l,r]$. The integrand of $\lambda_a$ is at most $f/a$ and is zero where $f'=0$. So its integral over $\mathcal F$ tends to zero as $c,\varsigma\to0$ with $a$ fixed, by dominated convergence. The tube mass on $\mathcal F$ is at most $\varepsilon T$ up to a random variable of small mean. This is the second half of the proof of Lemma 4, with the tube version of Lemma 2. No bound for $\omega$ near zero is used. $\square$

**Lemma 18 (the constant).** The limit $\kappa=\lim_{a\to0}\omega(a)$ exists and is positive and finite. $\omega$ is bounded.

*Proof.* Let $f_0(x)=1/(\alpha+x)$ on $[0,1]$ with $\alpha=1/(e-1)$. This is a density in $H^1[0,1]$ with $|f_0'|=f_0^2$. So $\lambda_a([0,1])=\omega(a)\int f_0=\omega(a)$ and $G=K=[0,1]$. Let $H_n$ be any choice with excess tending to zero. By the Proposition and Lemma 6, for every $\delta$ there is $a_0$ such that for each $a\le a_0$, with probability at least $\frac34$ for large $n$, $|S(H_n)/T^2-\omega(a)|\le\delta$. If $a,a'\le a_0$ then both events hold together with positive probability. So $|\omega(a)-\omega(a')|\le2\delta$. The limit exists and is finite. For $a\ge a_0$, $\omega(a)\le1/a_0$. So $\omega$ is bounded. By the same comparison $S(H_n)/T^2\to\kappa$ in probability. By Lemma 10 for $f_0$, $\kappa\ge c_{f_0}>0$. $\square$

**Lemma 19 (crossings).** If $e_n\to0$, then $\sup|S(H)/T^2-\kappa\int(f|f'|)^{1/3}|\to0$ in probability, over $H$ of excess at most $e_n$.

*Proof.* Let $\varepsilon>0$. Choose $\theta,c,\varsigma$ such that $S(\mathcal Z)+S(\mathcal F)\le\varepsilon T^2$ with high probability (Lemma 4) and $\kappa\int_{G^c}(f|f'|)^{1/3}\le\varepsilon$. By Lemma 6 and the Proposition $S(G)/T^2$ is within $2\varepsilon$ of $\lambda_a(G)$ for small $a$. As $a\to0$, $\lambda_a(G)\to\kappa\int_G(f|f'|)^{1/3}$ by dominated convergence, since $\omega$ is bounded and $|f'|/f^2$ is finite. $\square$

**Proof of Theorem B.** $m\le m(B')=S$ by Lemma 1. $m\ge S-\varepsilon T^2$ by Lemma 8. Use Lemma 19. $\square$

**Proof of Theorem C.** Let $\mathcal S$ be the supremum of $S/T^2$ over all near fits, and $I=\int(f|f'|)^{1/3}$. `Dens.majorant`, applied to $B'$, and the loss bound for near fits give
$$S\le V+24T\,nL_f(H),\qquad nL_f(H)\le2nL_f^*+8n\cdot\mathrm{pilotErr}.$$
The last term divided by $T$ tends to zero in mean (`pilotErr_lim`). $nL_f^*/T$ is at most the loss of about $T$ equal bins divided by $T$, which has bounded second moments. $V/T^2$ has bounded second moments by the next remark. So $\mathcal S$ is uniformly integrable. The positive part of $\mathcal S-\kappa I$ tends to zero in probability by Lemma 19, hence in mean. The positive part of $\kappa I-m/T^2$ is at most $\kappa I$ and tends to zero in probability, uniformly over near fits, by Theorem B. $\square$

*Remark on the majorant.* `Dens.majorant` gives $\mathbb EV\le CT^2$. **This does not give uniform integrability.** But $V$ is a sum of cell terms $\mathrm{share}(K)$, where $K$ enters with power at most four and has a bounded fourth moment only. The envelope `tube_envelope` has all moments, and `iid_transfer` preserves them. With a bounded eighth moment of $K$ the second moment of $V/T^2$ is bounded by Minkowski's inequality. So the package needs the fourth moments in `fixed_sample_envelope` replaced by eighth moments. The proof is the same.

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
                                            crossings (19) -> THEOREM B, C
```

## 7. What exists and what is new

**BorelCounts.**

| File | Status for general $f$ and a pilot |
|---|---|
| `Renewal`, `FirstReturn`, `Gaps`, `ReturnDeviation` | No density in them. Use as they are. |
| `BlockCompare`, `BlockRanks` | No density. Replace $[0,n]$ by a subinterval and weaken `contact` to times without an observation. Easy. |
| `GoodEvent`, `good_sample` | About times. Transfer by `recode_law`, `recode_times`. Easy. |
| `TubeTime`, `near_time_majorant` | About times and arbitrary curves. Transfer the same way. Easy. |
| `SampleCharge`: `moves_card`, `quiet_near`, `holds_card` | The proofs use only the curve. Restate for a curve on a subinterval. Moderate. |
| `MarkedCurve` | Specific to the linear density. Replaced by a new construction for $B'$ on an interval where $f>0$. Moderate. |
| `Contact`, `Closure`, `Marked`, `Enumerate` (marks) | **Not needed.** Completion replaces forced contact, and there are no limiting minimizers. |
| `sizeCount`, `sum_sizeCount`, `sum_abs_le` | General already. |

`BorelCounts.Closure` and `H1Counts.Local` both declare `OracleCount.Near`. Do not import both. The new files need only `Enumerate`, `Renewal`, `BlockRanks`, `GoodEvent` and `TubeTime`.

**H1Counts and LineUpper.** Used: `Weighted` (split its last theorem before the coarse step), `ConstTest`, `Exceptional` (pattern of step 2 in Lemma 5), `Split` (`bin_gain`, `chord_slope` hold for any continuous integral function, so also for the pilot), `Localize.exists_calm`, `Major`, `Tree`, `Bound`, `Setup`, `NearOn.block`.

**SharpRisk.** Used: the final theorem, `block_compare` (its induction must be repeated with one more term), `average_limit` for a subset of blocks, `charFun_row`, `opt_lip`, `Model`, `Constant`.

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

Difficulty is relative: 1 is routine, 3 is like a typical file of H1Counts, 5 is as hard as the block comparison and the constant of SharpRisk together.

| | Content | Needs | Difficulty |
|---|---|---|---|
| W1 | Lemma 1 and the change of $D_k$ | nothing | 2 |
| W2 | Lemma 2 and its corollary, eighth moments of the envelope | nothing | 3 |
| W3 | Lemma 3, Lemma 4: local majorant, loss on regions, choice of regions | W2 | 3 |
| W4 | Lemma 5 | nothing | 4 |
| W5 | Lemma 6 | W2, W4 | 3 |
| W6 | Lemmas 7 and 8 | W1, W3, W5 | 3 |
| W7 | Lemma 9: local `FitData`, Borel law for $B'$ | W1, W3 | 3 |
| W8 | Lemma 10 | nothing | 3 |
| W9 | Theorem A | W6, W7, W8 | 1 |
| W10 | Lemmas 11 and 12, facts (L1), (L2) | nothing | 3 |
| W11 | Lemma 13 | statements of W10 | 5 |
| W12 | Lemmas 14 and 15 | statement of W11 | 2 |
| W13 | Lemma 16 | nothing | 4 |
| W14 | Lemma 17 | nothing | 3 |
| W15 | Proposition, Lemmas 18 and 19, Theorems B and C | all | 3 |

W1, W2, W4, W8, W10, W13 and W14 can start at once. W11 splits into two parts that do not depend on each other: step 1 (the shift argument, with expectations) and step 3 (deterministic).

## 10. Lean statements

Extract the block and check it from the repository root with

```sh
awk '/^```lean$/ {p=1; next} /^```$/ {p=0} p' oracle/notes/sharp-count-lean.md | lake env lean --stdin
```

```lean
import SharpRisk
import BorelCounts.Enumerate
import BorelCounts.Renewal

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {n : ℕ} {f : ℝ → ℝ}

/-! ### Definitions -/

/-- Events of probability tending to one, for samples from f. -/
def WHP (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
    (sampleLaw f n).real Eᶜ ≤ δ ∧ ∀ X ∈ E, P n X

/-- Empirical count before x minus fitted count. -/
def gap (X : Fin n → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  n * (leftCDF X x - ∫ z in (0:ℝ)..x, histogram X B z)

/-- The up-crossings with observation in I. -/
def ups (X : Fin n → ℝ) (B : Bins) (I : Set ℝ) : ℕ :=
  Set.ncard {i : Fin n | X i ∈ I ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0}

/-- The histogram has excess loss at most e in units of n^{-2/3}. -/
def Excess (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (e : ℝ) : Prop :=
  FreePartition B ∧ (n:ℝ) * histLoss f X B ≤ n * oracleLoss f X + e * (n:ℝ)^(1/3:ℝ)

/-- The triangular kernel of width a. -/
def tri (a x : ℝ) : ℝ := max 0 (1 - |x| / a) / a

/-- Condition (P'). -/
def CloseP (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  (∀ n X, MemLp (g n X) 2 unitVol) ∧ ∀ ε : ℝ, 0 < ε →
    WHP f fun n X => (n:ℝ)^(1/3:ℝ) * √(sqDist (g n X) f) ≤ ε

/-! ### Theorem A -/

/-- Lemma 1. -/
theorem exists_completion {X : Fin n → ℝ} {B : Bins} (hB : FreePartition B)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X) :
    ∃ C, FreePartition C ∧ (∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) ∧
      occupied X C = ups X B univ ∧ occupied X B ≤ occupied X C ∧
      ∀ k : ℕ, 1 ≤ k → |(sizeCount X B k : ℝ) - sizeCount X C k| ≤
        2 * ((occupied X C : ℝ) - occupied X B) := by sorry

/-- Lemma 2, for up-crossings. The window has probability b/T. -/
theorem window_ups : ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T →
    (n:ℝ) = T^3 → ∀ s b A : ℝ, 0 ≤ s → 1/T^2 ≤ b → b ≤ T/2 → s + b ≤ T → 1 ≤ A →
    ∃ Q V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Q X ∧ 0 ≤ V X) ∧
      Integrable (fun X => Q X ^ 4) (iidLaw (densLaw f) n) ∧
      (∫ X, Q X ^ 4 ∂iidLaw (densLaw f) n) ≤ C ∧ Integrable V (iidLaw (densLaw f) n) ∧
      (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → ∀ E : ℝ,
        HasEnergyOn (timeCurve f X B T) (s/T) ((s+b)/T) E →
        (ups X B {x | T * prim f x ∈ Ioc s (s+b)} : ℝ) ≤
          T * √b * ((if E ≤ 1 then Q X else C * A * E) + V X / A^2) := by sorry

/-- Lemma 3. -/
theorem region_loss (h : H1Density f) {Z : Set ℝ} (hZ : ∃ s : Finset (ℝ × ℝ),
      Z = ⋃ p ∈ s, Icc p.1 p.2) (hZ' : Z ⊆ Icc 0 1) {ς : ℝ} (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (sampleLaw f n) ∧
      (∫ X, R X ∂sampleLaw f n) ≤
        (n:ℝ)^(1/3:ℝ) * (sharpC * (∫ x in Z, (f x * |deriv f x|)^(2/3:ℝ)) + ς) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B e, Excess f X B e →
        (n:ℝ) * (∫ x in Z, (histogram X B x - f x)^2) ≤ R X + e * (n:ℝ)^(1/3:ℝ) := by sorry

/-- Up-crossings of a curve on the unit window, before rescaling. -/
def unitUps (ε β : ℝ) (τ : Finset ℝ) (u : ℝ → ℝ) (D : Set ℝ) : ℕ :=
  Set.ncard {t | t ∈ τ ∧ t ∈ D ∧ preState ε τ t - u t ∈ Ioc (-ε) 0 ∧
    (β = 0 ∨ (preState ε τ t - u t < -β*ε ∧ β*ε < preState ε τ t + ε - u t))}

universe w

/-- Lemma 5(1): up-crossings are tube mass, for all curves of energy one at once. -/
theorem unit_tube {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) : ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
      {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧ ∀ ω ∈ G, ∀ u, HasEnergyOn u 0 1 1 →
      |ε * unitUps ε 0 (τ ω) u univ -
        ∫ s in (0:ℝ)..1, tri a (preState ε (τ ω) s - u s)| ≤ δ := by sorry

/-- Lemma 5(2): few up-crossings are not robust. -/
theorem unit_robust {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) : ∃ β₀ ε₀ : ℝ, 0 < β₀ ∧ 0 < ε₀ ∧
    ∀ β : ℝ, 0 < β → β ≤ β₀ →
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
      {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧ ∀ ω ∈ G, ∀ u, HasEnergyOn u 0 1 1 →
      ε * ((unitUps ε 0 (τ ω) u univ : ℝ) - unitUps ε β (τ ω) u univ) ≤ δ := by sorry

/-- Lemma 5(3): few up-crossings in a small deterministic set. -/
theorem unit_small {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) : ∃ δ₀ ε₀ : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
      {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∀ D : Set ℝ, MeasurableSet D → Weight (ind D) → volume.real (D ∩ Ico 0 1) ≤ δ₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧ ∀ ω ∈ G, ∀ u, HasEnergyOn u 0 1 1 →
      ε * (unitUps ε 0 (τ ω) u D : ℝ) ≤ δ := by sorry

/-- Lemma 7, for the oracle or a pilot g with derivative g'. The contact is at x. -/
theorem contact_gain {c M β : ℝ} (hc : 0 < c) (hM : 0 < M) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (g g' : ℝ → ℝ) (a l x r h : ℝ),
      Continuous g → (∀ s t, IntervalIntegrable g' volume s t) →
      (∀ s t, g t - g s = ∫ z in s..t, g' z) →
      c ≤ |a| → (∫ z in l..r, |g' z - a|) ≤ |a|/4 * (r-l) → l < x → x < r →
      0 < h → h ≤ M → sampleMass X l x = h*(x-l) → sampleMass X x r = h*(r-x) →
      (0 < a → ∀ i, X i ∉ Ico x (x + β/(n*h))) →
      (a < 0 → ∀ i, X i ∉ Ico (x - β/(n*h)) x) →
      ∃ y ∈ Ioo l r, c₁ / (n:ℝ)^3 ≤
        binLossOf g X l r - binLossOf g X l y - binLossOf g X y r := by sorry

/-- Lemma 8. -/
theorem deficit (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : CloseP f g)
    (hs : SlopeClose f g) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear (g n X) X B (τ n) →
      (ups X B univ : ℝ) ≤ occupied X B + ε * (n:ℝ)^(2/3:ℝ) := by sorry

/-- Lemma 9. Here C is the completed partition of B. -/
theorem completed_borel (h : H1Density f) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B C, Excess f X B 1 → FreePartition C →
      (∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) → occupied X C = ups X B univ →
      |(sizeCount X C k : ℝ) - borelMass k * occupied X C| ≤ ε * (n:ℝ)^(2/3:ℝ) := by sorry

/-- Lemma 10. -/
theorem ups_lower (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ WHP f fun n X => ∀ B, Excess f X B c →
      c * (n:ℝ)^(2/3:ℝ) ≤ ups X B univ := by sorry

/-- **Theorem A.** -/
theorem contents_law (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : CloseP f g) (hs : SlopeClose f g)
    {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear (g n X) X B (τ n) → 0 < occupied X B ∧
      Summable (fun k : ℕ => |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)|) ∧
      ∑' k : ℕ, |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)| ≤ ε := by sorry

/-! ### The Gaussian mesh model -/

/-- Tube mass of the step i → j, for slope a₁, density b, cell width δ and tube width a. -/
def tubeStep (a a₁ b δ : ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  b * δ * ∑ l ∈ Finset.Ico i j, tri a
    (√(b*δ) * ((∑ p ∈ Finset.Ico i l, g p) -
        ((l:ℝ)-i)/((j:ℝ)-i) * ∑ p ∈ Finset.Ico i j, g p) -
      a₁/2 * (((l:ℝ)-i)*δ) * (((j:ℝ)-l)*δ))

/-- Expected optimum of the cost plus η times the tube mass. -/
def tiltRisk (a a₁ b δ η : ℝ) (m : ℕ) : ℝ :=
  ∫ g, opt (fun i j => modelCost a₁ b δ g i j + η * tubeStep a a₁ b δ g i j) m ∂gaussLaw

/-- **Lemma 13, rigidity.** -/
theorem rigidity {a ϑ : ℝ} (ha : 0 < a) (hϑ : 0 < ϑ) : ∃ η L δ₀ : ℝ, 0 < η ∧ 0 < L ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      2 * modelRisk 1 1 δ m - tiltRisk a 1 1 δ η m - tiltRisk a 1 1 δ (-η) m ≤
        ϑ * η * (m*δ) := by sorry

/-- Lemma 14. -/
theorem exists_tubeDensity {a : ℝ} (ha : 0 < a) : ∃ ω : ℝ, 0 ≤ ω ∧ ω ≤ 1/a ∧
    ∀ ϑ : ℝ, 0 < ϑ → ∃ η L δ₀ : ℝ, 0 < η ∧ 0 < L ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      |(tiltRisk a 1 1 δ η m - modelRisk 1 1 δ m) / η - ω * (m*δ)| ≤ ϑ * (m*δ) ∧
      |(modelRisk 1 1 δ m - tiltRisk a 1 1 δ (-η) m) / η - ω * (m*δ)| ≤ ϑ * (m*δ) := by sorry

/-- The tube density of the unit model. -/
def tubeDensity (a : ℝ) : ℝ := if ha : 0 < a then (exists_tubeDensity ha).choose else 0

/-- Lemma 15. -/
theorem tiltRisk_scale {a a₁ b t : ℝ} (hb : 0 < b) (ht : 0 < t) (h1 : b*t^3 = a₁^2) (ha₁ : 0 < a₁)
    (δ η : ℝ) (m : ℕ) : tiltRisk a a₁ b δ η m =
      b * tiltRisk (a * (t^2/a₁)) 1 1 (t*δ) (η * (t/a₁)) m := by sorry

/-! ### Theorem B -/

/-- Tube mass of the cells i, …, j-1 of block J taken as one bin. -/
def blockTube (a : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J i j : ℕ) : ℝ :=
  ∑ l ∈ Finset.Ico i j, (n:ℝ)^(1/3:ℝ) * (prim f (node N m J (l+1)) - prim f (node N m J l)) *
    tri a ((n:ℝ)^(2/3:ℝ) * (sampleMass X (node N m J i) (node N m J l) -
      (node N m J l - node N m J i) * sampleHeight X (node N m J i) (node N m J j)))

def tiltOpt (a η : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J : ℕ) : ℝ :=
  opt (fun i j => blockCost f X N m J i j + η * blockTube a f X N m J i j) m

/-- Tube mass of a histogram on an interval. -/
def histTube (a : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (l r : ℝ) : ℝ :=
  ∫ x in l..r, tri a (gap X B x / (n:ℝ)^(1/3:ℝ)) * ((n:ℝ)^(1/3:ℝ) * f x)

/-- One inner step in the proof of Lemma 16. Knots s < s' of B are neighbours, and μ bounds the
count error between points at distance at most one cell. -/
theorem inner_step : ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ a hi μ E s s' : ℝ,
    0 < a → (∀ x, f x ≤ hi) → ∀ {n : ℕ} (_ : 0 < n) (X : Fin n → ℝ) (B : Bins),
      FreePartition B → ∀ N M k J i j : ℕ, 0 < N → 0 < M → 0 < k → J < N → i < j → j ≤ M*k →
      (n:ℝ)^(1/3:ℝ) ≤ N*M → (N:ℝ)*M ≤ 2*(n:ℝ)^(1/3:ℝ) → (s,s') ∈ B →
      s ∈ Ico (node N (M*k) J i) (node N (M*k) J (i+1)) →
      s' ∈ Ico (node N (M*k) J j) (node N (M*k) J (j+1)) → 0 ≤ E →
      (n * ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, (histogram X B x - f x)^2) ≤ E →
      blockCost f X N (M*k) J i j ≤ E → (n:ℝ)^(-(1/3):ℝ) ≤ μ →
      (∀ x ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), ∀ y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), x ≤ y →
        y - x ≤ 1/((N:ℝ)*(M*k:ℕ)) → (n:ℝ)^(2/3:ℝ) * |massErr f X x y| ≤ μ) →
      |blockTube a f X N (M*k) J i j -
        histTube a f X B (node N (M*k) J i) (node N (M*k) J j)| ≤
          C * hi / a^2 * (μ + √(E/k)) * (((j:ℝ)-i)/k) := by sorry

/-- The Proposition and its corollary, on an interval where f > 0. -/
theorem tube_limit (h : H1Density f) {a : ℝ} (ha : 0 < a) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) (hp : ∀ x ∈ Icc l r, 0 < f x) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ e : ℝ, 0 < e ∧ WHP f fun n X => ∀ B, Excess f X B e →
      |histTube a f X B l r / (n:ℝ)^(1/3:ℝ) - ∫ x in l..r, (f x * |deriv f x|)^(1/3:ℝ) *
        tubeDensity (a * (|deriv f x| / f x^2)^(1/3:ℝ))| ≤ ϑ := by sorry

/-- Lemma 18. -/
theorem exists_kappa : ∃ κ : ℝ, 0 < κ ∧ Tendsto tubeDensity (𝓝[>] 0) (𝓝 κ) := by sorry

/-- The universal constant of the count. -/
def countC : ℝ := exists_kappa.choose

/-- Lemma 19. -/
theorem ups_limit (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℝ, 0 < e ∧
    WHP f fun n X => ∀ B, Excess f X B e →
      |(ups X B univ : ℝ) / (n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε := by sorry

/-- **Theorem B.** -/
theorem sharp_count (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : CloseP f g)
    (hs : SlopeClose f g) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear (g n X) X B (τ n) →
      |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε := by sorry

/-- **Theorem C.** -/
theorem sharp_count_mean (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hg : PilotRisk f g) (hs : SlopeClose f g) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ᶠ n in atTop, Integrable (R n) (sampleLaw f n)) ∧
      Tendsto (fun n => ∫ X, R n X ∂sampleLaw f n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B, PilotNear (g n X) X B (τ n) →
        |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) -
          countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ R n X := by sorry

end OracleCount.SharpCount
```
