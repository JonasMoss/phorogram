# Referee report on phi-law-finite.md

Read: [phi-law-finite.md](../notes/phi-law-finite.md) completely (commit 8b44185), [mesh-upper.md](../notes/wip/mesh-upper.md) completely, and in Lean `SharpCount/Pinning`, parts of `SharpCount/Pins`, `ShiftCost`, `Shift`, `Chains`, `Block`, and the statements in `ScoreWeight/Main`. I looked for errors and rederived the steps by hand. Small programs tested some inequalities (section 7). I built nothing in Lean.

## 1. Verdict

**I found no error that breaks the proof, and no circle in the constants.** Theorem H follows by this route after repairs. But four statements are false as written (E1 to E4), and one of them carries weight:

**E1.** Lemma 11 and Step 2 of section 8 add the pins $P,Q$ to an arbitrary partition "at a cost of at most $6\gamma$ each". This is false. A knot next to the pin makes the cost of order 1. `pin_cut` does not say this, and its proof does something else: it replaces the bins around the pin. With the replaced partition both proofs work. The definitions of $z_B$ and of *tied* must change, and these enter $\mathcal H_c$ in section 9.

All repairs are short. The estimate of 13000 to 20000 lines is not affected much. The constants are so many that I would not start P11 before the statements of section 9 are fixed as in section 5 below.

| Part | Verdict | Remark |
|---|---|---|
| Lemma 1, (2.1) | **Correct** | The least $x$ with $\frac34\le\frac{x^2}4+x$ is above $\frac12$. Tested |
| Lemma 2 | **Correct** | See 2.5 |
| Lemma 2a | **Correct** | |
| Section 3 | **Correct** | See 2.5 |
| Lemma 6, (4.1), odd starts, other parities | **Correct** | Rederived |
| (4.2), (4.3), (4.3') | **Correct** | |
| (4.4) | **Correct**, one step of the proof is false | E3 |
| Lemma 7 | **False as stated**, repaired | E2 |
| (5.1), (5.2) | **Correct** | |
| (5.3) | **Correct**, one claim in the proof is false | E5 |
| (6.1) | **Correct** | |
| Lemma B | **Correct** | See 2.3 |
| Lemma 8 (a), (b), (c) | **Correct** | See 2.3 |
| Lemma 9 | **Correct** after E4 and small repairs | See 2.2 |
| Corollary 10 | **Correct** | One far slope is not bounded by $Y$ (E11) |
| Section 8, Steps 1 and 3 | **Correct** | |
| Step 2, Lemma 11 | **False as written**, repaired | E1, E6 |
| 9.1 to 9.3, 9.11 | **Correct** | E11 for one case |
| 9.4, (9.2), (9.3) | **Correct** after E1, E7 | |
| 9.5 | **Correct** | The term $n=0$ is missing in (d) (E2) |
| 9.6 | **Correct** | E8 |
| 9.7 to 9.10 | **Correct** | |
| 9.12 | **No circle** | One condition is too weak (E9) |

## 2. The points that were asked

### 2.1 Packing (9.6) and the order of the constants (9.12)

**(a) Separation.** Correct. Let $c,c'$ be firm and too close. The best coarse chain with its knot in $c'$ has no knot in $c$. So it is in $\mathcal A_c$, and it is allowed for $S\setminus c$ and $S\cup c$. Only the tax of its own knot was left out, at most $8\sqrt{e\delta}\,Y$. Firm means a gain of at least $2\cdot\frac{3\sigma}8\cdot\frac{4C_1}\sigma\sqrt\delta=3C_1\sqrt\delta$, up to $KN\delta$. So $C_1=8\sqrt eY+1$ is enough. The hypothesis "calm inside" is missing. Without it (9.3) and the derivative of $\Psi$ are not available.

**(b) Packing.** Correct. If $c_2$ lies in the middle of a bin of $\pi_{c_1}$, then $\pi_{c_1}$ is a chain in $\mathcal A_{c_2}$ with the same slope on both sides, and (9.2) gives $|\kappa_{c_2}|\le2\sigma'$. This is a contradiction. The factor $\frac{10}3$ is right. The bound has no $\frac1\theta$, because the packing is for all firm windows of one $S$, not only for those with $c\notin S$.

**Is there a circle?** No. I followed each constant.

* $\theta_0$ depends on $K_e$ and on the first set $\zeta_1,Y_1,\rho^{(1)},\sigma^{(1)}$. None of these sees $\theta_0$.
* The tax gives $5\sqrt e$ without $\frac1{\theta_0}$. The knots of $P(S\setminus c)$ over the firm windows are packed directly. The taxes over the other windows are $K_1/\sqrt N$ and may carry $\frac1{\theta_0}$.
* $T$ is absolute, since (4.4) is uniform for $|x|\le n$ and is multiplied by $\mathcal K\le4\ell$.
* $\rho$ and $\sigma$ depend on $\theta_0$ and $T$. This is allowed.
* $K_1$ depends on $e,Y,\rho,\sigma$ and not on $A$ or $N$. This is the delicate point. It holds, since a live window has the slack $K_1\sqrt\delta$: the chain with its knot at the maximum beats every chain in $\mathcal A_c$, so moving the knot to a coarse point outside $c$ does not help. $\mathcal H_c$ depends on $A$, but this only makes $\mathcal H_c$ larger, and the bound in 9.5(d) does not use it.
* The insides that are not calm: the second moment of $D$ in (4.4) has no $\log N$. So $A$ can be chosen before $N$. A bound by the largest step in the window would give $\sqrt{\log N}$ and a circle. The note uses the right one. This should be said there.
* $\Lambda$, $\gamma$, $l$ enter only $z_0$ and the density of the ties, and $\delta$ comes after them.

### 2.2 Section 7

**(7.1), (7.2) with changing flags.** Correct. The flags depend on $\theta$ only at points of $T$ and at the two points after each part of $T$. For $\theta\in\Gamma$ the chain has no knot there, because its outer bins are longer than $\rho$ and $J_0$ is at most $\frac\rho6+\frac\rho{24}$ away from the ends of the support. So (7.2) is exact for $v$, with all taxes. In $v^\circ$ the taxes of the two points after $T$ must be left out too. The second derivative is $\frac{32}\rho$, so $K_\rho=\frac{16}\rho$.

**(7.3).** Correct. The raised path meets the old chord at $x_\pm$. The squares do not rise at all: the old cluster costs at least $\frac{\Delta^2}d$. The cubes fall by $c\rho^2(x_-+x_+)$.

**(7.4).** The constant is wrong (E4). The argument is right.

**(7.5).** Correct. Both families are nested for $B\equiv1$ mod $3$. A point cannot be in the last sixth of its cell in both grids. Whether a cell contains a gap depends only on the cell. This is what the product needs.

**(7.6).** Correct for $\rho'\le\frac\rho{24}$ (E10). The three factors (start, fall in short time, stay) are multiplied by the strong Markov property. $\mathbb E\varepsilon^2\le Kd_0$ cancels the number $\frac\rho{24d_0}$ of cells.

**The scan in (7.7).** Correct. If $L_k$ holds and $k$ is not one of the $\kappa_i$, then $k\in(\kappa_i,\varsigma_i)$, because $L$ fails for all points of $[\varsigma_i,\kappa_{i+1})$. $R_k$ and $L_k$ give $S_{\varsigma_i}\ge S_{\kappa_i}-2a$, a contradiction. $\kappa_i$ is a stopping time and $L_{\kappa_i}$ is in the past, so the future is a free walk. This was the trap, and it is avoided. The count of $N'$ is right, and so is (7.8).

### 2.3 Lemma B and the count in 8(c)

**Lemma B.** Correct. Before a crossing the distance to the old barrier is at most $2\sigma_k+|x_k|$, and after it the distance to the new one also. So the weight is $K(1+y)k^{-3/2}\mathbb E[(1+2\sigma_k+|g|)^3;|g|\ge\beta_k]$. $\sigma_k$ may be as large as $\sqrt J$, but $\sigma_k\le\alpha'+\frac Y{c_0}\beta_k$, and the Gaussian tail wins. The recursion for $U$ is not circular, since $U\le\sqrt J$ is finite. The shifts of the time must be included in $U$, as the note says.

The second claim needs $a\ge\sigma_J$. This is not decoration: for $\mu\sqrt J=1$ and fixed $a$ the quantity $J^{3/2}\mathbb P(\mathfrak B_J,|X_J|\le a)/a^2$ grew by a factor 2 each time $J$ was multiplied by 4. In 8(c) $a\ge\sigma_j$ holds.

**The count.** Correct. For $\sqrt\delta j\le1$ the sum is $\frac K{d_1}\delta^{1/4}$. For $D\ge\sqrt\delta$ a sum over single $j$ would give much too much. The cells of $a^2$ steps for the next knot remove a factor $a^2$, and $\frac D{\delta a^2}\cdot a^3(\frac\delta D)^{3/2}=\sqrt D$. The path in the cell is independent of the two other parts. For $n$ in a dyadic range take the least $\nu$ of the range. Inside the cell nothing is asked of the path, so the band condition is only used before and after it. The choice $\rho_2\le c\tau^2/Y$ makes the forbidden band wide enough.

### 2.4 Lemma 11 and the pins

* `slope_compare` holds for two arbitrary partitions that contain $p$ and $q$. `local_excess` too.
* `second_mean` allows random ends, if they do not change under the shift. `pick_shift` gives this.
* `pin_cut` is a statement on the *least* cost: $\text{best}(s,c)+\text{best}(c,m)\le\text{best}(s,m)+6\gamma$. Its proof takes any partition $\pi$, but it replaces $\pi$ between $p=\text{lo}(c-G)$ and $q=\text{hi}(c+G-1)$ by new bins. It does not insert $c$ into $\pi$.
* So the use in the note is wrong as written (E1), and the repair is available.

### 2.5 Section 3 and Lemma 2

**Section 3.** Correct. $\sqrt r(\varphi(r)-C)=\sum_j2^{-j/2}D(2^jr)$ converges uniformly, since $D$ is bounded. For $\epsilon$ first fix $e$, then $R$. In $|D(r)-D(r')|\le2\epsilon+K\sup|\beta-\beta'|$ both chains have the same $e$. Pairs with a rational ratio are dense, and $D$ is continuous. $\ell$ must be a multiple of both meshes.

**Lemma 2 against Proposition 7.** Correct. I checked each row.

* The new flag needs $j\ge k+R+2$ and $|Z_{k-2}|\le6$. The window has $R\ge16$, so the cell $k-2$ is in it. The change in the flags stops at $k+R+1<M$.
* The comparison gives $1+\frac{3H}{\sqrt e}+\frac{4H^2}e\le\frac8e(1+H^2)$ for $e\le1$.
* The level $2^{L/2}$ in place of $2^L$ costs a larger constant only, since $e^{-2^L/2}$ is smaller than every power of $\delta\ge2^{-16(L+1)}$.
* $16^{6m}\sqrt{p_m}$ is summable, also with $p_m\le K2^{-64(m-1)}$.
* The site costs cancel, since they do not depend on the path.

So $K_e=\frac Ke$, and it does not depend on $S$.

## 3. Errors with counterexamples and repairs

**E1 (section 8 Step 2, Lemma 11).** *Counterexample.* Let $W=0$ except $W=\sqrt\delta$ at the point $P+\delta$. Then $P$ is flat for every $\gamma\ge\sqrt\delta$. Let a bin of $\pi$ be $[P-1,P+\delta]$. Before the insertion of $P$ the square term is about $\delta$. After it the bin $[P,P+\delta]$ has the square term $\frac{\delta}{\delta}=1$. The cost rises by almost $1$. The claim is $6\gamma\le\frac6{64}$. This also happens for nearly optimal chains: if the optimal chain has a knot at a flat point $P$, move the knot by one step.

*Repair.* Let $G\delta\in[\frac\gamma2,\gamma]$. Let $\hat\pi$ be $\pi$ with the part between $\text{lo}(P-G)$ and $\text{hi}(P+G-1)$ replaced by one or two bins on each side of $P$, as in `left_cost` and `right_cost`. In the same way for $Q$. Then $F(\hat\pi)\le F(\pi)+12\gamma$ for every $\pi$, if the path is flat up to the ends of these bins. Define $z_B(\pi)$ with $\hat\pi$. Consequences:

* The slopes change on the replaced part, that is up to one bin beyond $P\pm\gamma$. For bins up to $\Lambda$ this is inside the zone around the pins that is already called tied. In the definition of tied allow only chains with bins at most $\Lambda$ there.
* In (a) the new middle point must be coarse, so that $\hat\pi$ is allowed for $S$. `two_bins` allows a difference of the two bins up to $\frac1{64}$, so this is possible. The new bins are at least $\frac\gamma4$. So their penalties and taxes are $O(\sqrt\delta)$.
* In Step 2 the affected length is at most the length of about four bins for each pin. The bound $K\ell\,l^{-2/3}$ stays. The path must be flat over bins up to a length $\Lambda$, so $\Lambda$ must be in the order of the constants there: $t,\gamma,\Lambda,l,x,\delta$. Longer bins are rare by Lemma 2a.
* Add a Lean lemma `pin_replace` for arbitrary $\pi$. The proof of `pin_cut` with $\eta=0$ gives it.

**E2 (Lemma 7).** *Counterexample.* $n_1=1$, $m=0$, $S_1=x>0$. Then $M=x$ and $M^e=0$. The left side is $|x-\gamma_2|$, the right side is $q(0,0)\le K$. The same happens for every odd $n_1$ if $x/n_1$ is large: for $n_1=7$, $m=\frac9{10}x$ the ratio grows like $x$. The reason is $\tau=n_1$ odd: there is no later coarse point, and the loss is the overshoot $S_\tau-m$.

*Repair.* Add $\mathbb E[S_\tau-m;\tau=n_1]$ on the right for odd $n_1$. This case does occur in section 9, since $n_1=N-1$ is odd. In 9.5(d) add the case $n=0$: the maximum is at the last interior point, so the number is at most $\frac{K_1}N$, also with the weight $1+|g|$ by (6.1). So 9.8 gets one more term $\frac{K_1}N$. Nothing else changes.

**E3 (4.4), the past of the step $g$.** The bound $K(1+g)^2(1+i)^{-1/2}e^{-c\mu^2i}$ is false for large $g$. For $|\mu|=1$ and $i=g$ the walk stays below $g$ with a probability that does not go to $0$ faster than a power of $g$, and the bound is exponentially small. *Repair.* By Girsanov the factor is $(1+g)^2e^{|\mu|g}$. For $|\mu|\le1$ this is $(1+g)^2e^g$. Integrated against the normal density of $g$ over $g>T$ it still tends to $0$. So (4.4) holds.

**E4 (7.4).** With $c_1\le\frac{c_2}{8K_\rho}$ the derivative can rise from $-\frac{c_2}2h$ to $-\frac{c_2}2h+2K_\rho\cdot2c_1h=0$ on $[t,t+2c_1h]$. The claim $-\frac{c_2}4h$ fails. *Repair.* $c_1\le\frac{c_2}{16K_\rho}$.

**E5 (5.3), penalty.** "The penalty does not rise by more than $o(\sqrt\delta)$" is false. If $t$ is on the left, the rise can be about $\frac{e\delta}n$. For $n=\frac{\sqrt{e\delta}}{2\rho_2}$ this is $2\rho_2\sqrt{e\delta}$. *Repair.* This is at most the bound for the taxes, so it is covered by $\alpha\sqrt\delta$ with a larger $K$ in $\alpha$.

**E6 (Lemma 11(a)).** $\mathbb E\Delta_B\le K_l\sqrt\delta$ is taken from (9.1), and this uses Lemma 2. But the ends $P,Q$ are chosen from the path, so the steps between them are not a free sequence, and Lemma 2 does not apply. *Repair.* Only $\mathbb E\Delta_B\to0$ is needed. Round each odd knot. By Lemma 1 the cost is at most $K_e\sqrt\delta\,(1+\max|g|^2)\sum\lambda_p$, with the maximum over the $\frac l\delta$ steps of the block. So $\mathbb E\Delta_B\le K_{e,l}\sqrt\delta\log\frac1\delta$.

**E7 (9.2).** A chain in $\mathcal A_c$ may have knots at distances in $[\frac\rho8,\frac\rho4]$. So it has no single slope there. The statement is about the mean slopes over the intervals of length $r_1=\frac\rho{32}$. The later uses need only this.

**E8 (9.6(b)).** $\pi_{c_1}$ may use an odd point in $c_1$ although $c_1\in S$. Then it is not allowed for $S\setminus c_2$, and it is not in $\mathcal A_{c_2}$ as defined. *Repair.* State (9.2) for all chains without a knot in $c$, or with one knot in $c$ as in $\mathcal O_c$, that have a cost at most $V+Kz_0$ on the fine mesh, whatever $S$. Lemma 11 covers these.

**E9 (9.12, row 12).** Windows in $\mathcal H_c$ with a good knot and an inside that is not calm are estimated by (9.1) and Lemma 2, that is by the *root* of their number. So the condition is $K_e(YK_1A^2e^{-cA^2})^{1/2}\le\epsilon\theta_0$, not only $K_1A^3e^{-cA^2}\le\epsilon\theta_0$. The same holds in row 15 for the density of the ties. The order does not change.

**E10 (7.6).** $W^\theta$ has a drift up to $\frac8\rho$ outside $J$. For (4.3) up to $\rho'$ one needs $\frac8\rho\sqrt{\rho'}\le1$, and $\rho'=\min(\frac\rho2,Y^{-2})$ does not give it. Take $\rho'=\min(\frac\rho{24},Y^{-2})$. Then all is inside $J$, where there is no drift.

**E11 (small gaps).**

* *Section 7, cover.* Disjoint intervals $J_0$ miss a cluster that lies in two of them. Let them overlap by half. The number becomes $\frac{48}\rho$.
* *(7.4), ends.* $[\theta,\theta+2h]$ can leave $[0,1]$. Let $\theta$ run over $[-1,2]$ in (7.1), and count $\Gamma$ in $[0,1]$.
* *9.3 and Corollary 10.* The slope on the far side of the second knot is not bounded by $Y$. The clusters with a far slope above some $Y'$ have number at most $\frac K{\rho Y'^2}$. One more constant is needed.
* *9.4.* The exceptional blocks of Lemma 11(a) must be part of the definition of tied.
* *9.6(a).* Add "with calm insides".

## 4. Numbers and Lean lemmas that do not fit

* `dens_second` assumes `card * θ² ≤ 1` and bounds $\mathbb E(1-q)^2$. Section 7 needs $\int\psi'^2=\frac{16}\rho$, which is large, and two intervals with different signs. The identity inside its proof (`dens_sq`, `dens_mean`) gives $\mathbb Eq^2=e^{\theta^2\int\psi'^2}$ for one interval. Use it twice.
* `pin_cut`: see E1.
* `flat_prob` gives a probability $p(\gamma)$ that is uniform in $\Lambda$. This is what the order $\gamma,\Lambda,l$ needs.

## 5. What to fix before Lean

1. `pin_replace`, and with it new definitions of $z_B$ and *tied*.
2. (9.2) as in E7 and E8, for all chains on the fine mesh.
3. Lemma 7 with the overshoot term, and 9.5(d) with $n=0$.
4. $\mathcal H_c$ and *tied* are events "for some calm inside" and "for some pair of chains". Replace them by larger explicit events. For the ties use $\{\text{second}(t)+40\gamma>2tr_1\sigma'\}$ for the straight inside, together with the events for the pins and the long bins. This is measurable, and the proof of (b) uses nothing else.
5. The table in 9.12 with E9, as one theorem with quantifiers in this order.

Begin with Lemma 9 and Corollary 10. They carry the risk, they are independent of section 9, and without them the rest gives only a lower bound.

## 6. A shorter route, or a weaker statement

**Shorter route.** I see none that is much shorter. One idea looks good and does not pay:

* Let $Q(u)$ be the limit of $\frac1\ell\mathbb E\min(F+u\sum|\kappa_p|)$. It is concave with $Q(0)=C$. So $\frac{Q(u)-C}u$ has a limit for $u\to0+$, without any comparison of two meshes. Nearly optimal chains then have $\liminf\beta\ge Q'(0+)$. For the upper half one may choose the chain. This could replace Proposition 5. But both halves still need that the knots with a short bin have a small part of $\sum|\kappa_p|$. This is Corollary 10, and it needs Lemma 9. Lemma 11 is still needed in section 9 too. So it saves only a few hundred lines, and $Q$ is new.
* Flat isolated clusters cannot be removed by a price or by a choice of the chain. Their sizes may be of the order $\sqrt\delta$, and replacing one costs the same order $\sqrt\delta$ as the main term.
* The new proof of `exists_priceLaw` does not help. It controls contacts for all curves, and here the kinks matter.

**Weaker statement.** Let $g(r)=\sqrt r(\varphi(r)-C)$.

* *Bounds of the right order are enough for the order.* `score_order` with `PhiOrder` is already in Lean, and `mesh_excess_lower` and `mesh_excess_upper` give its hypothesis. So the excess $J^{3/2}/\sqrt l$ up to constants needs nothing new.
* *Slow variation is enough for the optimality.* If $g(ar)-g(r)\to0$ for each $a>0$, then `score_attains`, `score_lower` and `score_unique` should hold with $g(l)$ in place of $c$: the meshes in one design differ only by bounded factors, up to small parts of the interval. So the score weight is asymptotically optimal also without a limit. This is a sketch. I did not check it against the Lean proofs.
* *It does not save work here.* Slow variation is $D(r)-D(ar)\to0$ for fixed $a$. The proof needs the same Propositions 4 and 5 for it, and gives all ratios at once. I expect that something like slow variation is also necessary: if $g$ oscillates in $\log r$, another density may be better for some $l$.

So for the applications there is a choice only between the order (done) and the full Theorem H. **My advice:** keep `PhiLaw c` as a named hypothesis for now, prove Lemma 9 and Corollary 10 first, and decide then.

## 7. Checks by program

These are tests of the algebra and of single inequalities. They are not a test of section 9.

| Test | Result |
|---|---|
| Lemma 1 with random $e\in[0.01,1]$, large steps, forbidden odd points, 120000 optimal chains | $LL'/\sqrt{e\delta}\ge0.90$ (claim $0.5$), $\lvert\kappa\rvert/\lambda\le0.63$ (claim $1.5$) |
| Comparison of $g$ and $Z$ in Lemma 2, new flag, 1214 taxed knots | Largest ratio $0.009$ (claim $1$) |
| E1 at $\delta=2^{-12}$ | Inserting the flat point costs $0.9997$ (claim at most $0.094$) |
| E2, bridges with $n_1=1,3,7,31$ | Left side over right side with $K=1$: $99.8$, $29.7$, $9.8$, $0.88$ at $x=100$. At $x=3$: $2.76$, $0.47$, $0.37$, $0.24$ |
| Lemma B with moving barrier and band, $\mu\sqrt J=1$, $J=256,1024,4096$ | $\sqrt J\,\mathbb P$ between $6.2$ and $6.8$ for bands of at least $4$ steps. For $2$ steps it grows, from $11$ to $18$. This agrees with the condition $\nu\ge\nu_0$ |

The simulation of Lemma 9 in `oracle/sim/philaw` had no numbers when I finished. By (7.7) the density of flat clusters may fall only like $1/\log\frac1{d_0}$. So a slow decrease there is not evidence against the lemma.
