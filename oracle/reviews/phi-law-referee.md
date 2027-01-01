# Referee report on phi-law-finite.md

Read: [phi-law-finite.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/phi-law-finite.md) completely (commit 8b44185), [mesh-upper.md](../notes/wip/mesh-upper.md) completely, and in Lean `SharpCount/Pinning`, parts of `SharpCount/Pins`, `ShiftCost`, `Shift`, `Chains`, `Block`, and the statements in `ScoreWeight/Main`. I looked for errors and rederived the steps by hand. Small programs tested some inequalities (section 7). I built nothing in Lean.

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

## Second reading

**Are stages 1 to 4 ready for Lean? No, not as written. I found no mathematical gap in them, but exact statements are missing: the quantifiers of Lemma 9, the drift in stage 2, the choice of $\Lambda$, a rule for ties, the events for Lemma 2a and for large steps, and the bound for $\mathbb EF$. The list is in A. After it they are ready. Stage 1 can start now, and stage 2 as soon as the drift is in its statement.**

Read: the note at commit 84d468c completely, and the change in 37c07da. In the new parts I found one new error, in 9.5(a) (section C). It has a short repair and does not touch stages 1 to 8. As before I worked by hand. Section E lists the few programs. Nothing was built in Lean.

### A. Stages 1 to 4

**The statement of Lemma 9.** The form $\omega_\rho(d_0,\sigma)+o(1)$ hides on what $o(1)$ depends. I propose this:

> For all $e,\rho\in(0,1]$ and $\varepsilon>0$ there are $d_0,\sigma,\delta_0>0$ such that for every real $\delta\in(0,\delta_0]$, every even $M$ with $\delta M\ge1$ and every set $S$ of forbidden odd points in $(0,M)$:
> $$\mathbb E\,\#\{\text{isolated clusters }C\text{ of }P(S)\text{ at threshold }\rho:\ \text{size}\le d_0,\ |\kappa_C|\le\sigma\}\le\varepsilon\,\delta M.$$

* *Which $r$:* all real $r\ge r_0$. No rational ratio is needed before Proposition 5.
* *Which $S$:* the proof never uses that $S$ consists of windows. With arbitrary sets of odd points $N$ disappears from stages 3 to 5.
* *Smaller $d_0,\sigma$:* the count is monotone in both. So the statement holds for all smaller values with the same $\delta_0$.
* *Slopes:* there is no $Y$ in the statement. The proof splits off slopes above $Y$ (item 9).

**What is missing.**

| | Where | What to add |
|--:|---|---|
| 1 | Ends | Say that $0$ and $\ell$ are knots, but a run that touches an end is not an isolated cluster, since it has no outer bin there. Then the cluster is at least $\rho$ from the ends, and the support of $\psi$ lies inside $[0,\ell]$ |
| 2 | Choice of $P(S)$ | Fix a rule for ties, for example the least predecessor. Then $(\theta,g)\mapsto$ optimal chain is jointly measurable, and $\mathbb E\lvert\Gamma\rvert$, $\Gamma_{\rm irr}$ and Fubini have a meaning. Almost sure uniqueness for each $\theta$ is not needed |
| 3 | Lemma 2a | State it with one explicit measurable event (second differences on the unit grid and oscillations) of probability at most $Ke^{-c\Lambda^3}$. Outside it, *for every $W'$ with $\sup\lvert W'-W\rvert\le2$*, no nearly optimal chain has a bin of length $\ge\Lambda$ at the interval. Section 7 needs all $\theta\in[-1,2]$ at once, and also the chain of $v^\circ$. The threshold $1+L$ is right for both |
| 4 | (7.1) | "Then $\Lambda\to\infty$ slowly" is no statement, and $\Lambda$ is missing in the list of choices. Choose $\Lambda$ first, from $\varepsilon,\rho$, so that the exceptional event is small. Then $\eta_\delta=K\sqrt{e\delta}\Lambda\to0$ with $\delta$ alone |
| 5 | (7.3) | $\lvert\Delta\rvert\le K_Yd$ uses the slopes inside the cluster. By Lemma 1 they are controlled through the outer bins, which are at most $\Lambda$, not at most a function of $Y$. The term is not needed: the old cluster costs at least $\frac{\Delta^2}d$ in squares, so by the same convexity the squares do not rise at all. The same remark applies to (5.2) ("at most $Y+K$" needs outer bins $\le Y$), but only from stage 5 on |
| 6 | (5.1), (7.3) | Both need the event that all steps of $W$ near $J$ are at most $\delta^{1/4}$, say. On it the overshoot in (7.3) tends to $0$. It is not $K\sqrt\delta$ for each path |
| 7 | Stage 2 | The table says "for a normal walk". Lemma 9 needs the drift $\mu=Y\sqrt{d_0}$. State the claim, (4.3), (4.3') and (7.8) for $\lvert\mu\rvert\sqrt{2n_*}\le1$. Say also: two-sided walk with $n_*$ steps before $0$, $k$ in a block of $\frac{n_*}4$, $a\ge1$, $n_*\ge2$ |
| 8 | (7.6) | $\rho'=\min(\frac\rho{24},Y^{-2})$ leaves $J$ by a few cells $d_0$. Take $\frac\rho{48}$ |
| 9 | Stage 3 | The clusters with an outer slope above $Y$ need $\mathbb EF\le K\ell$ for $\ell\ge1$. No stage has this bound. Put it here. (5.2) is not used for Lemma 9 and can go to stage 5 |
| 10 | Mesh | $J$, $T$ and the overlapping $J_0$ need ends in the mesh. The cells need a length in $[d_0,2d_0]$ that is a multiple of $\delta$. Then $S_k$ has steps of variance $1$ after scaling |
| 11 | (7.5) | For cells that are cut by $0$ or $1$ the conditional probability is not the stated one if $\theta$ is uniform on $[0,1]$. Take $\theta$ uniform on the union of the first cells that meet $[0,1]$ |

The order of choices is then $\varepsilon,e,\rho$; $\Lambda$ and $Y$; $a$; $b$; $h_0$; $B$; $m$; $\sigma,d_0$; $\delta_0$.

**What I checked and found right:** (4.3) and (4.3') with drift; (7.1) with $T$ enlarged by two points and $K_\rho=\frac{16}\rho$; (7.2); (7.3) after item 5; (7.4) with $c_1\le\frac{c_2}{16K_\rho}$ and the range $[-1,2]$; (7.5) after item 11; (7.6) with the independence of $o_q$ and both sides; the scan in (7.7); (7.8); the change of density; the overlap of the $J_0$ by half, and that $J_0$ contains at most one isolated cluster. In Lean (7.4) is easier with difference quotients of the concave function $v^\circ-K_\rho\theta^2$ than with derivatives.

*A remark on (7.8).* Without drift the first probability is exactly $\frac1{2i}$ for symmetric steps without ties. For fixed sizes $|x_1|,\dots,|x_i|$ exactly $2^{i-1}(i-1)!$ of the $2^i\,i!$ orders and signs stay between $0$ and the end. This number does not change when a partial sum changes its sign (reverse that block and its signs), and for one very small $|x_j|$ it gives the factor $2(i-1)$. This is only a check. The proof in the note, with two halves, is probably the easier one in Lean.

**The simulation** ([result.txt](../sim/philaw/result.txt)) agrees with Lemma 9 in the range that was tested. The density falls about like $\sqrt{d_0}$ for $e=0$, and at fixed $d_0$ not to $0$ with $\sigma$ alone. So keep "both small" in the statement.

### B. The new parts

| Part | Verdict | Remark |
|---|---|---|
| Lemma P | **Correct** | In its use the replaced parts are disjoint, because the bins that meet the zones are at most $\Lambda-1$ long. State this with *clean*, not with the lemma |
| Step 2 of section 8, nearly optimal chains | **Correct** | The order $t,\gamma,N_0,\Lambda,l$, then $\delta$, is right |
| *Tied*, (T1) to (T4) | **Correct** | All four are explicit and measurable |
| Lemma 11 with two sets $S$ | **Correct** | $13\gamma+\Delta_B+o(1)\le20\gamma$. Only the coarse points are common to both sets, and only these are used |
| (4.4), new proof | **Correct** | $e^{\lvert\mu\rvert g}\phi(g+\lvert\mu\rvert)=\phi(g)e^{-\mu^2/2}$ holds for every $\mu$, so E3 is repaired. The two end cases are right |
| Lemma 7 with the last term, $n=0$ in 9.5(d) | **Correct** | E2 is repaired |
| 9.4: calm insides, (9.2) for all $S'$, (9.3) | **Correct** | |
| 9.4: explicit $\mathcal H_c$ | **Needs one more condition** | See C |
| 9.5(a), 9.5(b) | **False as proved**, repaired | See C |
| 9.5(c), 9.5(d), 9.6(b) | **Correct** | (d) uses only that the model chain beats $a_c$, so C does not touch it |
| Rows 12, 13, 15 of 9.12 | **Correct after C** | The square roots are right |

### C. New error: $\mathcal H_c$ is too large for 9.5(a)

9.5(a) says that on $\mathcal H_c$ the outside is one-sided up to $KA\sqrt{N\delta}$. But (H2) admits chains with cost up to $V+K_2z_0$, and $z_0=K_{A,N,e,\Lambda}\sqrt\delta$ contains the term $\frac{KA^2N\Lambda}{\sqrt e}\sqrt\delta$. So (5.2) gives only the slack $K_1z_0$, and (6.1) gives
$$\sum_c\mathbb P(\mathcal H_c)\le K_1\frac{z_0^2}{N\delta},\qquad\text{which may be as large as }K_1\frac{A^4N\Lambda^2}e,$$
in place of $K_1A^2$. This is not cosmetic. Row 12 would then need $A$ large against $N$ and $\Lambda$, while $\Lambda$ is chosen after $\sigma'$, and $\sigma'$ after $A$. With $\mathcal H_c$ as written this is a loop.

*I do not claim that the bound $K_1A^2$ is false for this $\mathcal H_c$. The proof does not give it.*

*Repair.* Add a condition and keep (H2), which (9.2) needs:

> (H2') There is a chain with exactly one knot in the closed window, at the place $a$ and at the height $W(a)\pm A\sqrt{N\delta}$ (the sign of its kink), with bins as in $\mathcal O_c$ and a kink of size at least $\frac\sigma2$, whose untaxed cost is at most $a_c+K_{\rho,Y}N\delta$.

1. (H2') is a function of the outside.
2. It holds if $P(S\setminus c)$ or $P(S\cup c)$ has a good knot $p$ in $c$ for some calm inside. The cost of this chain is at most $a_c$, since $V\le a_c$ for both sets. Moving $p$ to $a$ at the same height costs $K_{\rho,Y}N\delta$. Raising the height from $\sqrt\delta X_p$ to $A\sqrt{N\delta}$ (for a positive kink) lowers the cost, and changes the kink by at most $K_\rho A\sqrt{N\delta}$.
3. Let (H2') hold with a positive kink. Move the knot to a coarse point $t$ outside $c$. This chain is in $\mathcal A_c$, so it costs at least $a_c$, and its tax is at most $8\sqrt{e\delta}Y$. So as in (5.2) $W(t)\le W(a)+A\sqrt{N\delta}+K_1(\sqrt\delta+N\delta+|t-a|)$ up to the distance $\rho'$. The slack is $KA\sqrt{N\delta}$ for small $\delta$, and (6.1) gives $K_1A^2$.

Then 9.5(a) and (b), row 12 and the error $K_1\sigma'A^2$ in 9.8 hold as written. The rest of section 9 uses only that $\mathcal H_c$ is a function of the outside, that it contains the good windows of step 2 that are not tied and satisfy (H1), and (H2) for (9.2). All three remain true.

### D. $\sqrt{\log N}$

**The author is right.** The condition on $N$ is $K_1T/\sqrt N\le\epsilon\theta_0$, and neither $K_1$ nor $T$ depends on $A$. So with a factor $\sqrt{\log N}$ one could choose $N$ first and then $A$, that is, swap rows 12 and 13. It would be no circle. The word "circle" in 2.1 of my first report was wrong. With the second moment in (4.4) the question does not arise.

### E. Checks and open points

* *Stage 2 with drift* ($\mu\sqrt{2n_*}=1$; 20000 paths for $n_*=64,256$ and 4000 for $1024$). $\mathbb P(\bigcup A_k)\log n_*/(1+a)^3$ is $0.240,0.245,0.240$ for $a=\frac12$ and $0.060,0.051,0.043$ for $a=2$. The inclusion in the scan held for every path.
* *(7.8) without drift*, $2\cdot10^6$ walks, $i\le128$: $i$ times the first probability is $0.498$ to $0.500$, and $\sqrt i$ times the second is $0.50$ to $0.56$. The count $2^{i-1}(i-1)!$ was confirmed by full enumeration for $i\le6$.
* *Not tested:* the repair in C, (7.3) to (7.6), Lemma P.
* *Proposition 4.* The simulation gives $D(r)$ at $0.71$ to $0.78$ of the formula, with no trend to $1$. I found no error that explains this, and the slow Corollary 10 is a possible reason, but it is not shown. This does not concern stages 1 to 4. Before stage 9 I would test the formula with the good knots only.
* *A small slip:* the end of section 2 says that the order of the constants is in 9.8. It is in 9.12.

## Third reading

**Are stages 1 to 4 ready for Lean? Yes.** I found no false statement in `phi-law-stages.lean`. `flat_clusters_rare` says exactly Lemma 9, and the statements of stages 1 to 3 are enough for section 7. Three small slips in the text of section 7 are in B. They change no statement. (H2') with the new 9.5(a) is correct.

Read: commit 658f17c, namely the Lean file, all changes in the note, and section 7 again. I did not build the Lean file. That it elaborates is the author's claim.

### A. The Lean statements

| Theorem | Verdict | Edge cases |
|---|---|---|
| `rotation` | **True** | Total sum $\le0$: the minimum includes $j=k$, so both sides are $0$. Total $>0$: the terms telescope |
| `mean_min` | **True** | Every $\mu$, $k\ge1$ |
| `stay_side`, `stay_end` | **True** | $J=1$ is trivial with $K\ge1$. $y,z\ge0$ is assumed, so the right sides are positive |
| `increase_rare` | **True** | $k\ge n\ge i$, so $k-i$ is never cut off. $n\ge2$ gives $\log n>0$. $a=1$ and small $n$ are covered by $K$ |
| `flag_left` | **True** | $k=1$: the left side is `flagF g 0` $=0$. For $k\ge3$ the step $g_{k-2}$ is the second condition of $k$. $g(k-2)$ is guarded by $2\le k$ |
| `wall_avoid` | **True** | $M=0$: the chain is $\{0\}$, and $0\notin S$. The end $M$ is even, so it has no wall. If all odd points are in $S$, the chain is the coarse one |
| `knot_shape` | **True** | The units are right in all three parts. $p$ may be odd: its site cost only falls when it is removed |
| `one_side` | **True** | With $32\sqrt{e\delta}\le\rho u$ the proof gives even $0.21\rho u$ in place of $\frac{\rho u}6$. It needs only $u\le\frac L2$ |
| `mean_price` | **True** | $\delta M=1$ is one bin. The proof gives $3.8$. If `b` is not measurable in $g$, the `lintegral` is still at most that of the measurable upper bound |
| `long_bin` | **True** | $\delta\le\frac1K$ and $K\le\Lambda$ give an even point inside the bin. For $n>\delta M$ nothing is claimed |
| `flatCount_mono`, `flatCount_measurable` | **True** | |
| `flat_clusters_rare`, `flat_clusters_site` | **True, if section 7 is** | See below |

*Division by zero and `prev`.* `opt` and `prev` use only $i<j$. So $\frac e{j-i}$, `slope` and `baseCost` with $i=j$ never enter. In `saving` $i<q<j$ is part of the conclusion.

**`flat_clusters_rare` is Lemma 9.**

* The first knot $p$ determines the last knot $q$: the inner bins are shorter than $\rho$ and the outer one is not. So each cluster is counted once.
* `Next P i p` and `Next P q j` exclude $p=0$ and $q=M$. So runs that touch an end are not counted.
* $p=q$ is the single knot, and the condition on inner bins is empty.
* `slope` differs from the slope of the note by the factor $\sqrt\delta$, so $\sigma\sqrt\delta$ is right.
* $S$ may contain odd numbers above $M$. They do nothing.
* For $\delta M<2\rho$ there is no isolated cluster, and the statement is empty.

**Do stages 1 to 3 suffice for section 7? Yes.** I went through the uses:

* (2.2) and (7.0): `mean_price` with `binSum_self`.
* The bins at $J\cup T$ for all $\theta$ at once: `long_bin` with $h=W^\theta$. The place of its $q$ is not given, but that does no harm. The penalty of an insertion is at most $e\bigl(1+\frac1{b(b+1)}\bigr)$, where $b$ is the longer part in cells, and the taxes are at most $\sqrt{e\delta}L$. Together this is below $1+L$ for small $\delta$. It also holds for the chain of $v^\circ$.
* The signs of the path: `one_side` for the shifted path, with its own flags.
* (7.6): `stay_side` with $\mu=\pm Y\sqrt\delta$. (7.7): `stay_side` and `increase_rare`.
* `stay_end` and `knot_shape` are not used in section 7. They are for stage 5 and later. So stage 4 can begin without them.

What remains inside stage 4 are standard facts: Gaussian tails of the oscillation, leaving a strip, and independence of blocks. They need no statement of their own beforehand.

**Advice: prove `flat_clusters_site` first.** With fixed site costs the walls do not move with $\theta$, and $v^\circ$ needs no version of `wall_avoid`. Then `flat_clusters_rare` follows by Fatou. Take the site cost $R$ on $S$ and let $R\to\infty$. For each path the chain is the same as with `wall` as soon as $R\ge1+F_*([0,M])$. *Reason:* for a point $m$ of an optimal chain `opt c m` is at most the cost of the one bin $[0,M]$, which is below both walls. So the last knots that attain `opt c m` are the same for both costs, and also the least of them. The constants $d_0,\sigma,\delta_0$ do not depend on $R$.

*Comment only:* the text above `wall_avoid` also says that the chain is optimal among those that avoid $S$. This is true, by `opt_le_binSum`, but it is not in the theorem.

### B. Section 7, Lemma 2a and (2.2)

| Part | Verdict |
|---|---|
| Order of the choices, conclusion | **Correct.** The parts add up to at most $\frac{10}{16}\varepsilon'$ plus terms that vanish with $\delta$. $\delta_0$ does not depend on $M$, $S$ or $J$ |
| Intervals, $\mathcal X(J)$ | **Correct** after slips 1 and 2 |
| Measurability, change of density, (7.0) | **Correct.** $\theta\in\Gamma_*$ depends only on $W^\theta$, and this is why $\Gamma_*$ is needed beside $\Gamma$ |
| (7.1) | **Correct** |
| (7.3) | **Correct** after slip 3. The squares do not rise, and $\delta^{1/4}(1+\delta^{-1/8})\to0$ |
| (7.5), (7.6), (7.7) with the new cells | **Correct** |
| Lemma 2a | **Correct.** $\frac{L^3}{16}-\frac{L^3}{90}$ leaves enough room |
| (2.2) | **Correct.** The sum of the four bounds is $0.95+1+0.17+1.60=3.72<4$ |

Three slips:

1. *Room at the ends.* The note asks $w+w'+2\delta<\rho$. The cluster may lie at the far side of $J_0$, so the right condition is $2w+w'+2\delta<\rho$. It holds: the left side is about $\frac{5\rho}{24}$. The same number is needed in (7.2).
2. *$T_+$ in $\mathcal X$.* The unit intervals in $\mathcal X$ should be those that meet $J\cup T_+$, not $J\cup T$. (7.1) uses the bins at the two extra points.
3. *Coarse points in (7.3).* "Regular" speaks of the path, and $x_\pm$ are "the first coarse points at which $W^\theta$ has reached the depth $h$". If an odd point reaches the depth $h$ and its even neighbours do not, the first even point with depth $\ge h$ may come much later. Take for $x_\pm$ the first even point at or after the first passage. Its height is off by one step, which the bound $5\delta^{1/4}$ covers. Or define "regular" with even points only. Then (7.6) is about the walk on the even points and holds in the same way.

### C. (H2') and 9.5(a)

**Correct.** I rederived both.

* (H2') is a function of the outside: the height at $a$ is prescribed, the other knots lie outside $c$, and so does everything in $a_c$.
* A good knot with a calm inside gives (H2'). The kink falls by at most $2A\sqrt{N\delta}\cdot\frac4\rho=\frac8\rho A\sqrt{N\delta}$. So it stays positive on the whole way, and raising the height lowers the cost.
* In 9.5(a) the new chain is in $\mathcal A_c$, so $a_c$ is the right comparison. The slack is $KA\sqrt{N\delta}$ and contains neither $\Lambda$ nor $z_0$. The two sides are independent, and with (H1) the right side may start at $W(b)$. This gives $K_1A^2N\delta$ for each window and $K_1A^2$ in total.
* 9.5(b) uses that $\mathcal H_c$ depends only on the outside. This still holds. The order of the rows 12 to 16 is now right.

### D. Checks by program, and open points

* The deterministic statements were tested on 1500 optimal chains with $M\le150$, $\delta$ from $0.003$ to $\frac18$ and $e$ from $0.001$ to $1$. There were large steps, random site costs, and all or half of the odd points forbidden. `knot_shape` at 3538 knots, `one_side` at 5271 points and `wall_avoid` had no violation. In all 1000 cases with walls the chain was the same with the site cost $10^7$ in place of `wall`.
* `mean_price` with all odd points forbidden and $e=1$, 600 paths each: $\frac1\ell\mathbb E$ of the least cost is $1.26$ for $\delta=\frac18,M=8$, and at most $1.2$ in three other cases.
* *Not tested:* (7.3) to (7.6), (H2'). The probability in `long_bin` is only checked by hand.
* *A leftover:* section 10 says that the Lean statements are in a file outside the repository. They are in `notes/wip/phi-law-stages.lean`.
* Stages 5 to 10 have no exact statements yet. My "yes" is only for stages 1 to 4.
