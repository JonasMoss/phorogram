# Referee report on limit-constants.md

Read: [limit-constants.md](../notes/limit-constants.md) completely. For the quoted facts: [mesh-excess.md](../notes/mesh-excess.md) sections 1, 3, 4, [mean-constant.md](../notes/mean-constant.md) (MC) sections 1, 4, 5, 6, 7, [limit-theorem.md](../notes/limit-theorem.md) Proposition 5, [bin-budget.md](../notes/bin-budget.md) sections 1, 2, 5, 7, 8. I tried to break each step and rederived every exponent by hand.

## 1. Verdict

| Claim | Verdict |
|---|---|
| **Theorem P** | **Correct**, given the uniqueness of the ground state (Q1) |
| $c_P=c^*\kappa_{\rm bin}$ | **Correct**, given MC. One line on the kernel is missing (R9) |
| **Theorem H**, lower half | **Correct**, given (Q1) |
| **Theorem H**, upper half | **Correct**, given (Q1). (9.1) holds. Lemma 12 (3) needs a short repair (R1), section 9 some added conditions (R2 to R5) |
| Numbers | **Compatible** with $c_P\approx0.8$. The text of section 10 on $c_P$ should be rewritten, see section 5 |

I found no false statement among the lemmas, and no exponent has to change.

**The most serious point** is R1. The proof of (3) in Lemma 12 replaces the point $p$ by the end $e$ of its cell on all scales. On scales below the cell this is not allowed. The repair is one line with Lévy's modulus of continuity.

## 2. List by lemma

| Part | Verdict | What was checked |
|---|---|---|
| (Q1) uniqueness | **Quoted correctly** | See 3.1 |
| (Q2), (Q3) | **Quoted correctly** | mesh-excess Lemma 0, bin-budget Lemma 1(d) and part 3 |
| (Q5) | **Quoted correctly** | The source has "no absolutely continuous function". This covers random curves such as $c$ |
| Lemma 1, (2.2) | **Correct** | (a) and (b) hold for each path. In (b) each bracket is counted once per bin of $K_s$, so the price $s\lvert K_s\rvert$ enters exactly once. Also seen numerically |
| (3.1), (3.2) | **Correct** | $h'(x)=-2\bar\Phi(x)$ for $x>0$, $\int h=1$ |
| Lemma 2 | **Correct** | See 3.2 |
| Lemma 3 | **Correct** | $\frac1{12}-\frac1{60}=\frac1{15}$ and $\frac16-\frac1{30}=\frac2{15}$, both above $\frac1{20}$. Bad leaves $\tau^{1/2-1/10}$. $\frac{1+x}{1-x}\le1+4x$ for $x\le\frac12$. The recursion is not circular, because $S_{\tau/4}$ is finite |
| Lemma 4 | **Correct** | The energy is invariant under the scaling. Hölder gives $2^{-i}\cdot2^{i/2}$ |
| Lemma 5 | **Correct** | $\sum_i2^{-i/2+i/10}<\infty$. The rest is $\tau_0^{1/4}$ |
| Lemma 6 | **Correct** | $\frac{27}{12}(m^3-m)\ge13.5(m-1)$. The rate of gaps is right for the occupation density |
| Lemma 7 | **Correct** | $n+1$ is a stopping time for the pieces, given the first zero |
| Lemma 8 | **Correct** | See 3.3. One remark is missing (R8) |
| Lemma 9 | **Correct** | See 3.4 |
| Section 6, Theorem P | **Correct** | The order of limits is right. For $K_s$ the slack is $3s^{2/3}\ell$, which is $o(\ell)$. The sequence $\ell_j$ can be taken as large as one likes for given $s_j$ |
| Formula for $c_P$ | **Correct** | The uniqueness of $K_0$, not only of the curve, is in the proof of MC, Theorem 3. It is needed for the case $W=u_0$ inside a gap |
| Consequences in the head | **Correct** | $\frac15(\frac56)^6=5^5/6^6$. (H) of menu-plan.md is Theorem H |
| Lemma 10 | **Correct** | $\nu^{-1}\nu^{0.98}h^{-1/2+0.6}=h^{0.04}$ with $\nu=h^3$ |
| Lemma 11 | **Correct** | See 3.5 |
| Lemma 12 | **Correct with repairs** R1, R6 | See 3.6 |
| $\beta\le1$ | **Correct** | |
| Lemma 13 | **Correct** | For unbounded $Y=\lvert\kappa_p\rvert$ see R7 |
| Lemma 14 | **Correct** | $2\lvert s_r\rvert\lvert y'-y\rvert\le\frac{(y-y')^2}{2d}+2s_r^2d$. The knot at distance $d$ is $k_1$ or $k_m$, so $\max(y,y')\ge d^{0.6}$ |
| Section 8 | **Correct** | The points of $\mathcal K_\varepsilon$ have bounded number per unit length, so convergence in probability suffices |
| (9.1), (9.2) | **Correct** | See section 4 |
| Section 9, parts 1 and 2 | **Correct**, condition missing (R3) | |
| Section 9, part 3 | **Correct**, conditions missing (R2, R4, R5) | See 4.3 |
| Integral of $g$ | **Correct** | The dominating sum is of order $\sum n^{-3/2}$ |

## 3. The delicate steps

### 3.1 Uniqueness (Q1)

(5.1) is the definition of MC, section 4, with $\gamma=1$. On a gap $\int u_0'^2=\frac{(\Delta W)^2}g+\frac{g^3}{12}$. MC demands the inequality for all $p<q$ in $K$ and all finite partitions, and so does (5.1). Theorem 3 of MC states uniqueness of the curve, but its proof ends with $K_1=K_2$. The coalescence points lie in every ground state, by Lemma 5 there. All hypotheses are the same.

### 3.2 Lemma 2

* *Counting.* The parent of a leaf of length $w$ has $2w\int u'^2>\varrho^2$. So there are at most $1+4w/\varrho^2$ leaves. An active leaf has $\lvert W(t_I)-u(t_I)\rvert\le a\sqrt w+2a\sqrt\tau+\varrho$. If $w$ is not a power of 4, then $w/2$ is one, it is at least $\tau$, and $t_I$ lies on its grid. The two terms cross at $w^{3/2}\sim aS^*\delta^2\tau$, with value $(aS^*)^{2/3}(\delta^2\tau)^{-1/3}$. The terms $1$ add $\log(1/\tau)\le Ca$. This is below $n_*$.
* *Union.* The lists are deterministic. For each path and each $u$ the active leaves with their levels are one of them. The levels are bounded because $W(0)=0$ and only active leaves are listed. $\log\frac1{\tau\varrho}\le Ca$ uses $\delta\ge\tau$. So no measurability in $u$ is needed.
* *Freedman.* The square function is bounded on the event that the list belongs to some $u$. The inequality for a deterministic list on the event "square function at most $q_*$" is the right form. $x=4(\sqrt{q_*H}+B\sqrt\tau H)$ gives an exponent of at least $2H$. The entropy is $Can_*$ and $H=C'an_*$.
* *Exponents.* $\sqrt{q_*H}=CBS^*a^{3/2}\tau^{1/12}\delta^{-1/3}$ and $B\sqrt\tau H=CBS^*a^3\tau^{1/6}\delta^{-2/3}$. This agrees.

### 3.3 Lemma 8

$\sigma^{-5/2}sV=N^{-1/2}\sqrt\tau V$ is right. $D_J$ satisfies (ii) of Lemma 2 also when $W-y$ has no zero in $J$, since then $D_J=-\sqrt\tau m_N(x)$ and $\inf_J\lvert W-y\rvert\le\lvert x\rvert\sqrt\tau$. In (4.2) the constant depends on $N$ only. Outside $E'_J$ each zero of $W-u$ has a zero of $W-y$ within $\eta\sigma$ and conversely, by the intermediate value theorem, because $\lvert u-y\rvert\le b$. The order "$N_0$, then $\eta$, then $\delta$, then $\tau\to0$" is consistent. $\Theta_J$ scales correctly in Lemma 4, because $N$ stays fixed when time is scaled.

### 3.4 Lemma 9

* *Limits.* $\sum_g\lvert g\rvert^3/12=\frac12\int(t-a_t)(b_t-t)\,dt$, and $K$ is null. So the cubes converge, not only in the lower limit.
* *Closed sets.* Convergence is in the Fell topology, which is compact. That is enough for all uses: "knots near $p$", "no knots in the inner part of a gap", "bins near an accumulation point tend to $0$".
* *Windows.* A greedy choice loses a factor $4R/\vartheta+1$, which gives $c\delta\ell/(R+\vartheta)$.
* *Identification.* The law of $W^\circ$ is the same for all $j$, and the limit is a function of the first component. This gives convergence in probability. The random partitions may depend on extra randomness (the set $S$ in section 9).

### 3.5 Lemma 11

With $\rho=40x/\kappa$ the two terms $z_i^2/(a^\pm\pm u)$ add up to at most $\frac{\kappa x}{20}(1+\text{small})$. So the squares fall by at least $1.8\kappa x$. On an accumulation side the last old gap is at least $a^+-\rho$ long, so the cubes grow by $O(x\,(a^+)^2)=o(x)$. On a gap side the growth is at most $\frac14\kappa x$ if $C_1$ is large. $C_1$ may depend on $p$ and the path, since Lemma 10 holds for all $C$ at once.

### 3.6 Lemma 12

The density argument is right.

* (1) is used at $g_{i+1}$ and leads to $g_i$. Only the values $V$ are compared, so it does not matter that $p$ moves with $g$. $\varepsilon$, $Q$, $Q'$, $a$, $b$ are the same for all $g\in\Gamma$.
* (2) needs small $h$ depending on $g$. It is used only at the fixed $g=g_0$.
* The two bounds are $\frac{32h^2}{\varepsilon n}$ and $\frac{\varepsilon^2h^2}{32C_0^2}$. Large $n$ gives the contradiction.
* (3) is a property of $W^\perp$ alone near $p$, because $\psi=1$ on $Q'$. So it holds for all $g$ at once.
* A density point of $\Gamma$ has the points $g_i$ in $\Gamma$ to its right for large $j$.
* The case of different signs needs no density argument. There $p$ is a point of increase of a Brownian motion with integer drift.

## 4. Section 9 against section 4 of mesh-excess.md

I went through section 4 of mesh-excess.md again with $\varepsilon=\epsilon_0/r$ and $\ell=u\lceil r\rceil\in[r,4r]$.

### 4.1 Parameters

| Place | Old | New |
|---|---|---|
| Lemma 3 | $ab\ge r^{-1/2}$ | $ab\ge\sqrt{2\epsilon_0}r^{-1/2}$ |
| (4.1) | $r^{-5/8}$, $r^{11/32}$ | $\sqrt{2\epsilon_0}r^{-5/8}$, $(2\epsilon_0)^{-1/4}r^{11/32}$ |
| (G2) | $6+\frac12$ per piece | $6+\epsilon_0\le7$. $\frac{L^3}{12}-7L\ge\frac{L^3}{24}$ needs $L\ge12.97$. So $13$ is still enough |
| Cells, runs, pairs | $r^{3/2}$, $r$, $r^3$ | $r^2$, $r^2$, $r^4$ |
| (G3) | $K_1\ge43$ | $K_1\ge44$ is needed. The note has $50$ |
| $(\mathbb EQ^2)^{1/2}$ | $r^{3/2}$ | $r^3$ |
| Bad events in total | $r^{-6}$ | $r^2\cdot r^3\cdot r^{-10}\cdot\log\log r\le r^{-4}$ |
| Small $\theta$ | $\theta\le r^{-4}$ | $-f'\le Kr^5$, so $\theta\le r^{-7}$ gives $Kr^{-2}$ |
| Order in Lemma 8 | $w_E<r^{-5/8}$ | $w_E\le r^{-31/32}<\sqrt{2\epsilon_0}r^{-5/8}$ for $r\ge r_0(\epsilon_0)$ |

All of this agrees with the note. The Cameron and Martin step (iii) and the conditional bound (ii) do not contain $\varepsilon$ or $\ell$. Lemma 5 there needs $\ell\in u\mathbb N$, which holds.

### 4.2 (9.1)

For one pair $(c,m)$ step 5 gives
$$\mathbb E[G_c1_{\mathcal G}1_{m(c)=m}]\le K(\epsilon_0)p_m\,\mathbb E\Bigl[n^2\rho_{m+1}r^{-1/2}\sum_{k_i\in D(c)}\lambda_i+H\sum_{k_i\in E(c)}|\kappa_i|\Bigr]+K(\epsilon_0)r^{-5/8}\mathbb E[\lambda_c1_{m(c)=m}1_{\mathcal G}].$$
The partition on the right is $P(W;S_\theta)$ for every pair. Sum over $c$ for fixed $m$. A knot lies in at most $2\rho_{m+1}$ of the $D(c)$ and $2\rho_{m+2}$ of the $E(c)$. This gives $K(\epsilon_0)\ell r^{-1/2}p_mn_{m+1}^2\rho_{m+2}^2$ for the scale $m$. So the restriction to $m(c)\ge m_0$ keeps exactly the tail of the series. $\log\rho_{m+2}$ grows like $m^2$ and $\log(1/p_m)$ like $4^m$, so the series converges, and $\omega_{\epsilon_0}(m_0)\to0$. $\epsilon_0$ enters by a factor only. The levels are defined by $W$ and $c$, not by $q$. **(9.1) is right, both parts.**

The last term sums to $\frac{K\ell r^{-5/8}}\theta$. Its integral over $[r^{-7},\theta_0]$ is $K\ell r^{-5/8}\log r$, so (9.2) follows.

### 4.3 The three parts and the order of the limits

* *Part 1.* $\{m(c)\ge m_0\}\cup\mathcal G^c$ does not depend on $S$, since (G2) is about all sets at once. So the step from $\sum_c$ to $\sum_{c\in S}$ is allowed.
* *Part 2.* $m(c)<m_0$ implies $\mathrm{lev}_{m_0}(c)<n_{m_0}$, so $W$ moves by at most $K(m_0)r^{-1/2}$ on $c$. The bound with Lemma 5 is right, and the sum over $w$ is geometric.
* *Part 3, $p$ an accumulation point.* Right. The point is $\sqrt rL_{i+1}\ge\sqrt{2\epsilon_0}/L_{i+2}\to\infty$, and this makes $x^2/L_{i+1}=o(r^{-1/2})$.
* *Part 3, $p$ isolated.* Right. $0.5/0.6=\frac56>\frac58$, so there is only one knot near $p$. The slopes are bounded there, and moving the knot by $r^{-5/6}$ costs $o(r^{-1/2})$ apart from the height term.
* *Is every case covered?* Yes. $\lambda_i\ge\varepsilon$ gives a bin of length at least $\varepsilon/2$, so $p$ is an end of a gap. By Lemmas 11 and 12 it is isolated with a kink, or an accumulation point without one.
* *Limits.* For fixed $\theta$ the limit of part 3 does not contain $\varepsilon$, $m_0$ or $\epsilon_0$. The errors are $\omega_{\epsilon_0}(m_0)/\theta$, $K(m_0,\epsilon_0)\varepsilon^{1/2}/\theta$, $K(\epsilon_0)\theta_0$ and $K\sqrt{\epsilon_0}$ with an absolute $K$. The order $\varepsilon$, $m_0$, $\theta_0$, $\epsilon_0$ is right.

## 5. The numbers for $c_P$

New simulation: [loctime.cpp](../sim/fewbins/loctime.cpp), output [loctime.txt](../sim/fewbins/loctime.txt). The free optimum, the priced optimum, both curves of Lemma 1 and the zero sets are computed on the same path. The allowed knots are the places of the exact maximum and minimum of $W$ in each cell. This removes the loss of first order at the kinks.

**The table in bin-budget.md is biased by its mesh at small $s$.** At $s=0.001$ it has $0.88$. The new values are $0.957$ (all of the interval), and $0.983$ to $1.002$ (the two sides of the sandwich, without the ends).

| $s$ | lower (se) | upper (se) | density at $0$ of $W-c$ for the priced curve, $\tau=4^{-7}$ |
|---|--:|--:|--:|
| 0.1 | 0.843 (0.007) | 0.924 (0.007) | 0.468 |
| 0.01 | 0.948 (0.011) | 0.995 (0.012) | 0.499 |
| 0.001 | 0.983 (0.015) | 1.002 (0.015) | 0.524 |
| $10^{-4}$ | 0.980 (0.018) | 0.982 (0.018) | 0.536 |
| $10^{-5}$ | 0.960 (0.020) | 0.959 (0.020) | 0.534 |

The scaled values are $s^{-5/6}M_s$. The columns for $s\le10^{-4}$ are not strict bounds for $P(s)-C$, because the curve is only optimal up to its own mesh error. They depend little on that mesh (section 4 of the output).

**The scaled excess is not monotone.** It rises to about $0.99$ near $s=10^{-3}$ and then falls. At $s=10^{-3}$ it is above $c^*$ times the density at zero, which is about $0.82$. So the simple reading "the plateau is $c_0$" in bin-budget.md is wrong if Theorem P is right.

**Is the formula wrong?** Two tests say no.

* *A curve that knows nothing about the zeros.* With a stationary Ornstein-Uhlenbeck path in place of $W-c$, the same code gives $s^{-5/6}M_s=c^*L$ with an error of $-0.004\,(0.005)$ at $s=10^{-9}$, and about $-0.14\,s^{1/6}$ in general. So $c^*$ and Lemmas 6 to 8 are confirmed. A second program for the Poisson gaps gives $c^*=1.570(6)$ and $\frac56c^*=1.308$ bins, against $1.562$ and $1.302$ in the note.
* *The curve of the free optimum.* The difference $s^{-5/6}M_s-c^*L$ is **positive** and falls with $s$:

| $s$ | $10^{-4}$ | $10^{-5}$ | $10^{-6}$ | $10^{-7}$ | $10^{-8}$ | $10^{-9}$ |
|---|--:|--:|--:|--:|--:|--:|
| $s^{-5/6}M_s-c^*L$ | 0.140 | 0.121 | 0.105 | 0.088 | 0.073 | 0.061 |
| isolated contacts per unit length | 0.48 | 0.63 | 0.80 | 0.99 | 1.29 | 1.66 |
| the same for Ornstein-Uhlenbeck | 0.07 | 0.13 | 0.19 | 0.28 | 0.41 | 0.56 |

The standard errors of the first row are $0.006$ to $0.017$. A contact counts as isolated if both gaps next to it are longer than $2.3s^{1/3}$. (These counts are a rough diagnostic from 50 and 40 paths. The variant of the program is not kept.)

**The reason for the correction.** A knot of the free optimum with a kink is an isolated point of $Z$ (Lemma 11). It carries no local time, but it separates two long gaps, so it forces one more bin and costs about $s$. After division by $s^{5/6}$ this is $+s^{1/6}$ per such knot. The excess number of isolated contacts explains more than half of the difference. In the range of the table the correction falls more slowly than $s^{1/6}$, roughly like $s^{0.07}$ to $s^{0.09}$, because the number of such contacts still grows. This is a heuristic, not a proof. It says: **the sign is positive, and the size is 10 to 20 percent for all prices between $10^{-5}$ and $10^{-2}$.** The older estimates $0.88$ to $0.97$ are what the theorem predicts for these prices.

**The value.** The density at zero of $W-c_0$ is $0.558(0.013)$ at $\tau=4^{-7}$ and about $0.548$ at $4^{-9}$, and it still falls slowly. Extrapolation gives $\kappa_{\rm bin}\approx0.54\pm0.03$. This is an estimate that uses no bin counts, and it agrees with $0.52\pm0.04$. So $c_P\approx0.84\pm0.05$. The errors contain a guess for the extrapolation.

**What the simulation does not show.** At $s=10^{-9}$ the difference is still $0.06$. The simulation is consistent with the limit $0$, and it does not prove it.

$c_H$ was not tested.

## 6. Repairs

| # | Where | Point and repair |
|---|---|---|
| R1 | Lemma 12, (3) | $e$ may replace $p$ only for $i\le J$. For $i>J$ use Lévy's modulus: $Y_i\le C\sqrt i$ for all $p$ at once and large $i$, so $\sum_{i>J}2^{J-i}Y_i\le C\sqrt J$, which is $o(J-j_0)$. For $j_0\le i\le J$ enlarge the interval by $\nu=4^{-2J}$, and treat even and odd $i$ separately, since neighbouring intervals then overlap. The sum starts at $i=j_0$. The conclusion is unchanged |
| R2 | Section 9, part 3, accumulation | "Slopes of $P$ vary by at most $2\delta_1$ in $(k_i,p+\delta_1)$" is true for the bins inside this interval. The bin that crosses $p+\delta_1$ must be left out, or $\delta_1$ chosen with $p+\delta_1\in K_0$ |
| R3 | Section 9, part 2 | Lemma 5 is stated for $\ell\in\mathbb N$. Here $\ell=u\lceil r\rceil$ need not be an integer. Extend $W$ and the curve (constant) to $[0,\lceil\ell\rceil]$. Also say that the event "energy above $4\ell$" costs at most $2\ell$ times its probability |
| R4 | Section 9, part 3, isolated | The knot $k_i$ is only known to be within $K_Yr^{-5/6}$ of $p$. $M_S$ is a maximum over distance $\rho/r$. Say that $W(k_i)\le M_S$ with probability close to 1, by the last claim of Lemma 13, for large $\rho$ |
| R5 | Section 9, part 3 | Say that Lemma 9 is used for partitions that depend on $S$, and that around a random mesh point $S$ is again independent of $W^\circ$ with the same law. Lemma 14 is used for $F_\varepsilon$. The penalties of the two outer bins change by $O(1/r)$, and dropping knots of the cluster lowers the rest |
| R6 | Lemma 12 | $W-G\psi$ is independent of $G$ if $W$ is normalized at a point outside $Q$. If $0\in Q$ use $\psi-\psi(0)$. A constant does not matter for the cost |
| R7 | Sections 8 and 9 | Lemma 13 is for bounded $Y$. $\lvert\kappa_p\rvert$ is bounded on $\mathcal K_\varepsilon$. In section 9 use truncation, since $\lvert\kappa_p\rvert\le\frac12(p^+-p^-)$ and $\sum L^3$ has bounded mean |
| R8 | Lemma 8 | $Z$ contains $0$ and $\ell$, the zero set of $W-y$ does not. This changes two blocks by $C_Ns$, which is nothing after division by $\ell$ |
| R9 | Section 6, formula | $h$ is not smooth and has no compact support. Say: cut off at $\pm m$ and smooth it. The error is at most $\eta e^{-\lvert x\rvert}$, and $\mathbb P(\lvert W(0)-u_0(0)\rvert\le ma)\le C(m+1)a$ bounds its contribution by $C\eta$ |
| R10 | Section 10, $c_P$ | Replace the discussion by the result of section 5 above. "The value $0.95$ guessed there is above the prediction" should become: the correction is positive, and the plateau near $0.95$ is not the limit. Section 13 can name the isolated contacts as a candidate for the next term in P |
| R11 | bin-budget.md, section 8 | The guess $c_0\approx0.95$ needs a note. The value at $s=0.001$ is a mesh error |

R1 and R2 are repairs of an argument. R3 to R9 add a condition or a sentence. R10 and R11 are about numbers only.

## 7. Not checked

* The proofs behind (Q1) beyond the statements, definitions and the last step of MC, Theorem 3. They have two referee reports.
* Section 5 of mesh-excess.md and the Lean files.
* The simulations quoted in section 10 for $c_H$ and $\beta$.

# Second reading

Read: commit `6d0585c` of [limit-constants.md](../notes/limit-constants.md), the new parts only. These are section 6.1, section 14, section 15.1, and the passages changed for R1 to R9. For section 14 I also read the Lean statements `PhiLaw.low`, `needL`, `needed_sure`, `needL_top` and `priceP_order`. Nothing was built.

## 8. Verdict

| Part | Verdict |
|---|---|
| Section 6.1, Theorem P without the ground state | **Correct.** Three conditions should be written out (S1 to S3) |
| The remark at the end of 6.1 | **Correct** |
| Corollary A, parts 1 to 3 | **Correct**, they are the Lean theorems with (H) supplied |
| Corollary A, part 4 | **Correct**, one small omission (S4) |
| Corollaries B and C, section 14.4 | **Correct** |
| Repairs R1 to R9 | **All done, all correct** |
| Section 15.1, plan for Lean | **Sound in outline.** One lemma is missing (S5). P2 and P4 can be much shorter, see section 12 |

So Theorem P no longer depends on (Q1). It depends on Lemmas 1 to 8 and on the bounds (3) of bin-budget.md, which are in Lean.

## 9. Section 6.1

**The three inequalities.**

* *From above.* Lemma 1(a) holds with $\eta=F(K')-\inf F$, so $\inf(F+s|K|)\le F(K')+M_s(Z')$ for each path. With $F(K')\le\inf(F+s'|K|)+1$ this is the claim. The slack $1$ vanishes after division by $\ell$.
* *From below.* Lemma 1(b) for $K'$ at its own price. It gives the upper limit in $\ell$. The first step has a lower limit. These are the right sides: $\liminf a_\ell\le\limsup b_\ell+\limsup|a_\ell-b_\ell|$.
* *Sum.* $A(s)\le(\frac{s'}s)^{5/6}A(s')+s^{-5/6}\liminf\frac1\ell\mathbb EM_s(Z')$, and the last term is at most $A(s')+e(s)$. This is (6.1).

**Lemma 8 for this curve and both prices.** Yes. Lemma 8 is a bound for the mean of a supremum over all curves of energy at most $\Lambda\ell$. The curve $c'$ may depend on the whole path and on $s'$. Both prices are treated on the same path with the same curve, each by its own supremum. The constant $c^*$ is the same for both.

**Is the error free of $s'$?** Yes. The error at $s'$ is $\omega(N_0)+\omega(N_0,\sigma')$, and $\sigma'<\sigma$. $\omega(N_0)$ is a supremum over all $N\in[N_0,4N_0)$, so it does not matter that $N\ne N'$. $\tau$ is the least power of $4$ above $N_0\sigma$, so $\tau'\le\tau<4N_0\sigma$. Lemma 5 compares $T_\tau$ and $T_{\tau'}$ with an error $C\tau^{1/20}$ for every $\tau'\le\tau$. The number of scales between them does not enter, because the errors form a geometric series.

**Order of the limits.** $\ell\to\infty$ for fixed $s,s',N_0$. Then $s'\to0$ for fixed $s$, along a sequence with $A(s')\to\liminf A$. Then $s\to0$. This is consistent. $\sup_{\rho\le\sigma}\omega(N_0,\rho)\to0$ as $\sigma\to0$ for fixed $N_0$, so $N_0(s)\to\infty$ can be chosen slowly.

**The exceptional event.** Let $E$ be the event that the energy of $c'$ exceeds $4\ell$. The energy is at most $\sum_i(\frac1{12}+(\Delta_iW)^2+s')+1$, with mean at most $2.1\ell+1$. So $\mathbb P(E)\to0$ as $\ell\to\infty$. By (2.2)
$$\frac{s^{-5/6}}\ell\,\mathbb E[M_s(Z')1_E]\le3\Bigl(s^{-1/6}+\frac{s^{1/6}}\ell\Bigr)\mathbb P(E),$$
and the same with $s'$. For fixed $s'$ this tends to $0$. The bound is not uniform in $s'$, and it need not be, since $\ell\to\infty$ comes first.

**Hidden use of the ground state.** None. Lemma 1 is about one path. Lemmas 2 to 5 use the Markov property, Freedman's inequality and the class $\mathcal U$. Lemmas 6 and 7 are about a Brownian motion from a point. Lemma 8 uses only these. $X_0$, $c_0$, $K_0(W)$, stationarity and (Q5) first occur in section 5. (3) of bin-budget.md is proved with visited cells and does not use uniqueness. (Q2) is subadditivity.

**The remark.** Correct. (6.1) before the last step also gives $s'^{-5/6}\liminf_\ell\frac1\ell\mathbb EM_{s'}(Z')\ge A(s)-(\frac{s'}s)^{5/6}A(s')-e(s)$. So $s'^{-5/6}\frac1\ell\mathbb EM_{s'}(Z')\to c_P$ for upper and lower limits in $\ell$, and Lemma 8 turns this into the statement about $T_{\tau_0}$.

## 10. Section 14

**Corollary A, part 4.** (14.1) is right, with $b=(J\rho_s)^{3/2}$ and $\theta^{1/2}(f|f'|)^{2/3}=b$. With $r=\lambda\rho/\theta$ the bound of `PhiLaw.low` is $\kappa(\theta/\lambda)^{1/2}\tilde\rho^{-1/2}$. The constants add up: $\frac{c_H}\kappa+\frac12-\frac32\int_{D_m}\rho_s=\frac{c_H}\kappa-1+\frac32\int_{D_m^c}\rho_s$. The order of the limits is right: first $\lambda$, then $\kappa\to c_H$ ($M$ changes, but $\lambda\to\infty$ is already taken), then $m$, then $m_0$. The last step uses only $\int\rho_\lambda\le1=\int\rho_s$. S4 is the only gap.

**Corollary B.** $\sup_v(av^{5/6}-v)=\frac15(\frac56a)^6=\frac{5^5}{6^6}a^6$. The restriction to $v\le(C'Q)^6$ is right. $P'(s)\sim\frac56c_Ps^{-1/6}$ follows from concavity. $\frac56c_Pv_\lambda^{-1/6}\to1/Q$, and $\theta f^{1/6}=w$. $\int m_\lambda=\lambda$ needs a maximizer $t>0$, which bin-budget.md has.

**Corollary C.** $\delta^{1/5}\ell(\delta)\to(\frac{5^5}{6^6})^{1/5}a^{6/5}=5\cdot6^{-6/5}a^{6/5}$, and $5\cdot6^{-6/5}=0.582$. The number $0.47\pm0.04$ is right. `needL`, `needed_sure` and `needL_top` say what is used.

**Section 14.4.** The warnings are right and needed.

## 11. The repaired passages

* **R1.** The intervals $[e+4^{-i-1},e+4^{-i}+\nu]$ of one parity are disjoint, since $4^{-i-2}+\nu\le4^{-i-1}$ for $i+2\le J$. The step from $C_0(J-j_0)$ to $\frac14C_0(J-j_0)$ is right for large $J$. The probability is below $4^{-3J}$ for large $C_0$, because $J-j_0\ge J/2$. Correct.
* **R2.** $\delta_1$ with $p+\delta_1\in K_0$, and only bins between $k_i$ and $q$. Correct.
* **R3 to R5.** Integer length, $W(k_i)\le M_S$, dependence on $S$, penalties. Correct.
* **R6, R7, R8, R9.** Correct. In R9 the sum over $m$ is right.

## 12. The plan for Lean, and shorter ways

**Is the plan sound?** Yes, with one missing lemma. On a mesh of width $d$ the constant of the blocks depends on $d/\sigma$. The two prices share the mesh, so they have the constants $a_N(d/\sigma)$ and $a_N(d/\sigma')$. These are different, and the cancellation in 6.1 needs that they agree in the limit $d\to0$. This is not an invariance principle. Compare the zero sets of one walk on the meshes $\frac dn$ and $d$: they are close in the Hausdorff distance with high probability, by the argument for $E'_J$ in Lemma 8, and then (4.2) applies. Put this lemma into P1 or P2.

**Must $c^*$ be a limit?** Its *value* is not needed, and its existence comes free. Lemmas 6 and 7 can be replaced by an argument at deterministic times. No inverse local times, no strong Markov property and no Wald identity are needed. Here is the proof.

Let $K(z)=\mathbb E_zM_1(Z(B)\cap[0,N_1])$ and $a_{N_1}=N_1^{-1}\int K(z)\,dz$. Let $N=kN_1$ and start at $y=x\sqrt N$.

1. By Step 1 of Lemma 8 with $s=1$, $\mathcal M_N$ differs from the sum over the $k$ blocks by at most twice the number of visited blocks. This number has mean at most $C\sqrt k$. After division by $\sqrt N$ the error is $CN_1^{-1/2}$.
2. The mean of block $i\ge1$ is $\int\varphi_{iN_1}(z-y)K(z)\,dz$, with $\varphi_t$ the density of $N(0,t)$. Since $|\varphi_t'|\le C/t$, this is $\varphi_{iN_1}(y)N_1a_{N_1}$ up to $\frac C{iN_1}\int|z|K(z)\,dz\le\frac{C\sqrt{N_1}}i$. Here $K(z)\le C\sqrt{N_1}e^{-cz^2/N_1}$. Block $0$ gives at most $C\sqrt{N_1}$.
3. $\sum_{i<k}N_1\varphi_{iN_1}(y)=\sqrt N\,h(x)+O(\sqrt{N_1})$, because $t\mapsto\varphi_t(y)$ is unimodal.

Together
$$|m_N(x)-a_{N_1}h(x)|\le C\bigl(N_1^{-1/2}+(N_1/N)^{1/2}\log(2N/N_1)\bigr).\tag{S}$$
Take $x=0$ and let $N\to\infty$ for two values of $N_1$: $|a_{N_1}-a_{N_1'}|\le C(N_1^{-1/2}+N_1'^{-1/2})$. (If $N/N_1$ is not an integer, the last block is shorter and costs $O(\sqrt{N_1})$.) So $a_N$ converges, to $c^*$. With $N_1=\sqrt N$ this is Lemma 7 with the rate $N^{-1/4}\log N$. The factor $e^{-|x|}$ comes from the geometric mean of (S) and the bound $Ce^{-cx^2}$, with $\varepsilon_N$ replaced by its square root. Only the one-dimensional Gaussian densities at fixed times are used. On a mesh these are the laws of partial sums, which Lean has. The positivity of $c^*$ is not needed, since $c_P>0$ is `priceP_order`.

A small simulation agrees: $a_N=1.12(2),1.23(4),1.38(7),1.49(11)$ and $m_N(0)/h(0)=1.10,1.29,1.40,1.50$ for $N=4,16,64,256$. Both rise towards $1.566$.

**Is scaling alone enough?** On paper almost. If $s/s'=n^3$ with an integer $n$, one can take the same $N$ for both prices, and the block means are the same function $m_N$. Then nothing about different $N$ is needed. General $s'$ follow, since the ratios $(n+1)^3/n^3$ tend to $1$ and $P-C$ is monotone. But one still needs that $\sum_J\sqrt\tau m_N(x_J)$ and $a_NT_\tau$ are close, because $m_N$ is not a multiple of $h$. This is the content of (S). And (S) already gives the limit of $a_N$. So scaling saves nothing. On a mesh the scaling is not exact anyway.

**Can Lemma 2 be avoided?** I do not see how, and I think not in substance. $c'$ depends on the path at all scales down to $s'^{1/3}$, and $s'\to0$ while $s$ is fixed. The claim is that $T_\tau(c')$ and $T_{\tau'}(c')$ are close. A curve that is chosen after the path and has no regularity can violate this. So some bound over a class of curves is needed. Independence does not help directly: a curve that depends only on a coarse mesh is close to $c'$ in height, but the local time at $0$ is not continuous in the curve without a uniform bound. The rigidity theorem has the same defect.

But the way from Lemma 2 to Lemma 8 can be shorter.

* *Work on $[0,\ell]$ directly.* For Theorem P only $\limsup_\ell\frac1\ell\mathbb E$ is needed, with $\tau$, $\tau'$, $\delta$, $N$ fixed. Between $\tau_1$ and $\tau'$ there are finitely many scales. So it is enough that each scale has a probability of failure that tends to $0$ as $\ell\to\infty$. On the failure event use the trivial bound $T_\tau\le\ell\tau^{-1/2}$. Then Lemma 4, Hölder's inequality and all moments in Lemma 3 are not needed. The count of leaves is the same with $\ell$ as a factor: at most $\ell+C\Lambda\ell w/\varrho^2$ leaves of length $w\le1$, and at most $\Lambda\ell/\delta^2$ bad ones. Take $\max(S^*_\tau,\ell)$ in place of $S^*_\tau$.
* *What changes in Lemma 2.* The event $\Omega$ fails on long intervals. Instead leave out the leaves on which the oscillation of $W$ exceeds $a\sqrt w$. A union over the dyadic intervals shows that their blocks contribute at most $C_q\ell\tau^q$ in the mean. The levels must be coded relative to $W(t_I)$, so that no $\log\ell$ enters. This is allowed: $W(t_I)$ is known at the start of the leaf, so the terms are still martingale differences. Code the leaves as subtrees of the $\ell$ dyadic trees. The number of lists is then $e^{Ca\,n}$ with $n$ proportional to $\ell$.

I checked this variant only as a sketch.

*An alternative that I do not recommend.* On a mesh $K'$ is an exact minimizer, also with the price, so $|\kappa_i|\le\frac12\lambda_i$ and the slopes of $c'$ have total variation at most $\ell$. Lines in place of constants then need only $C\ell(\delta^2\tau)^{-1/4}$ leaves, without the notion of an active leaf. The gain is still $\tau^{1/8}$. But the slopes must be listed too, and each $D_J$ gets a drift. `Count/Active` and `Count/LeafSum` already have the version with constants as a model.

**Effect on the table.** These are guesses, like those in the note.

| | Change | Lines before | Lines after | Risk |
|---|---|--:|--:|---|
| P1 | plus the comparison of two meshes | 700 | 900 | medium |
| P2 | (S) in place of Lemmas 6 and 7 | 1200 | 500 | medium |
| P3 | on $[0,\ell]$, relative levels | 1200 | 1300 | **high** |
| P4 | no moments, no Lemma 4 | 900 | 400 | low |
| P5 | unchanged | 900 | 900 | medium |
| P6 | unchanged | 400 | 400 | low |

The sum falls from 5300 to about 4400 lines. The main gain is that only P3 is of high risk. The order proposed in the note (first `PriceLaw` with Corollaries B and C, then Theorem P) is right.

## 13. Needed changes

| # | Where | Change |
|---|---|---|
| S1 | 6.1, comparison | Write the bound for the exceptional event: the terms are at most $3(s^{-1/6}+s'^{-1/6})\mathbb P(E)+o(1)$, and $\mathbb P(E)\to0$ as $\ell\to\infty$ for fixed $s,s'$. "As in the proof above" hides that this is not uniform in $s'$ |
| S2 | 6.1, $e(s)$ | Say that $s$ must be so small that $4N_0\sigma\le1$, since $\tau\le1$ in Lemma 8. (6.1) is used for small $s$ only |
| S3 | 6.1 | Say that $\tau'\le\tau$, and that $\omega(N_0)$ is a supremum over $N\in[N_0,4N_0)$, so $N\ne N'$ does no harm |
| S4 | 14.1, part 4 | "$\tilde\rho-\rho_\lambda\to0$ uniformly" does not give that $\tilde\rho/\rho_s-\rho_\lambda/\rho_s\to0$ uniformly, where $\rho_s$ is small. Add: the set $\{\rho_s<\eta\}$ has $\rho_s$-measure at most $\eta$. Leave it out and let $\eta\to0$ at the end |
| S5 | 15.1, P1 or P2 | Add the lemma that $a_N(d/\sigma)$ has a limit as $d\to0$, by comparing two meshes on one path |
| S6 | 15.1 | Consider (S) and the direct work on $[0,\ell]$. (S) can also replace Lemmas 6 and 7 in the note itself |
| S7 | Status table | Section 6.1, section 14 and the repairs now have a second reader |

S1 to S4 are sentences. No argument has to be replaced.

**Not checked in this reading:** section 15.2, except that I agree with its first claim: the trick of 6.1 gives nothing for Theorem H.
