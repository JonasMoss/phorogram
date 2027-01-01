# Referee report on price-law-lean.md

Read: [price-law-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/price-law-lean.md) completely (commit 519a489), and in [limit-constants.md](../notes/limit-constants.md) the new Lemmas 6 and 7 with (3.1) and (4.1). I worked through every step and every constant by hand. A small program tested A4, A5, Lemma E(b) and the constants of $h$ (section 6). I built nothing in Lean. I compared the names used in section 5 of the note with the statements in `oracle/lean`.

## 1. Verdict

**The proof is correct.** I found no false lemma. $s^{-5/6}(P(s)-C)$ has a limit, and the limit follows from the pairs $s=n^3s'$, $n=q4^k$, and the monotonicity of $P$. The order of the quantifiers is right. Nothing in continuous time is left.

There are three small errors in proofs or probabilities (section 3). All have repairs of one line. Several statements are too vague for Lean as they stand (section 4). **The most important point** is there: "outside an event, for all curves" in Lemmas B, C and F must become an explicit measurable set, fixed before the curves are quantified.

| Part | Verdict | Remark |
|---|---|---|
| Section 1, $h$, (1.1), (1.2) | **Correct** | One proof is missing: $h\le e^{-\lvert x\rvert}$ (E1) |
| A1, A2, A3 | **Correct** | The cross term in A3 vanishes exactly |
| A4 | **Correct** | The lower half holds with $0$ in place of $-2sV$, with a shorter proof (section 5) |
| A5 | **Correct** | The map to the nearest point must be monotone (L8) |
| B1, B2 | **Correct** | B1 needs measurability of $X$ as a hypothesis (L2) |
| B3 | **Correct up to a factor 2** | E2 |
| **B** | **Correct** | See 2.1 |
| C | **Correct** | One case of (b) is not mentioned (E3) |
| D | **Correct** | $30.1\le31$, $20.8\le21$, geometric mean $121\le123$ |
| **E**, (4.1) | **Correct** | See 2.2 |
| **F** | **Correct** | See 2.3. One condition on $\delta$ is missing in the list (L6) |
| G and the limit | **Correct** | See 2.4 |
| limit-constants, Lemmas 6 and 7 | **Correct** | See 2.5 |

## 2. The points that were asked

### 2.1 Lemma B

* *Lists.* The set of lists depends only on $\ell,\tau,\delta,A_0,\Lambda$. The path does not enter. So the union bound is allowed.
* *Levels relative to $W(t_I)$.* The height in block $J\subset I$ is $W(t_J)-W(t_I)-z_I\varrho$. It is a function of the increments between $t_I$ and $t_J$, which are earlier. So B1 applies.
* *Trees up to length about 1.* $w_{\rm top}\ge\frac14$ gives $\ell/w\le16\ell w$. So the top length satisfies the same count as the others. A tree that stops at a small length would break this. The note says so, and it is right.
* *The count (2)* uses $T_w\le A_0\ell$ at the length $w$ of the leaf, always in the same tree. $4a\sqrt w$ is right, since $w\ge\tau$ and $\delta\le\frac12$.
* *Inactive leaves.* A block is counted once if it lies in a wild leaf or is itself wild. B3 counts with multiplicity, so it covers both.
* *$\theta$ is fixed in advance.* $q$ and $H$ depend only on $A_0$, not on the path. Outside the bad event the true $\sum\mu_J$ is at most $q$, so $\theta b\sum\mu_J+H/\theta\le2\sqrt{Hbq}$.
* *Constants.* $17^{1/3}35^{2/3}=27.5\le28$. $q$ needs $25e=68$ and has 185. (iii) needs the factor $4.24$ and has 5. The last constant is $762\le800$.

### 2.2 Lemma E

* *$U$ leaves $J'$.* Then an end of $J'$ lies between $x$ and the contact. It belongs to both sets. This is enough.
* *Near the end of $J$.* If $U\not\subset J$, the right end of $J'$ is within $2\kappa$ of $x$. This is enough. $2\kappa+\rho\sigma\le\eta\sigma$ needs $\rho\le\eta/2$. The divisibility gives $\rho\le\eta/8$.
* *Restart.* $\{x=x_G\}$ depends on steps up to $x$, and $D_x$ on later steps. The union over $x$ costs nothing, since the events $\{x=x_G\}$ are disjoint for one $G$.
* *$p_0$.* $\mathbb P(U_i)\ge0.124\ge\frac19$, $\mathbb P(V_i^c)\le8/q_0$, and $\sqrt{\theta_k}\ge6b$ is $\delta^2\le\eta/(1152RNq_0^k)$. All right.
* Part (b) does not use condition (2) of the event. Only (a) does.
* (4.1): $3.3\sqrt2\le5$ and $27.2\le28$. The constant does not depend on $N$ or $R$ if $\delta\le1/(2\sqrt R)$.

### 2.3 Lemma F

* $\mathcal R$ contains $\Lambda,A_0,B,\tau,\delta$ and $B=28+\sqrt RN^{5/2}$. So it does not depend on $\rho$ or $j$. $s_0$ does not either. This is necessary, because in section 5 $\rho\to0$ and $j=n\to\infty$ come after the choice of $s_0$.
* $A_0$ depends only on $\Lambda$, and $2000A_0$ is independent of $N$ and $R$ ($25e\cdot28=1903$). So $N$ can be chosen in step 1.
* The choice $N,R\to\eta\to p_*\to\delta\to\rho_0,p_0,s_0$ has no circle.
* Step 1 speaks only of good leaves. The visited blocks in bad leaves are at most $R$ for each $J$, and step 5 covers them. One sentence should say so.

### 2.4 The pairs and the limit

**The same constant, exactly.** Take $d=\rho\sigma'$. For $s'$ the coarse mesh is $d$ ($j=1$). For $s$ it is $nd=\rho\sigma$ ($j=n$). $m_N(x)$ is a statement about a walk with steps of variance $\rho$ in units of $\sigma$. So it depends on $N$ and $\rho$ only. $N$ and $R$ depend on $\varepsilon$ only and are the same for both prices. So both prices have the same number $a_N(\rho)$. No limit of $a_N(\rho)$ is needed, neither in $\rho$ nor in $N$. My earlier point S5 (comparison of two meshes) is not needed.

**(5.1).** $\tau/q=4^k\tau'$ is a length of $\mathcal T_{\tau'}$ below $\frac14$, and a multiple of $d$. So C(c) and C(b) fit together. (5.1) is multiplied by $a_N(\rho)\le31$ in Lemma G. So it must be made small after this factor. The bound 31 is uniform in $\rho$, so this is only wording.

**Lemma G.** The two pathwise bounds do not contain $\pi'$. So no measurable choice is needed. For fixed $s,s'$ the bad event has a contribution that is bounded per unit length times a probability that tends to $0$. $\mathbb Er/\ell\to0$ by $\zeta$, then $\theta$, then $d$, for fixed $n$. The factor $n^{5/2}$ in front of $r$ does no harm, since $n$ is fixed there.

**All pairs.** $s\le\bar s\le(1+\frac1Q)^3s\le\frac{27}8s\le s_0$. The factor in $A(s)\le(\bar s/s)^{5/6}A(\bar s)$ is at most $(1+\frac1Q)^{5/2}$. The order is: fix $\varepsilon,Q$; fix $s\le s_0/8$; let $s'\to0$ along a sequence for $\liminf A$, so $n\to\infty$; then $\limsup$ over $s$; then $\varepsilon\to0$, $Q\to\infty$. The number $s_0(\varepsilon,Q)$ does not depend on $s'$. This is the point on which all depends, and it holds. $\liminf A$ is finite by `priceP_order`.

The Lean statements `priceP_mul_le`, `priceP_zero`, `priceP_mono`, `priceRisk_near`, `priceP_order`, `PriceLaw.pos` say what the note uses. `priceRisk_near` gives $\delta_0$ and $L$ for a fixed price, uniformly in the mesh. This fits the order $\ell\to\infty$, then $d\to0$.

**Finite sums.** All random quantities are functions of finitely many Gaussians. The objects that are not finite sums are $h$, $m_N$ as functions on $\mathbb R$, the one-dimensional integral $a_N(\rho)=\int m_N$, and the normal densities $\varphi_i$ in Lemma D. They need measurability and integrability of $m_N$. This is small, but it is not in the table.

### 2.5 Lemmas 6 and 7 of limit-constants.md

Correct. $\int\psi=0$ and $|\varphi_i'|\le C/i$ give the sum $1+\log R$. After division by $\sqrt{RN_1}$ this is (S). The case $N/N_1\notin\mathbb N$ is right. The limit follows from (S) at $x=0$, since $h(0)>0$. Positivity is right: gaps longer than 3 that begin in different unit intervals are different. The sum over $i$ should stop at about $N-7$, so that the gap ends before $N$. Lemma 7 is (S) with $N_1=\sqrt N$ and a geometric mean. (4.1) is still stated in section 4 there. One sentence is missing: (3.1) is stated for four parts, and Lemma 6 uses it for $R$ parts. The same telescoping sum proves it.

## 3. Errors with repairs

| # | Where | Error | Repair |
|---|---|---|---|
| E1 | Section 1, first bullet | $h(x)\le e^{-\lvert x\rvert}$ is true (the largest value of $h(x)e^{\lvert x\rvert}$ is $h(0)=0.80$), but it does not follow "at once". $e^{-x^2/2}\le e^{-\lvert x\rvert}$ is false for $0<\lvert x\rvert<2$ | Put $k(x)=(1+x)\bar\Phi(x)-\varphi(x)$ for $x\ge0$. Then $k'=\bar\Phi-\varphi$, $k'(0)>0$, and $k''=(x-1)\varphi$. So $k'$ is first positive and then negative, and $k(0)>0$, $k(\infty)=0$. Hence $k\ge0$, that is $h'+h\le0$, and $h(x)\le h(0)e^{-x}$. A cheaper way: $h(x)=2\int_0^\infty t\varphi(x+t)dt\le h(0)e^{-x^2/2}\le1.32\,e^{-\lvert x\rvert}$. Then use the constant 2, and $B=2\sqrt q$ in Lemma C |
| E2 | B3, and $\mathbb P(\mathcal B)$ in Lemma B | B1 is two-sided and gives $2e^{-H}$. The note states $e^{-\ell\tau^2/2L}$ | Write $2e^{-\ell\tau^2/2L}$ in both places. Or state B1 one-sided and use it twice. Nothing later changes |
| E3 | Lemma C(b) | The proof sums the steps from $w_*$ down. (b) is also claimed for $w>w_*$ | For $w\ge\tau_1$, (a) gives $\lvert T_{w'}-T_w\rvert\le A_0\ell\le A_0\tau_1^{-1/20}w^{1/20}\ell$. Take $C_\Lambda\ge A_0\tau_1^{-1/20}$ |

Also in Lemma C: $\delta=\tau^{1/20}\le\frac12$ needs $\tau\le2^{-20}$. This is a condition on $\tau_1$ and should be named. The note states only $\tau_1\le\frac1{16}$.

## 4. Statements that must change before Lean

* **L1 (events and curves).** In B, C and F define the bad event as a measurable set $\mathcal B\subset\Omega$ *before* the curves. In B it is the union, over the finite set of lists, of the events of B1, and of the event of B3. In C it is a finite union over the scales. In F it is the union of the events of C and of three events of B. Then state: for $\omega\notin\mathcal B$, for all $u$ with energy at most $\Lambda\ell$, the bound holds. Do not define the event by "for all curves the bound holds". This set is an uncountable intersection, and its measurability is an extra task.
* **L2 (B1 and B).** $X$ must be jointly measurable in $(\omega,z)$, as a hypothesis. Then $\mu$ is measurable. The three functionals $X^M,X^V,X^E$ and the chain functional must be shown to satisfy it. $X^M$ is a minimum over finitely many subsets, with finitely many cases for the set of contacts.
* **L3 (lengths as integers).** State all lengths in cells: $\sigma=pj$ cells, a block $J'$ has $Npj$ cells, a block $J$ has $RNpj$, a tree length has $4^iRNpj$. The hypotheses are divisibilities. $\ell$ must be a multiple of both top lengths and of $\lceil1/d\rceil d$. In C(c) $\tau/q$ must be a multiple of $d$. In (2.2) $\sigma$ must be a multiple of $d$.
* **L4 (probabilities).** Replace "probability tends to $0$ as $\ell\to\infty$" by an explicit bound, for example $\sum_w(2e^{-\ell}+2e^{-\ell w^2/2L_w})$ over the lengths of the tree. It does not depend on $d$. If you prefer a limit, write $\forall\epsilon\,\exists\ell_0\,\forall\ell\ge\ell_0$, for fixed $s,\rho,j$.
* **L5 (Lemma E).** Assume $1/\eta\in\mathbb N$. Give $p_0=8q_0^k/\eta$ as a number, and $\rho_0$ as a function of $\delta$ and $p_*$. State (b) for functions $u$ with $|u-v|\le b$ on all mesh points of $J$ *including the right end*. So the leaf in Lemma B must be closed, and $|u-v_u|\le2\varrho$ must be stated at its right end too. The proof gives this.
* **L6 (Lemma F).** Quantifiers: $\forall\varepsilon\,\exists N,R,\rho_0,p_0,s_0\,\forall\rho,s,j$. The numbers $N,R,p_0,\rho_0,s_0$ must stand before $s,\rho,j$. Add $\delta\le1/(2\sqrt R)$ to the conditions on $\delta$.
* **L7 (Lemma C).** $\tau_1$, $A_0$ and $C_\Lambda$ must stand before $q,\tau,d,\ell$. C(b) should be for all $w'\le w$ in the tree, with E3.
* **L8 (A5).** The nearest point must be chosen by a fixed rule (say the left one in a tie). Then the map is monotone and keeps the ends. The image of $K$ can have fewer points. This only helps.
* **L9 (Lemma G).** Fix a measurable set $G_0\subset\mathcal G$, as the complement of the bad events intersected with $\{\mathrm{opt}_{s'}\le\Lambda\ell\}$. `optP_measurable` gives the last set. The accuracy of (5.1) is $\varepsilon/(4\cdot31)$.
* **L10 (constants).** Keep only these explicit or uniform: $A_0$ depends on $\Lambda$ only; the 28 in (4.1); the bound for $a_N(\rho)$; the exponents. Let all other constants be existential.

A form of Lemma B that fits:

> For $\Lambda,A_0,B\ge1$ and $\tau,\delta$ with (iii) and $\delta\in[\tau,\frac12]$, for each jointly measurable $X$ with (i) and (ii), and each $\ell$ (a multiple of $w_{\rm top}$), there is a measurable $\mathcal B$ with $\mathbb P(\mathcal B)\le2e^{-\ell}+2e^{-\ell\tau^2/2L}$ such that for all $\omega\notin\mathcal B$: if $T_w(u)\le A_0\ell$ for all curves $u$ and all $w$ of the tree, then for all curves $u$ the sum over the good leaves of $u$ is at most $\mathcal R\ell$.

The condition on $T_w$ stands inside, after $\omega$. This is what Lemma C needs for its induction over the scales.

## 5. A shorter route

I see no route that is much shorter than 4800 lines.

* *Lemmas B and C are needed.* $c'$ is chosen after the path and depends on it at all scales down to $\sigma'$. Some bound for all curves at all scales between $\sigma'$ and $\sigma$ is needed.
* *Only $n=4^k$.* This removes C(c), but gives a limit only along $s\,64^{-k}$. Monotonicity and concavity of $P$ then leave a constant factor. The general $q$ is cheap, because the step in Lemma C is the same.
* *Only coarse contacts of $c'$ in A2.* This would remove $j$ from Lemma E. It fails, because the coarse contacts can miss knots of $\pi'$. Then $\mathrm{cub}\,Z'\le\mathrm{cub}\,\pi'$ is lost.
* *(S) or a limit of $a_N(\rho)$.* This would bring back the comparison of two meshes.
* *The existing Lean files* (`Count/ListedTail`, `Count/Active`, `GridCounts/Visited`) treat Poisson paths or fixed widths. They are models, not lemmas to call.

Smaller savings:

* **A4, lower half.** In fact $0\le M_s(Z)-s-\sum_JM_J\le2sV$. For an optimal $K\subset Z$ use $(K\cap J)\cup\{p_J,q_J\}$ in each block. The points $f_J,l_J$ are not needed. The inner points of the sets add up to at most those of $K$. For the cubes: if $g\subset I$ are intervals, then $|I\cap J|^2-|g\cap J|^2\le|I|^2-|g|^2$, since both the difference and the sum of the lengths become smaller. Use this in each cell. The test in section 6 agrees.
* **One abstract Lemma B** with $X$ as a variable, used four times: the chain, $X^M$, $X^V$, $X^E$. The note is already written this way. Keep the thinning functional out of it.
* **Existential constants** (L10).

The estimate of 4500 to 7500 lines is plausible to me. This is a guess too. I would start with the statements of B, C and F with L1 to L7, and prove the limit from F, C and A2, A3 first. This part is short, and it tests the order of the quantifiers.

## 6. Checks by program

One short Python program with random examples. It is a test, not a proof.

| Test | Cases | Result |
|---|--:|---|
| A4, (2.1) | 6000 | No violation. $(M_s(Z)-s-\sum M_J)/(sV)$ lies between $0$ and $1.73$ |
| A5 | up to 20000 | $\lvert M_s(Y)-M_s(Y')\rvert\le0.49\,N^2\eta s$. The claim is $4N^3\eta s$ |
| E(b), with blocks $J'\subset J$, $j\le3$ | 5449 with a near cell and without $E'_J$ | No violation. The largest distance was $0.45\,(2\kappa+\rho\sigma)$ |
| $h$ | grid on $[0,8]$ | $\max h(x)e^{\lvert x\rvert}=h(0)=0.798$, $h(1)=0.1666>\frac17$, the constant in (1.2) is $24.97\le25$ |
