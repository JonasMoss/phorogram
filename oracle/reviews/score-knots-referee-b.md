# Referee report B on score-knots.md: sections 0, 3, 4, 6, 7

Read: [score-knots.md](../notes/score-knots.md), sections 0, 3, 4, 6, 7, and the statements of sections 2 and 5. Also Lemma A1 of [grid-general.md](../notes/grid-general.md), the Lemma of [any-knots.md](../notes/any-knots.md), and the Lean file `GeneralPilot/Spline.lean`. Every step was rederived by hand. Numerical checks are in section 5.

**Verdict.** Theorem 5 is correct as stated, for all locally regular sets at once. Corollaries 6, 8, 9, Lemmas 7, 10, Proposition 12 and Theorem 13 are correct, with one missing hypothesis in Proposition 12(a). I found no fatal error. Four steps of proofs have a small gap (B1 to B4). Each repair is a few lines and is written out below. No constant or exponent in a statement changes.

**Section 7 has an error in the numbers, not in the formula.** The four printed limits are too high by $0.008$ to $0.020$, because $\varphi$ is interpolated linearly in $\log r$ between 18 values. The rest of the gap is an effect of finite $n$ of size about $\int f^2/T=1.88/T$. With both corrections formula and simulation agree within $0.006$ at $n=10^6$ (section 3).

## 1. Verdicts

| Part | Verdict | What was checked |
|---|---|---|
| Scaling, (M1), (M2) | **Correct** | $nE^2/\lvert I\rvert=TZ^2/w$ after division by $T$. Doob in $L^4$ with the fourth central moment $\le3(np)^2+np$. $N_t-nF_t$ is itself a martingale in the Poisson case. $\lvert I\rvert>0$ in (M2) |
| Poisson comparison | **Correct** | $\Pr({\rm Poi}(n)=n)\ge1/(K\sqrt n)$ for probabilities. For means see 2.5 |
| Facts on $\varphi$ | **Quoted correctly** | $\varphi(r)=C(1/r)$, $r=s(b/a^2)^{1/3}$ |
| Reduction to $k$ phases | **Correct** | $\tau$ becomes $2\tau$, and $2\tau\le\delta/16$ because $\tau\le1/(32K_0)$ |
| Lemma 5.1 | **Correct** | See 2.1 |
| Lemma 5.2 | **Correct** | See 2.2 |
| Lemma 5.3 | **Correct** | See 2.3 |
| Lemma 5.4 | **Correct**, one reason missing (B2) | |
| 3.2, proof of (i) | **Correct**, one reason missing (B1) | See 2.4 |
| 3.3, proof of (ii) | **Correct**, one term missing (B3) | See 2.5 |
| 3.4, proof of (iii) | **Correct** | $\mathbb E(U_n^0)^2\le K$, and $\mathbb E\lvert X-R\rvert=\mathbb E(X-R)+2\mathbb E(R-X)^+$ |
| Corollary 6 | **Correct** | $\lvert S\rvert-1$ gaps. $1/(T\lvert I_S\rvert)\to s$ in measure, then Fatou. The new density is positive |
| Lemma 7 | **Correct** | Atoms, repeated quantiles, and the ends $0$ and $1$: $\hat\nu((p,p'))\le\frac1G\le\hat\nu([p,p'])$ holds in all cases |
| Corollary 8 | **Correct** | $\lvert\hat g_+-f\rvert\le\lvert\hat g-f\rvert$. Where $ff'=0$ the density is $\varepsilon$ |
| Corollary 9 | **Correct** | Only observations with $f(X_i)>0$ occur. Cell variance $K^2\sup f\,h/(nT)$ |
| Lemma 10(a) | **Correct** | See 2.6. It gives $L^2$ convergence of $\hat g'$, so also in $L^1$ |
| Lemma 10(b) | **Correct** | See 2.6 |
| Remarks after Lemma 10 | **Correct** | $\frac34\lvert\sigma\rvert^{-1/3}\lvert\Delta\hat g^{4/3}\rvert$. $3-\frac{2\alpha+1}{\alpha+1}=1+\frac1{\alpha+1}$. $e^{-1/x}$ gives $x^{-4/3}$ |
| Proposition 12(a) | **Correct**, a hypothesis missing (B5) | |
| Proposition 12(b) | **Correct** | Hölder with exponents $3$, $\frac32$. In the example $f'^2/f\le K\lvert x\rvert^{-5/4}$ and $\lvert f'\rvert^{2/3}\ge c'\lvert x\rvert^{-5/6}\lvert\cos x\rvert^{2/3}-K\lvert x\rvert^{-3/2}$ |
| Theorem 13 | **Correct**, one sentence missing (B4) | See 2.7 |
| Theorem 11 on the line | **Correct**, too short (P7) | |
| Section 7 | **Limits wrong in the second decimal** (N1) | See section 3 |

## 2. The delicate steps

### 2.1 Lemma 5.1

* *Points that are dropped.* Suppose $y_{i'}<y_i\le\tau$, and $y_{i'}$ has a partner $\gamma$. Then $\gamma\le y_i$ gives $y_i-\gamma\le\tau$, and $\gamma>y_i$ is closer to $y_i$ than to $y_{i'}$. So $y_i$ has the partner too. Hence the dropped points form an initial and a final piece of the chain, and the first new step is covered up to $2\tau$ by one old step. The note uses this without saying it (P1).
* *Constants.* $w\ge\delta-2\tau\ge\frac78\delta$. $w'\ge\delta$, so $w/w'\le1+2\tau/\delta$. $(w+2\tau)^3\le(1+\varkappa)w^3+K\varkappa^{-2}\tau^3$ follows from convexity. Each old step is used once.
* *(b)* A lattice point farther than $\tau$ from both ends has a partner in $t$. Partners are distinct and in order since $\delta>2\tau$.

### 2.2 Lemma 5.2

$\mathbb E(X-c)^-\le\mathbb E(X-c)^+$ because $\mathbb EX\ge c$. This gives convergence in $L^1$ from the upper bound alone. The number $k$ of phases is fixed when $q\to\infty$, so sums over $j$ of terms $o(q)$ are harmless. The cases $a=0$ and $b=0$ are included.

### 2.3 Lemma 5.3, uniform in $S$

* The sets $\mathcal J_n$ use $s$ and $f$ only. $S$ enters through $D_S$ only, and $\lvert D_S\rvert\le\eta$ is the same for all $S$. So the total length of the blocks that are not matched is at most $\eta/\eta_1$ for every $S$. This is the point where uniformity is needed, and it holds.
* $l_1\le2\eta_1q$ and $r_m\ge q-2\eta_1q$, because the parts of the block before $l_1$ and after $r_m$ contain no normal point.
* The count $m\le2K_0q+2$ follows from gap lengths at least $\frac3{4K_0}$. The drift is $\tau'=(m+1)(\zeta+2\eta_1q)$. It can be made small after $K_0,\tau,q$ are fixed. So the order $K_0,\tau,q,\eta_1,\vartheta,\eta$ is right.
* The missing lattice points $r_1-2\delta_J$ and $r_1+m\delta_J$ lie outside $[0,q]$ because $\delta_J\ge1/K_0>4\tau'$.

### 2.4 The lower bound

* *The supremum over $S$.* $\Lambda_J$ and $L_n^-$ do not depend on $S$. (3.1) is a pathwise inequality for all $S$ with (R1). The cost of bad blocks is bounded by $q^2\omega(\vartheta)$, which is not random. So no probability is taken for a fixed $S$ anywhere.
* *The maximum over phases.* For one phase the windows are disjoint ($4\tau<\delta_J$), so under the Poisson law the terms are independent. $\mathbb E\max_j\lvert S_j\rvert\le(\sum_j\operatorname{Var}S_j)^{1/2}\le(kK_f(q/\delta_J+1))^{1/2}=o(q)$. The first term is $K_f\tau(q/\delta_J+1)$. This gives (3.2) with $\delta^{-2}$. Since $\delta(x)\ge1/K_0$ and $K_0,\varkappa$ are chosen before $\tau$, the error tends to zero.
* *The cut.* $[(X-{\rm err})/c]^+\le X\le n\,{\rm bias}(Q_J)$ for $c\ge1$, so the cut is not active. Hoeffding needs the upper bound $q^3K_0$, which it gives.
* *From Poisson to the sample.* The failure probability $e^{-cT}$ beats $K\sqrt n$. The mean of $L_n^-$ is needed under the Poisson law only.

### 2.5 The upper bound

* *Crude cost.* An integer multiple of $1/s\le A$ lies in $[A,2A]$, so $\kappa(x,s)\le\frac{A^2f'^2}3+\frac{2f}A$. A bin of length at most $6A$ that starts in cell $i$ lies in $\widetilde W_i$. The bias is at most $T^3(6A/T)^2\int f'^2$.
* *The chain exists for every $S$.* All joining lengths are in $[2A,6A]$. The partners of $\gamma^\pm$ are in $[A,3A]$ and $[q-3A,q-A]$, because $\delta_J\le A$ and $2\tau<\frac A2$.
* *Bad blocks that depend on $S$.* Any choice of $m$ cells costs at most $(m\sum_i\Xi_i^2)^{1/2}$. The right side does not depend on the choice. Its mean is at most $(mK_fT/A)^{1/2}\le K_f\sqrt\vartheta\,T$.
* *Means under the sample law.* The claim in brackets is right. The ratio of the two laws of the configuration in a set of mass $p\le\frac12$ is $\Pr({\rm Poi}(n(1-p))=n-k)/\Pr({\rm Poi}(n)=n)\le K$.
* *Order of limits.* The majorant $36A^2\frac Tq\int_{Q_J}f'^2+K_f$ converges in $L^1$ to a limit free of $q$. So both applications of the reversed Fatou lemma are allowed.

### 2.6 The cross-validated spline

* `cvSpline_risk` gives $T^2\,\mathbb E\lVert\hat g-f\rVert_2^2\to0$ with $2^j\le T$. By `cvSpline_eq` the pilot is the selected spline itself on $[0,1]$. So the hypotheses of Lemma 10 hold with $c_0=1$.
* The spaces of the levels are nested, closed and finite dimensional. So a fixed level that does not contain $f$ is chosen with probability tending to zero. Then $h\to0$ in probability, or $f$ is linear on the chosen cells.
* *First term of the slope error:* $\frac Kh\lVert\hat g-f\rVert_2\le\frac K{c_0}T\lVert\hat g-f\rVert_2\to0$. The bound $h\ge c_0/T$ is needed exactly here. So $\lVert\hat g'-f'\rVert_1\to0$ follows from what is proved.
* *Negative or small $\hat g$.* In Corollary 8 only $\hat g_+$ is used and nothing is divided. In (b) $\max(\hat g,\kappa_n)\ge\frac12\max(f,\kappa_n)$ holds if $\lVert\hat g-f\rVert_\infty\le\kappa_n/2$, which has probability tending to one because $\sqrt T\,\lVert\hat g-f\rVert_\infty\to0$.
* *Exponents in (b):* $\operatorname{Var}(A_c)/\lvert c\rvert^2\le\kappa_n^{-1/3}/(n\lvert c\rvert)\le KT^{1/6-2}$. To the power $\frac34$ this is $T^{-11/8}$, times $\log T$ levels.

### 2.7 The line

| density | $\lvert f'/f\rvert^{2/3}$ for large $\lvert x\rvert$ | $\int\lvert f'/f\rvert^{2/3}$ | $\int(1+\lvert x\rvert)^4f'^2$ |
|---|---|---|---|
| normal | $\lvert x\rvert^{2/3}$ | $\infty$ | finite |
| Laplace | $1$ | $\infty$ | finite |
| $t_\nu$ | $c\lvert x\rvert^{-2/3}$ | $\infty$ | integrand $\sim\lvert x\rvert^{-2\nu}$, finite iff $\nu>\frac12$ |

* The condition gives $\int\lvert f'\rvert<\infty$ (weight $(1+\lvert x\rvert)^{-4}$) and $\int\lvert f'\rvert^{2/3}<\infty$ (weight $(1+\lvert x\rvert)^{-2}$). Both weights are integrable.
* *Shells.* $\tau\ge2^{-2i-5}$ on $D_i$, so a gap has local length at most $\frac{32\cdot4^i}{\varepsilon\lambda}(1+o(1))\le\ell_i$. This also holds for the gap after the last quantile. $\ell_i^2=C_0^216^i\le C_0^2(1+x)^4$. Dividing the variance by $\ell_i\ge C_0$ leaves $P(D_i)$. All bounds are pathwise in windows that do not depend on $\hat\rho^*$.
* *Beyond.* $\int_b^\infty\frac{dx}{3(1+x)^3}\le\frac1{6b^2}$, and $b\ge T/(8C_0)$. So the bias is at most $KC_0^2m(b)T=o(T)$.
* $K'$ depends on $\varepsilon\lambda$ and not on $K$.

## 3. Section 7: where the gap comes from

The script that made the table is not in the repository. A script with the same settings and the same table layout is in the scratch folder (`scount-blocks/score/rules.py`). I read that one.

**N1. The printed limits are wrong.** The script interpolates `phi.txt` linearly in $\log r$. $\varphi$ is steep and convex there. At $r=0.32$ this gives $1.232$, and the true value is about $1.134$. The nodes there are $0.25$ and $0.4$. For the uniform grid with $G/T=2$ the places with $r<0.55$ carry $65\%$ of the risk. I computed $\varphi$ at 43 values of $r\in[0.1,145]$, with standard error below $0.0005$ for $r\le9$ and without end effects, and used a cubic spline in $\log\varphi$.

**N2. The finite $n$ effect.** For a fixed partition the variance part of $n^{2/3}\,\mathbb EL$ is $T^{-1}\sum_IP(I)(1-P(I))/\lvert I\rvert$. Under the Poisson law it is $T^{-1}\sum_IP(I)/\lvert I\rvert$. So the fixed number of observations lowers the mean by exactly $T^{-1}\sum_IP(I)^2/\lvert I\rvert\approx T^{-1}\int f^2$. Here $\int f^2=1.884$. This is the deficit $1/T$ of grid-general.md, section 2.3, for a density that is concentrated. Under the Poisson law it is absent, and the simulation confirms this.

Own simulation, exact dynamic program, standard errors $0.0005$ to $0.0015$:

| $G/T$, placement | limit in the note | limit, corrected | $n=10^6$, note | $n=10^6$, new | new $+\int f^2/T$ | Poisson, $n=10^6$ |
|---|---|---|---|---|---|---|
| 2, uniform | 2.34 | 2.317 | 2.29 | 2.294 | 2.313 | 2.313 |
| 2, $\rho_\varepsilon$ | 2.02 | 2.006 | 1.96 | 1.982 | 2.001 | 2.001 |
| 8, uniform | 1.29 | 1.284 | 1.25 | 1.264 | 1.283 | 1.283 |
| 8, $\rho_\varepsilon$ | 1.17 | 1.158 | 1.12 | 1.134 | 1.153 | 1.156 |

For $G/T=2$ the simulated mean goes on to the corrected limits: uniform $2.308$ at $n=10^7$ and $2.3125(7)$ at $n=10^8$, $\rho_\varepsilon$ $1.995$ and $2.0018(6)$.

So for the uniform grid with $G/T=2$ the gap of $0.05$ is $0.020$ (interpolation) $+\,0.019$ ($\int f^2/T$) $+\,0.004$ (what is left at $n=10^6$), and rounding and noise of the table. What is left behaves like $K/T$ with $K\le0.7$ in all runs with $n\ge10^4$. I have no proof of this rate.

**What section 7 supports.** With the correction it supports the formula of Theorem 5 to about $0.5\%$ for deterministic placements. It also supports that the two rules lose little at these $n$. It does not test the supremum over $S$. I tried that with one sample and 16 phases of the uniform grid, $G/T=2$: the best phase is below a fixed phase by $0.29$, $0.138$, $0.095$ at $n=10^4,10^6,10^7$. This is $1.35$ to $1.39$ times $T^{-1/2}$. So the statement for all $S$ is consistent with the data, but its rate is at best $T^{-1/2}$, much slower than the $1/T$ of one placement. This is worth a remark in the note.

**N3. The simulated pilot weights are not the rule of Lemma 10(b).** The script cuts $\hat g$ at $0.02$. The lemma has $\kappa_n=2T^{-1/2}$, which is $0.63,0.43,0.29,0.20$ for the four $n$. Also the pilot may use up to $2T$ cells, while `cvSpline_risk` has at most $T$. Lemma 10 itself allows this if $T\lVert\hat g-f\rVert_2\to0$.

## 4. Problems by severity

**Fatal:** none.

**Repairable, with the repair.**

**B1 (3.2, the error $K(qK_0+2)\epsilon_J$).** A matched set may have many points close to one lattice point, so the best chain in $S$ may have many more than $qK_0+2$ steps. Then one cannot first replace the biases of the whole chain and then use the statement of Lemma 5.1(a). *Repair.* Replace the biases inside the proof of the lemma. There only the old steps with a counterpart are used, and these are at most $q/\delta_J+2\le qK_0+2$. All other steps cost at least zero with either bias. Add to Lemma 5.1: "If the bias of a step differs from $\frac{a^2w^3}{12}$ by at most $\epsilon$, (a) and (b) hold with an additional $K(q/\delta+2)\epsilon$."

**B2 (Lemma 5.4, the jump of $v_j$).** "This changes the cost by at most one or two cells" is clear only if the chain becomes longer. If the first point $p$ is removed, the new first step $[p+\delta,\gamma]$ can cost more than the old one $[p,\gamma]$, and $\gamma$ depends on the path. *Repair.* Let $u=\gamma-p-\delta\ge\delta$ and let $U$, $Y$ be the increments over $[p+\delta,\gamma]$ and $[p,p+\delta]$. Then
$$\frac{U^2}u-\frac{(U+Y)^2}{u+\delta}\le\frac{U^2\delta}{u(u+\delta)}+\frac{2\lvert UY\rvert}{u+\delta}\le2\delta\sup_{u\ge\delta}\frac{U_u^2}{u^2}+\frac{Y^2}\delta .$$
By time inversion and Doob's inequality $\mathbb E\sup_{u\ge\delta}U_u^2/u^2\le4b/\delta$. So the mean is at most $9b$ for every $q$, as claimed. (A bound $o(q)$ would be enough.)

**B3 (3.3, blocks in $\mathcal J_n$ outside the good set).** The limit of $\frac1q\mathbb EU_{J(x)}$ is given for $s(x)<K_0$, $f'(x)^2<K_0$ only. Item 2 treats blocks outside $\mathcal J_n$ only. Points with $s(x)=K_0$ or $f'(x)^2=K_0$ may lie in blocks of $\mathcal J_n$ for all $n$, and are in neither. *Repair.* Points with $s(x)>K_0$ or $f'(x)^2>K_0$ are outside $\mathcal J_n$ for large $n$, by the density theorem. Choose $K_0$ outside the countable set where $\lvert\{s=K_0\}\rvert+\lvert\{f'^2=K_0\}\rvert>0$. Or note that by the majorant these points cost at most $36A^2\omega(\vartheta_0)+K_f\vartheta_0$.

**B4 (Theorem 13, the middle).** $S_n$ has the additional knots $\pm2^i$. For a gap with such an end point $\hat\nu([p,p'])\ge\frac1G$ can fail, so the argument of Lemma 7 does not give (R1) there. *Repair.* On $[-K,K]$ there are at most $4(i_0+1)$ such gaps, each of length at most $A/T$. Their total length is $O(1/T)$, and (R1) allows an exceptional set.

**B5 (Proposition 12(a), hypothesis).** "More generally" needs $J<\infty$, or $\rho^*$ is not defined. It also needs $G/T\to\lambda$. Add both. For the three densities $J\le\mathcal I^{1/3}<\infty$.

**N1 to N3 (section 7).** Replace the four limits by $2.317$, $2.006$, $1.284$, $1.158$. Add the sentence on $\int f^2/T$. Put the script into oracle/sim/placement, with $\kappa_n$ as in the lemma or with a remark that the cut is $0.02$. The code `phi.cpp` also has end effects: $\mathbb EV_m/(m\delta)$ is above $c$ by about $0.002$ for $2\le r\le10$ at length 300. The difference $V_m-V_{m/4}$ removes them.

**Presentation.**

| # | Where | Text |
|---|---|---|
| P1 | Lemma 5.1(a) | Say that dropped points form an initial and a final piece (2.1) |
| P2 | 3.2, 3.3 | $\eta_1$ is missing in both lists of parameters. $\Lambda_J$ and $U_J$ enter only through $\mathcal J_n$, which depends on it. The order is $K_0,\varkappa,\tau,q,\eta_1,\vartheta,\eta$ |
| P3 | 3.2 | $k_J=\lceil\delta_J/\tau\rceil$ can jump with $n$ if $\delta(x)/\tau$ is an integer. Use $k=\lceil K_0/\tau\rceil$ phases $j\delta_J/k$ in every block. Nothing else changes |
| P4 | Lemma 7 | 3.3 assumes $A\ge1$. Take $A=\max(1,2/(\varepsilon\lambda))$ |
| P5 | 2.1 and 3.1 | $Q_J$ is closed on the left. Say that inner points of a chain are in the open block |
| P6 | Theorem 13, middle | Theorem 5 is used on $[-K,K]$, where $f$ has mass below one. Say so, as in Proposition 12. The proofs use only $f\in H^1$ there and small windows |
| P7 | Theorem 13, last part | "The lower bounds hold on $[-K,K]$ for each $K$" needs one line more: $\varphi_*\ge C$, so the part outside adds at least its share of $O$, and $J_K\to J$. For $R_*$ use $R_*^K(\lambda)\ge\int_{-K}^KD(x,\mu)dx-\mu\lambda$ for each $\mu$, then $K\to\infty$ |
| P8 | Head of the note | mesh-excess.md, Theorem 2, has now been read by [a referee](mesh-excess-referee.md). The sentence below (E) is out of date |
| P9 | After Corollary 9 | "The sets of Theorem 4 need gaps that differ by a fixed factor" is not proved. What is proved is that they are not locally regular if their limit is below $\inf_\rho R(\lambda,\rho)$ |

## 5. Numerical checks

One core, at most a minute per run. They try to falsify, they prove nothing. The scripts are in the scratch folder only (`referee-score-b`).

* *$\varphi$* at 43 values of $r$, from $V_m-V_{m/4}$. For $r>25$ I used $0.2192+0.226\,r^{-1/2}$, fitted on $8<r<60$. This matters below $0.001$ in the limits.
* *Risk* of deterministic grids for the density of section 7, $n=10^3$ to $10^6$, and to $10^8$ for $G/T=2$, multinomial and Poisson counts. The sum "multinomial $+\int f^2/T$" and the Poisson mean agree within $0.003$.
* *Phases.* 16 phases on the same sample, $n=10^3$ to $10^7$. See section 3.
* *Removing one point (B2)* in the model with $a=b=1$, $\delta=\frac12$: the mean change is $-0.20,-0.21,-0.21$ and the mean absolute change $0.50,0.52,0.53$ for lengths $10,40,160$. It does not grow with the length.

## 6. Not checked

* Section 2 (Theorem 2, Proposition 3, Theorem 4) and section 5 (Theorem 11), taken as given. The tables of section 2 were not repeated.
* The proof of Lemma A1 and the Lean proofs. I read the statements in `GeneralPilot/Spline.lean`, but built nothing.
* The two pilot columns of section 7 were not simulated again. That `rules.py` is the script of the table is inferred from the settings, the layout and its formula for the limits, which reproduces $2.34$, $2.02$, $1.29$, $1.17$.
* Theorem 13 and Proposition 12 were checked by hand only, without a simulation on the line.
* The rate $K/T$ of the remaining gap and the rate $T^{-1/2}$ over phases are read off simulations.
