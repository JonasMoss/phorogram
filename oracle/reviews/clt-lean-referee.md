# Referee report: clt-lean.md

Scope: the whole note, the Lean theorems that it cites, and the contract in section 12. [V], [D], [H], [S] as there. I read the Lean statements in `oracle/lean`. I built nothing. A folder `oracle/lean/CountClt` appeared while I was reading. I looked at some statements in it, not at the proofs.

**Not checked.** That the contract elaborates (no build). The proofs behind the cited Lean theorems, except where a repair says so. `variance-general.md` was not read, and of `variance-h1.md` only parts. The numerical tests are small and are no proof. All line counts of mine are guesses.

**Outcome.** The theorem and the route are correct. I found one real gap. It is in section 8.4, in the step from $L^1$ to $L^2$. It has a short repair (R1). The new steps in sections 3, 4, 6, 7 and 9 are correct. Several cited Lean theorems do not fit as they stand, and two contract statements are true but too weak for their use. There is a cheaper way to M4 and to a self-normalized limit theorem, without section 8 of the note (section 7 below).

## 1. Verdict for each milestone

| | Verdict | What is needed |
|---|---|---|
| **M1** | Correct with small repairs | R2 (strip in the shape event), R3 (constants of the forced knot), R4 (`return_tube` does not fit), R5 (contract of `run_prob`) |
| **M2** | Correct | Lemma 6 in the Poisson model with moments up to order 8. Two parts are enough in place of three |
| **M3** | Correct with a repair in the use of Lean | R6 (the window lemma does not apply to the wave as it stands) |
| **M4** | Correct | Comes from M3 and (9.2) without section 8 of the note, see section 7 below |
| **M5** | **Gap in 8.4**, repaired by R1. Correct after that | R1, R7, R8, R9 |

## 2. List by lemma

| Item | Verdict |
|---|---|
| (2.1), local units | Correct, one slip. `binCost` is $n$ times the loss, so the unit of cost is $f(x)$, not $nf(x)$: $nf'^2\ell^3=f$ and $N_0/(n\ell)=f$ |
| Cut, `Splits` | Correct. See 3.3 |
| Lemma 1 `forced_knot` | Correct. All inequalities checked |
| Lemma 1 for slopes in $[1,\Lambda]$ | Correct with other constants (R3) |
| Lemma 2, both parts | Correct, also for $k=0$, $k\ge\kappa$, $k+1\le\kappa$, $r<0$ |
| Lemma 3 | Correct. The event has to be larger (R2) |
| Lemma 4, no bound on long bins | Correct. `chord_slope` does not give it (section 5 below) |
| Lemma 5, one and two data sets | Correct |
| Lemma 6 | Correct. It is more than a repackaging |
| Lemma 7, Lemma 8 (`efron_stein`) | Correct |
| Proposition 8 and the first moment remark | Correct |
| Lemma 9(a), 9(b), (6.1), M2 | Correct |
| (7.1), (7.2), steps 1, 2, 3 (Proposition 13) | Correct on paper. R6 for Lean |
| Lemma 10 | Correct |
| Lemma 11 | Correct |
| Lemma 12, step 1 | Correct with a repair (R8) |
| Lemma 12, step 2 | Correct |
| Lemma 12, step 3 | Correct with a repair at the last step (R7) |
| Lemma 12, step 4 | Correct |
| Lemma 12, quantifiers | Unclear (R9) |
| **8.4, convergence of variances** | **The step as written is false. The claim is true (R1)** |
| 8.4, covariance and sign of $f'$ | Correct, also after R1 |
| (9.1), Lemma 14, (9.2), domination, uniform integrability | Correct |
| Proof of the theorem, order $n$ then $L$ | Correct |

## 3. Remarks on the new steps

### 3.1 Lemma 1

I tried to break these points. All hold.

* *Case 1 with ring knots.* The rest of the chain from a ring knot $b$ to $b_0$ has a last bin that contains $[1+\rho,b_0]$. So the bias is at least $\frac{(b_0-1-\rho)^3}{12}-\sigma$.
* *Comparator with $b_0-1-\rho<\gamma$.* One bin from $T$ to $b_0$ has noise at most $\frac{(sb_0+\gamma)^2}{b_0}$. Fine.
* *Step 1, noise.* The stated bound follows without a condition on $y$. With $B=b_0+a_*$,
$$\frac{(y+sb_0)^2}{B}=\frac{(sB+y-sa_*)^2}{B}\ge s^2B+2s(y-sa_*)=s^2b_0+2sy-s^2a_* .$$
* *Tiny $D=b_0-c$.* The identity for the two stretches is exact, and the term $z'^2/D$ is only dropped.
* *Step 2.* No $\sigma$ enters. $y>0$ holds also for the single knot $(0,U(0))$, where $a_*=0$.

A quick test on one core used exact shortest paths and shapes at or near the lower envelope. $T$ was forced in all of 250 cases for $\Lambda=1$, $R=8$ and for $\Lambda=1$, $R=2.5$. It was also forced in 250 cases each for $\Lambda=3$ and $6$, with height $\Lambda^2$ and $C_1=100\Lambda^2$.

### 3.2 Lemmas 2 and 3

*Good set in (1).* $g$ is Lipschitz with constant $\kappa$, since $N$ is nondecreasing. Off the good set $g'=0$ except at the points themselves. So the measure of the good set in one period is at least $(\kappa-k)/\kappa$.

*Good points in (2).* The jump of $g$ at a point $x$ is $(g(x)-h(x-))_+$. It is at most 1, and it is zero unless $x$ is good. Ties have probability zero.

*Error constants.* An arc is a union of at most two intervals, so its error is at most $2r$. In (2) an arc that starts at $x_1$ contains $x_1$, which gives $2r+1$. So $3r$ and $3r+1$ hold with room.

*Edge cases.* For $k\ge\kappa$ in (1) and $\kappa\ge k+1$ in (2) the left side is at most 0. For $k=0$ in (1) both events are the same up to $3r$. For $k=0$ in (2) with $\kappa<1$, $\operatorname{Calm}_0$ needs $\kappa\le3r+1$, which holds if $r\ge0$. For $r<0$ the left event is empty. A Monte Carlo test with the calm events agrees in 7 settings of $(k,\kappa,r)$, $k=0$ and $k=1$ included.

*Changed slope.* With $\kappa=\Lambda(1+2C_1\varepsilon)$ the bound at $u$ passes to the left value of the path by continuity of $\kappa u$. On the left side the bound for the closed count is the limit $u'\downarrow u$ of the bound for the open count. So both one-sided values satisfy (a). $\kappa-\Lambda\le\sqrt\Lambda$ needs $8C_1^2t_0\le1$, and $t_0\le\frac1{64C_1^2}$ gives it. The error of the calm event in units of $W$ is at most $\frac38+\varepsilon+4C_1t_0<1$.

*Expected number.* At most one observation in $J$ has the shape, because $|J|=\frac14<1$. So the probability equals the mean. The mean is at least $\frac14\cdot\frac12\varepsilon^{-2}(c\varepsilon)^2$.

### 3.3 Proposition 8

*The identity $T(w)=T(w')$ is correct, and `Splits` has exactly what is used.* Let $\tau_-\in(c_-,d_-)$ and $\tau_+\in(c_+,d_+)$ with $d_-\le c_+$. Use `Splits` for $\tau_-$ on $[z_0,z_K)$. Then use `Splits` for $\tau_+$ on $[\tau_-,z_K)$. This is allowed since $\tau_-<d_-\le c_+$. So
$$\mathcal M[z_0,z_K)=\mathcal M[z_0,\tau_-)+\mathcal M[\tau_-,\tau_+)+\mathcal M[\tau_+,z_K)$$
for the sets of counts. The outer two sets depend on $w$ outside block $i$ only. The same two steps work on $[z_a,z_{a+1})$, because the blocks of a window lie in the window.

*Extreme counts.* For nonempty bounded sets of integers $\min(A+B)=\min A+\min B$ and $\max(A+B)=\max A+\max B$. `winCounts` on $[a,b)$ is nonempty for $a<b$: the cost is bounded below, counts lie in $\{0,\dots,|w|\}$, and for $\varepsilon_j\to0$ some count recurs. All intervals used have positive length. So `sInf` and `sSup` take no junk value.

*One cut inside the window, one outside.* The window count changes only on $[\max(\tau_-,z_a),\min(\tau_+,z_{a+1}))$. Correct.

*If no cut is found on one side,* the end is $z_0$ or $z_K$. If this end lies in window $a$, the identity still holds.

*The sum.* $\sum_{k\ge h}Ce^{-c\sqrt k/2}(k+1)^2\le C'e^{-c'\sqrt h}$, and this is summable over $h$. The constant depends on neither $K$ nor $z$.

*The cut must be common.* The proof needs one $\tau$ that cuts for $w$ and for $w'$. This is true for $S_j$, because the shape uses block $j$ only. The contract does not say it (R5).

### 3.4 Lemma 9 and (6.1)

$(\mathbb E_nD^2)^2\le\mathbb E_nD^4\le\mathbb E_{\rm Poi}D^4/\Pr(N=n)$. With $\mathbb E_{\rm Poi}D^4\le Cn^{4/3}$ this gives $n^{\frac12(\frac12+\frac43)}=n^{11/12}$. Correct. The bound for $\mathbb ED^4$ uses $\|Y_{i,k}\|_8$ in the Cauchy and Schwarz step. So moments up to order 8 are needed.

*Simplification.* `iid_transfer` asks only that the complement has mean at least $n/2$. So a part of probability exactly $\frac12$ is allowed. Cut at the median $q$ of $f$. Two parts and one defect are enough. In section 9 define the windows on each half separately. Then $q$ is a window end and each window still has $L+o(1)$ units.

### 3.5 Section 7

*(7.1).* Correct. $\rho_a$ needs $S\varepsilon<1$. The constant is fixed after $S$ and $L$, so $e^{2S^2L}$ does no harm.

*The wave.* "Zero at the integers with slopes $\pm S$ and period 2" means that the slope changes at the half integers. So the half waves are $[j-\frac12,j+\frac12]$, and there is a quarter wave at each end. Define the pieces by equal $F$ mass. Then $\int fh_a=0$ exactly.

*Step 1.* The claim $\mathbb E(m_{I_a}-m_{\tau_-\tau_+})^+\le Cn^{1/3}$ with $C$ free of $S$ and $L$ is right, although $\tau_\pm$ depend on $w'$ and $S$. Proof: let $D$ be the defect of $[\tau_-,\tau_+)$ at $z_a,z_{a+1}$. Counts are nonnegative, so $m_{I_a}\le m_{\tau_-\tau_+}-D$. $D$ is a difference of counts between the cuts of $w$ alone next to $z_a$ and $z_{a+1}$. These lie in $[\tau_-,\tau_+]$, since common cuts are cuts of $w$.

*Step 2, powers of $S$.* All are right.

* $\Pr(B_H)$: the exponent is $\frac53(1+\frac q2)-q=\frac53-\frac q6$. For $q=48$ it is $-\frac{19}3<-6$.
* Off $B_H$: cells of length $S^{-5/3}$ have $\sqrt{\delta_0}=S^{-5/6}$, $S^2\delta_0=S^{1/3}$, and $S^{-5/6+1/3}=S^{-1/2}$. The number of cells is $3+CS^{-2+5/3}\mathcal E_H$.
* On $B_H$: $\mathbb E\mathbf 1_{B_H}(S^2+\sum(Q+V))\le CS^2\Pr(B_H)^{1/2}\le CS^{-1}$.
* The truncated term is $S^{5/3}\,\mathbb E(Q+V)\mathbf 1\{Q+V>S^{1/3}\}\le C_pS^{\frac53-\frac{p-1}3}$. The note has $\frac p3$. So $p\ge7$ is needed.

*Step 3.* Correct. The constants in $\sum_a\mathbb Em_{I_a}\ge c_0n^{2/3}-CKn^{1/3}$ do not depend on $L$. The error from Lemma 10 is $K\cdot o(1)C_Ln^{1/3}=o(n^{2/3})$.

### 3.6 Lemma 11

Correct. $P\equiv0$, $Q\equiv k$ is allowed in `second_mean`. `second` is symmetric in $t\mapsto-t$ and is nonnegative (`second_nonneg`), so Markov's inequality applies. The common start $I_\pi(0)=I_{\pi'}(0)$ removes the pins. The intervals $e$ must consist of whole mesh cells. If $H$ does not divide $k$, take lengths that differ by at most $\delta$. The order $\nu,r,\varrho,t,\eta_0$ has no circle.

### 3.7 Section 9

*Inversion.* $\sum_a\mathbb E\nu_a=n$ exactly, since the windows fill $[0,1]$. So $N-n=\sum U_a$ and (9.2) is an identity.

*Domination.* In the first range $\frac12\mathbb EZ_a^2\le1$ is needed for $|1-\frac12\mathbb EZ_a^2|=1-\frac12\mathbb EZ_a^2$. It holds for small $r_0$, depending on $L$. The product over $K\le C_Ln^{1/3}$ factors turns $C_tn^{-1/3}$ into a constant. In the second range $\lambda_a(1-\cos r)\ge c\lambda_ar^2\ge c_L$. Correct.

*Second moments.* The fourth moment bound gives uniform integrability of $(\sum Y_a)^2/n$ for fixed $n$, and also $\mathbb E_n\sum Y_a/\sqrt n\to0$. So $\operatorname{Var}_n(\sum Y_a)/n\to V_L$.

*Order of limits.* $C_f$ in (9.3) does not depend on $L$, because $K\le C_fn^{1/3}/L$ and Proposition 8 is uniform. The first term of (9.4) does not depend on $L$. So $\sqrt{V_L}$ is Cauchy. Correct.

## 4. Repairs in full

### R1. Section 8.4, from $L^1$ to $L^2$ (the serious one)

*The gap.* The note uses $\mathbb E|X_n-A|^2\le(\mathbb E|X_n-A|)^{2/3}(\mathbb E|X_n-A|^4)^{1/3}$ and says that fourth moments are bounded by $C_L$. This is shown for $X_n$ only. For $A=A^+_\eta$ the note has only $0\le A\le L/a$. Here $a=a(\vartheta)\to0$ as $\vartheta\to0$. So the right side is at most $\vartheta^{2/3}\bigl(C_L+CL^4a(\vartheta)^{-4}\bigr)^{1/3}$, and nothing says that this tends to zero.

*The inference is false in general.* Let $X=0$ and $A=a^{-1}\mathbf 1_G$ with $\Pr(G)=a^2$. Then $0\le A\le1/a$ and $\mathbb E|X-A|=a\to0$, but $\mathbb E|X-A|^2=1$.

*Why it matters.* $v_L$, the limit of the variances, the covariance with $\nu$, and so (9.1) and the universality of $v$ rest on this step.

*Repair.* Let $M\ge1$ and use $A_M=\min(A,M)$ in place of $A$. Since $A\ge0$, $X_n\ge0$ and $x\mapsto\min(x,M)$ is a contraction with values in $[0,M]$,
$$
\mathbb E|X_n-A_M|^2\le2\,\mathbb EX_n^2\mathbf 1\{X_n>M\}+2M\,\mathbb E|X_n-A|\le\frac{2\,\mathbb EX_n^4}{M^2}+2M\,\mathbb E|X_n-A| .
$$
With $\limsup\mathbb E|X_n-A|\le\vartheta\le1$ and $M=\vartheta^{-1/3}$ the limsup is at most $2(C_L+1)\vartheta^{2/3}$. $A_M$ is bounded and continuous, and it is the same function for all sequences. It keeps the invariance under $g\mapsto g+c\mathbf 1$ and the behaviour under $g\mapsto-g$. So the rest of 8.4 is unchanged. The cost in Lean is about 50 lines. $\square$

*Remark.* In a small simulation of the mesh model ($L=2$, 12 paths for each $a$) the mean of $A$ was 1.4, 1.5, 1.8 for $L/a=2.5,5,10$. So a uniform moment bound for $A$ is plausible. It would need the tube envelope for the model. The truncation is cheaper.

### R2. Lemma 3, the event that is counted

Section 4.3 adds "one more tube" on the strip between $\tau_j\pm R$ and the block ends. $\tau_j$ is random and is selected by the data. So this tube cannot be added after Lemma 3.
*Repair.* Put it into the function $\phi(x;w)$ in (4.1). For fixed $x\in J$ let the right event be: near part, far part up to $x+R$, and $|W-W(x+R)|\le1$ up to the end of the block. The left event is the mirror image. Both still use disjoint regions, and the strip has bounded length. So each side has probability at least $c\varepsilon$. "At most one" still holds, since the event is smaller. Then multiply by the probability of the guards, which use regions outside the block.

### R3. Constants of the forced knot

The decision in the status line is right. Lemma F of [variance-all.md](../notes/variance-all.md) has the proof for slopes in $[1,\Lambda]$, with $M=5\Lambda^2$ and $C_1=61\Lambda^2$. I read it and agree. It needs no $\eta$. Then sections 4.2 and 4.3 have to change too.

* *Units.* Take $\ell=(f/(n\kappa^2))^{1/3}$ with $\kappa=\min|f'|$ on the block. For large $n$ the slopes lie in $[1,\Lambda]$ with $\Lambda=2$. So $M=20$ and $C_1=244$.
* *Path in Lemma 3.* Go from $W(t_0)$ to $M+\frac12$ on $[t_0,2t_0]$, stay there until $1$, then go down on $[1,1+\rho]$. Keep $t_0\le\frac1{64C_1^2}$.
* *Upper bound of the path.* The shape in variance-all.md has none. Lemma 4 needs one. So $S_j$ must contain $|W|\le B_0:=M+2+\frac R4$ on $[\tau_j-R,\tau_j+R]$.
* *Lemma 4.* Then $B_0+1\le\min(A_1,A_2)+M+4$, and the condition is $R\ge C(M+B_1+1)/c_f$. $B_1$ and $M$ do not depend on $R$. No circle.

### R4. `return_tube` cannot be used as it stands

There are two misfits.

* *Target.* It returns to the value at the start $p$. Lemma 3 needs a fixed height such as $\frac32$, so the increment $\frac32-W(t_0)$.
* *Size of the first event.* It has the hypothesis $h\le\Pr(E)$ and gives some $q>0$ that depends on $h$. Here $\Pr(E)\asymp\varepsilon\to0$. An unknown function $q(h)$ is useless.

*Repair.* Prove the version that the present proof already gives:
$$
\exists\,q,N\ \forall n,E:\quad|Y|\le M\text{ on }E\ \Rightarrow\ \exists F\subset E,\quad\Pr(F)\ge q\,\Pr(E),
$$
where $Y$ is any function of the data of the first zone, $q$ depends on $d,\delta,M$ only, and on $F$ the path follows the line with increment $Y$ in the next zone. The old proof has $q=h\,q_0/|\mathcal C|$ with a finite net $\mathcal C$ of $[-M,M]$. So this is only a change of the statement. The lengths of the two zones should be free.

### R5. `run_prob` in the contract is too weak for Proposition 8

The statement is true, but Proposition 8 cannot be proved from it.

1. It has blocks of equal length $bn^{-1/3}$. A window $[z_a,z_{a+1})$ is not a multiple of that length.
2. It gives a cut for one configuration. Proposition 8 needs one $\tau$ for $w$ and $w'$.
3. It gives no measurable event for each block. This is needed to define $D_i$.

*Repair.* State it for block ends $y_0<\dots<y_k$ with gaps in $[b,2b)n^{-1/3}$. Ask for measurable sets $S_j$ and for functions $\tau_j$ of the data in block $j$ with
$$
w\in S_j\Rightarrow\texttt{Splits}\,f\,n\,w\,y_j\,y_{j+1}\,\tau_j(w),\qquad
\Pr\bigl(\forall j<k:\ w\notin S_j\text{ or }w'\notin S_j\bigr)\le Ce^{-c\sqrt k}.
$$
Here $w'$ is $w$ with new data in a set outside the row. For section 7 this set is a whole window, and the new data have density $f(1+h_a)$. So allow a second law with a path that differs by a bounded drift, and let $C$ depend on the bound.

### R6. The window lemma and the wave

`window_ups` has these hypotheses: a sample `Fin n → ℝ` of size exactly $n$, `Dens f g`, a `FreePartition` of $[0,1]$, and the energy of `timeCurve f X B T`. Step 2 of section 7 uses the Poisson model with density $\tilde f=f(1+h_a)$ and the curve $v=u-\zeta_a$. `Dens` asks for a continuous density. A square wave is not continuous. `window_bounds` has moments of $V$ up to order 2 only. Step 2 needs order 7, and Lemma 6 needs order 8.

*Repair A (recommended).* Prove one lemma in the Poisson model on a time window, from `MeshLaws` and `local_envelope_moments`, for **every** curve $v$ of energy $E$ on the window:
$$
\#\{\text{up-crossings of }v\}\le T\sqrt b\,(Q+V+CE),\qquad\|Q\|_p+\|V\|_p\le C_p\ \text{ for all }p .
$$
By Minkowski $\|V\|_p\le\sum_p2^{p'+1}2^{-5p'/4}\|Q_c^3\|_p$, summed over the depth $p'$, which is finite. The time is $T\tilde F$ for any intensity $\tilde f>0$. This lemma serves Lemma 6 and step 2 at the same time. In both the curve is the fitted curve, so its energy includes the bias: $\int v'^2\le2\,\text{cost}+2S^2\delta$ on a cell.

*Repair B.* Make the wave continuous. Replace each jump of $h_a$ by a linear ramp of length $S^{-5/3}$ units. Then `Dens` holds for $\tilde f$. Each half wave gets at most two more cells of length $\delta_0$, so $\nu$ becomes $\nu+2$ and the claim does not change. The sample size remains a problem in the Poisson model.

### R7. Lemma 12, step 3, the last step

"All inner knots lie within $\lambda$ of its start" is false for the last step after joining. Let $s'$ be the last selected knot with $y_n-s'<\lambda$. The joined step from $s$ to $y_n$ has inner knots near its start and near its end.
*Repair.* All inner knots lie within $\lambda$ of the start or of the end. So one bin has length at least $h-2\lambda$, and the bias rises by at most $\frac{h^3-(h-2\lambda)_+^3}{12}\le\lambda h^2$. The curves are close by the same argument at both ends. `step_tube` asks for no knot in $(s+\rho,e)$. It has to be changed to $(s+\rho,e-\rho)$, or a mirror version has to be used for the last step.

### R8. Lemma 12, step 1, high bins

"High bins are at most $CE_0$" does not bound the number of contacts in high bins. One bin may have many contacts.
*Repair.* Let a bin have height above $4\sup f$ and $N$ observations. Then $n\int f\le\frac N4$ there, so the bin costs at least
$$\frac{(\frac34N)^2}{nh}=\frac9{16}N\cdot\frac N{nh}\ge\frac94N\sup f .$$
Each contact splits off a part with an observation, so a bin has fewer than $N$ contacts. The total number of contacts in high bins is at most $CE_0$.

*Units.* `contact_gain` is a gain in the loss. In the cost of the note it is $c_1n^{-2}$. The excess $n^{-4}$ is below this, so the argument stands. One contact is enough here, no pairing is needed.

### R9. Lemma 12, order of quantifiers

"There are $a,\eta,k$ such that for all sequences" also claims that they do not depend on $f$. The proof of 8.4 needs the same function $A$ for two densities. `sample_tube` has an $a_0$ that depends on a lower bound of $f$.
*Repair.* Choose the cells by $F$ mass, $N_0w^8$ expected observations each. After rescaling, only $\varepsilon'=(N_0w^8)^{-1/2}$ and $a/w^4$ enter. `unit_tube`, `unit_robust` and `cell_bounds` have constants that do not depend on $f$. So $a_0,\beta_0$ depend on $L,\vartheta$ only. State the lemma as
$$
\forall L,\vartheta\ \exists a\ \exists\eta\ \exists k\ \forall f,(x_n),(y_n):\ \limsup_n\mathbb E|\varepsilon m_{I_n}-A^+_\eta(\hat g)|\le\vartheta .
$$

## 5. Cited Lean theorems

| Theorem | Fits? |
|---|---|
| `best_tilt_le` | Yes, with $\pm\eta$. It gives both halves of (8.1) |
| `second_mean` | Yes. Needs $H\delta\le1$, $\delta\le1$, $0<t\le1$ |
| `slope_compare`, `inner_knot`, `bump_close` | Yes. Use `local_excess` before `inner_knot` |
| `cell_tube` | Two theorems have this name. Lemma 11 needs `Mesh.cell_tube` (`GoodWindow.lean`), with $K=L$. Step 2 of 8.3 needs the one in `SampleCell.lean`, for energy at most one |
| `window_tube` | Also two theorems. The note means the one in `Window.lean` |
| `contact_gain` | Yes, for fixed $n$. The piece must lie in $I_n$ and have $\int|f'-\alpha|\le\frac{|\alpha|}4\cdot$length for its reference slope $\alpha$ |
| `occupied_le_ups`, `ups_eq` | For a whole partition of $[0,1]$ only. A version for the bins in $[x_n,y_n]$ is needed |
| `iid_transfer` | Yes, both parts. The second needs an explicit independent complement of mean at least $n/2$ |
| `poisson_atom_bounds` | Yes |
| `region_indep` | Yes, the version in `AlmostSure`. The one in `Count` is for uniform time. Neighbourhoods with gaps become consecutive intervals if each gap is its own interval |
| `linear_tube` | Yes, in uniform time $n^{1/3}F(x)$. A transfer from the sample with density $f$ to uniform time is needed, for all configurations of the Poisson model |
| `return_tube` | **No**, see R4 |
| `guard_radius`, `zone_guard` | `zone_guard` gives probability $\frac12$ only and no tail. `guard_radius` has the tail but is private |
| `window_ups`, `window_tube` | **No** for Lemma 6 and for section 7, see R6. Yes for 8.3, where $n$ is fixed |
| `window_constant` | Fixed $n$ only. All moments, as claimed |
| `h1_count_order` | Yes. It bounds both means for fixed $n$. A sloped density is not uniform |
| `cellVec_tendsto` | **No** as stated. It has a fixed point $x$ and a fixed macroscopic grid. `charFun_row` does allow windows that move with $n$ |
| `chord_slope` | **No** for Lemma 4. It assumes `NearSlope` on the whole bin. A long bin needs $\lvert\texttt{chordDev}\rvert\ge\frac12\inf|f'|(t-l)(r-t)$. This is new but short |
| `step_tube` | Almost, see R7 |

## 6. Remarks on the contract

**`count_clt` says the theorem.** $v$ comes before $f$ and before the choice of the count. The mean is the true mean, and the normalization is $\sqrt n$. `gaussianReal 0 v` has variance $v$. Values of $f$ outside $[0,1]$ play no role, and every $C^1$ density on $[0,1]$ has a $C^1$ extension. The case $n=0$ is harmless: the limits ignore it, and measurability holds there. The counts are bounded by $n$, so `Var` is never the junk value of an infinite variance. I suggest an example that the class is not empty, $f(x)=\frac12+x$.

| Statement | True as written? |
|---|---|
| `variance_upper`, `variance_order`, `count_clt_cdf` | Yes. At $n=0$ both sides of the first are 0 |
| `winLo_eq` | Yes |
| `win_measurable` | Yes, also for $n=0$, ties and empty configurations |
| `Splits` | Right. It is false in general for $n=0$, where all costs vanish. It is used for large $n$ only |
| `forced_knot` | Yes, for $\Lambda=1$. Replace it by the version for slopes in $[1,\Lambda]$ (R3). `Shape` then needs the height as a parameter |
| `ballot_low`, `ballot_high` | Yes, in all degenerate cases, see 3.2 |
| `run_prob` | True, also for $k=0$ (take $E=\emptyset$, $C\ge1$). **Too weak** (R5) |
| `efron_stein` | Yes, also for an empty index set. The comment calls it Lemma 7, the note Lemma 8 |
| `defect_transfer` | Yes |
| `window_limit` | Yes. For small $n$ divisions by zero do not matter |
| `defect_variance` | Yes. For $K=0$ the only partition of $[z_0,z_0)$ is empty and both sides are 0 |
| `variance_lower` | True. **State it for $m-\beta N$**, see section 7 |

*Missing in the contract:* the envelope (Lemma 6), the shape probability, `window_tv`, `window_near`, `rigid_window`, `window_clt`, and the additivity of `winLo` and `winHi` at a cut.

## 7. A cheaper route to M4 and to a normal limit

**Claim.** After M3 and the inversion (9.2), without section 8, one gets for every sloped $f$
$$
cn\le\operatorname{Var}_nm\le Cn,\qquad\frac{m-\mathbb E_nm}{\operatorname{sd}_n(m)}\Rightarrow N(0,1)\qquad\text{for fixed }n .
$$

*Step 1, a stronger M3.* As $\int fh_a=0$, $\operatorname{Cov}(N,\xi_a)=\mathbb E_aN-\mathbb EN=0$. So (7.1) and (7.2) give, with the same $c$,
$$
\operatorname{Var}_{\rm Poi}(m-\beta N)\ge cn\qquad\text{for all real }\beta .\tag{A}
$$

*Step 2.* Let $V=\frac1n\sum\operatorname{Var}Y_a$ and $\varrho=\frac1n\sum\operatorname{Cov}(Y_a,U_a)$ for given $n$ and $L$. As $\frac1n\sum\operatorname{Var}U_a=1$,
$$
n(V-\varrho^2)=\operatorname{Var}_{\rm Poi}\Bigl(\sum Y_a-\varrho\sum U_a\Bigr).
$$
Up to a constant, $m-\varrho N$ is this sum plus $T$. By (A) and Proposition 8 $\sqrt{V-\varrho^2}\ge\sqrt c-\sqrt{C_f/L}$. Proposition 8 also gives $V\le C$ for $L\ge L_0$.

*Step 3.* Take any subsequence of $n$. Choose a further one along which $V\to V^*_L$ and $\varrho\to\varrho^*_L$ for all integers $L\ge L_0$. In Lemma 14 the pointwise limit is now $e^{-(V^*t^2+2\varrho^*tu+u^2)/2}$. The domination does not use the covariance. The integral over $u$ gives $\sqrt{2\pi}\,e^{-w_Lt^2/2}$ with $w_L=V^*_L-\varrho_L^{*2}$. The second moments converge as before. So (9.4) holds along this subsequence with $w_L$ in place of $V_L$. Hence $w_L$ is Cauchy, and its limit $w$ is at least $c$. As in section 9, $\operatorname{Var}_nm/n\to w$ and $(m-\mathbb E_nm)/\sqrt n\Rightarrow N(0,w)$ along it. This is the claim. $\square$

*What this saves.* Lines 11, 12a to 12d and 12 of the table, about 3200 lines, are not needed. The 500 lines for a localization at fixed $n$ (section 11 of the note) are not needed either. Section 8 is then needed only for the convergence of $\operatorname{Var}m/n$ and for the universal constant. It is also the riskiest part. I recommend this as milestone M4.

**The upper bound $\operatorname{Var}m\le Cn$.** I found no route that avoids exact cuts. Three savings are possible.

* Two halves in place of three parts (3.4).
* For M2 alone only the second claim of Proposition 8 is needed. The windows and $T(w)=T(w')$ can wait. But they are cheap, and M3 uses the first moment remark.
* One Poisson window lemma for all curves (R6).

**Steps that cost more than the table says** [guesses].

| | Table | My guess | Reason |
|---|---:|---:|---|
| 3b | 900 | 1200 | R2, R4, transfer to uniform time |
| 5 | 550 | 750 | R5, second law for section 7 |
| 6 | 700 | 1200 | `ups`, `timeCurve`, `FreePartition` are for `Fin n` and size $n$. New in the Poisson model |
| 13 | 1300 | 1600 | R6, $S_j$ for a path with drift |
| 12c | 900 | 1100 | R7 |
| 12 | 700 | 850 | R1, R9 |

The sum is then near 14 300 lines.

## 8. What must change before the Lean work goes on

1. Section 8.4: truncate $A$ (R1). Section 8.3: fix the quantifiers (R9).
2. Contract: replace `run_prob` by the version with measurable $S_j$, common $\tau_j$ and unequal blocks (R5). Everything after M1 depends on this interface.
3. State `variance_lower` for $m-\beta N$.
4. Fix one set of constants for the forced knot, and carry it through 4.2 and 4.3 (R3). Put the strip into the event (R2).
5. Prove the window lemma once, in the Poisson model, for every curve and with all moments (R6). Do this before Lemma 6 and Proposition 13.
6. Restate `return_tube` with $\Pr(F)\ge q\Pr(E)$ and a free target (R4).

The ballot lemmas, `efron_stein`, `defect_transfer`, the glue lemma and Lemma 11 can go on as they are.
