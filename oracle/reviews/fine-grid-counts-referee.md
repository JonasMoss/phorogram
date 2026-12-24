# Referee report on fine-grid-counts.md

Report by an AI agent. No human has read it. It covers [fine-grid-counts.md](../notes/fine-grid-counts.md), read against sections 5.1, 5.2 and 5.5 of grid-general.md, sections 2 to 5 of tolerance.md, sections 5 and 7 of grid-law.md and the tube lemma of count-growth.tex.

## Verdict

**Theorem F is correct, given the quoted lemmas.** I looked for an error in the proof and found none. Lemma T is correct as it stands. The count of chains needs no logarithm. Lemma D4 holds with the short window and the larger strip. The ranges and the end points are right. What has to be repaired in section 2 is wording (points 3 to 6).

**Proposition M is correct.** But the claim that Lemma M is weaker than the missing lemma of grid-general.md 5.2 is **false as stated** (point 1).

**The simulation text claims too much in one place** (point 2). The data do not favour the order $J$ over the loss $\kappa^{-1/2}$.

## Points

**1. Error (not in Theorem F). Section 3.1, last paragraph, and the text after Proposition M in section 1: "Lemma M follows from the missing lemma", "Lemma M is weaker".**
The missing lemma says that bins of bad height hold at most *half* of the tube time. Lemma M asks for at most $\epsilon Ta$ for *every* $\epsilon>0$. One half does not give every $\epsilon$. In this respect Lemma M is stronger.
*Repair.* Weaken Lemma M: the times named there, inside the good blocks of (Q1), hold at most half of the tube time in these blocks. The proof of Proposition M still works. The tube time in the good blocks is at least $2c_1Ta$, so at least half of it, that is at least $c_1Ta$, is left. All other removals are small multiples of $Ta$, so take them below $c_1/2$ in total. The usable time is then at least $c_1Ta/2$, which only changes $c_2$. State the missing lemma for the same blocks. Then the implication holds, by $h'(t)\ge\theta W^2$ and the monotonicity of badness. For $h'(t)\ge\theta W^2$ note that $\delta\ge9w$ gives $i\ge9W/f^+\ge4.5W$ and $q/2\ge4.5W$, so the strip is at least $20\,\theta W^2$. The constant $c_f$ has to be chosen to respect this.
The implication then holds in case (iii) too. The words "In case (ii)" are not needed.

**2. Over-claim. Section 5, "Reading": "no trend in $n$ at any $\gamma\le1.556$" and "the data mildly favour the order $J$".**
I recomputed the table from the raw files. The table is right. The reading is not robust.
* Weighted fits of $\log(m/J)$ on $\log n$ give, at $\gamma=\frac43$, the slope $-0.0160\pm0.0083$. This is $1.9$ standard errors from $0$ and $2.1$ from the loss $-\frac1{30}$. So this row alone favours neither.
* At $\gamma=1.556$, without the two samples at $n=16384$ which the note itself sets aside, the slope is $-0.023\pm0.013$. The loss there is $-0.022$.
* Let the count at each $\gamma$ be $J\kappa^{-x/2}$ with its own constant, and fit one $x$ to $\gamma=0.889$ to $1.556$. Here $x=0$ is the order $J$ and $x=1$ is the full loss. All data give $x=0.18\pm0.19$. Without the two samples it is $x=0.50\pm0.20$. With a common trend in $n$ as well it is $x=0.31\pm0.28$. **So the conclusion rests on two samples**, whose standard error is itself estimated from two numbers.
* From $n=4096$ to $n=16384$ the mean falls at $\gamma=0.889$, $1.111$ and $1.333$, by $1.3$, $1.4$ and $1.7$ standard errors. Jointly this is $2.5$, if the runs are independent. The seeds differ. The cap on the bins also changed between the two surveys (hits: at most 2 of 30 at $n=4096$, none at $n=16384$).

The comparison in the note (ratio of $\gamma=\frac43$ to $\gamma=0.889$, $0.95\pm0.05$ against $0.87$) is computed correctly. It is only one of several possible comparisons.
*Repair.* Write: the data cannot tell the order $J$ from the loss $\kappa^{-1/2}$. Remove "mildly favour". Replace "no trend" by "no clear trend, each slope in $\log n$ within two standard errors of $0$".

**3. Gap, easy. Section 2.4: "Whether a time remains is then known from the past".**
This is not true of the remaining times as they are defined. They lie in good blocks. Whether a block is good depends on the whole path in the block, so on the future of $t$. The list of reasons in the note leaves this out.
*Repair, as in D1.* Call $t$ *usable* for a chain if $|X_t|\le a$, $t$ is at least $d$ cells from the ends of its bin, its window of $W$ cells lies in the same half, the energy on the window is at most one, and in case (ii) the height is not bad. Blocks do not occur. This is known at $t$ for a fixed chain. The remaining times are a subset of the usable ones, so the usable times have measure at least $c_1Ta$. Use (Q6) for the usable times. The same applies to Proposition M, with $h'(t)$, which the chain determines.

**4. Minor. Section 2.4, "Order of the constants".**
The list has "$A$ and $K_h$, then $Q_0$, then a bound for $K$". But $A$ needs the bound for $K$: the term $CKA^{-1/2}$ in (Q5) must be below $\epsilon$, and $K\max(\cdot)^{1/30}$ must be small. So the sentence "Nothing chosen later is used to choose something earlier" is wrong for this list. It does no harm, since the bound for $K$ depends on none of $A,h,W$.
*Repair.* $f$, then the bound for $K$, then $C_*$, $\epsilon$, $A$, $K_h$, $Q_0$, $\eta'$, $\eta$. At the end ask $\eta\le\eta'C_*^{1/2}$ up to a constant, or write $\min$. The last line uses $\eta$ also in the case $N>\eta'J$.

**5. Minor. Section 2.4, the sum over chains.**
The bound leaves out the factor for the first bin (at most $nG$), the factor $C\sqrt n$ for conditioning on $N(T)=n$, and the sum over $N$. All are $e^{C\log n}$ and $J\ge n^{4/9}$, so nothing changes. Say it.

**6. Minor. Lemma T, details to write out.**
* The blocks have bounded length, not length one. (Q2) and (Q3) are for $[0,1]$. Stretching a block keeps the energy and changes the widths by constants.
* $\lambda$ need not divide a block, and the cells of a block need not be cells $[j\lambda,(j+1)\lambda)$. This costs a factor $2$ in $N_\lambda$ and one shorter cell, which can be counted as an edge cell.
* A knot outside $B$ within $\lambda$ of $t\in B$ is covered by the edges. The text only speaks of points of $S$ in $B$.
* $\xi^{k,j}_t$ needs a measurable $Y'_t$. The remark on measurability in count-growth.tex (compactness and upper semicontinuity) covers it.

**7. Minor. Section 2.4: $m_G^-\ge N-1\ge N_\lambda-1$.** Say that $0$ and $1$ are not counted as knots in $N_\lambda$. If they are, the bound is $N_\lambda-3$.

**8. Minor. Section 3.1, "only bins shorter than $D/(9w)\asymp\kappa^2b/C_*$".** The constant $K_h$ is missing in case (ii): $D\asymp K_h\kappa^2b^2$. Section 3.2 uses "shorter than $\kappa^2b$", which is right up to constants.

**9. Minor. Section 1 and section 4, the constant.**
* The text is honest: "conjectured", [H], [N]. The formula $m_G^-/J\to c_*\int(f'^2/f)^{4/15}$ in section 1 should carry its range $T\ll G\ll n^{3/4}$ there. Without it the sentence reads as if it were for the range of Theorem F.
* "$c_*$ is $\Phi'(0)$" needs that $\Phi$ is differentiable at $0$. This is open and is said only later.
* The mark [P, given item (1)] on the squeeze by one-sided derivatives is fair. The inequality for concave functions is right. But the mode of convergence is missing (in probability or in mean), and so is the centring. The function that must converge is $(E(\delta,\beta)-E(\delta,0))/\delta$ for $\beta$ of both signs, since the kink part of order $\delta^{1/2}$ is much larger than $\delta$.
* $c_*\approx0.95$: at $u=0.005$ the three runs spread from $0.938$ to $0.962$, standard error $0.007$. The step from $0.948$ to $0.949$ does not show that "the increase has nearly stopped". "Possibly up to $0.97$" is fair. Put this error next to $0.95$ in section 1.

**10. Minor. Section 5, tube time near the ends.** "The share at fixed $\kappa$ falls slowly with $n$. This is what section 3.2 predicts." Section 3.2 predicts a share that stays bounded below at scale $q_b$ and tends to one as $\kappa\to\infty$. A fall with $n$ is not predicted by it. The fall ($0.844$, $0.825$, $0.800$) rests on 40, 15 and 6 samples. Also "almost all" is right for $4q_b$ (97 to 99 percent), not for $q_b$ (80 to 84).

## What I verified and how

**Lemma 2 of tolerance.md with $\Pr(\xi_t=1)\le p$.** Correct. For $I_t$ known at $t$ and $\xi_t$ independent of the past, $\mathbb E[e^{I_t\xi_t}|\mathcal F_t]\le e^{(e-1)pI_t}$. On the lattice $s+iw'$ the next $I$ is known when the last $\xi$ is, so the product is a supermartingale. Jensen's inequality over $s$ and the union over lists follow. The list bound does not use $\xi$. So $R\le C(R_0+E)$, with $R_0$ from the lists and $E$ with an exponential tail, whatever $\xi$ and $p$ are. Hence all moments are uniform in $j$ and $k$. The two-sided form with $=p$ is needed only for the lower bound, which is not used.

**Lemma T, step by step.**
* Scaling: energy is invariant, the radius $a|I|^{-1/2}\le1$ needs $|I|\ge w$, the jump is at most the radius. The constant in $v$ is free, so $Y(I)$ depends on increments only.
* Shift: for $s\in c_i$, $t\in c_{i-2}$ one has $\lambda<s-t<3\lambda$ and $I_i\subset[t,t+4\lambda]$. With three edge cells this lies in $B$. Monotonicity gives $Y'_t\ge\frac{\sqrt3}2Y_i\ge2^{j-1}$.
* $\xi^{k,j}_t$ depends on the increments on $[t,t+4\lambda]$ only. $\min(x,y)\le\sqrt{xy}$ gives $P_j\le C_m2^{-jm/2}$.
* Dyadic sum: the first part is at most $CQa\sum_{j\ge j_0}2^{-j}$ for $m=4$. The second is $Ca\lambda^{1/6}\ell\cdot(\sqrt\lambda/a)R''=C\lambda^{2/3}\ell R''$. The trivial bound $Y\le\sqrt{3\lambda}/a$ is used exactly as it should be.
* Maximum over $O(\log\frac1\lambda)$ levels: $\mathbb E\max_jR_j'^m\le\sum_j\mathbb ER_j'^m$. Right.
* Levels with $A_k>1$: they need $O_t>\frac16$. Their total is at most $C|\{t:O_t>\frac16\}|$. This is $e^{-c/\sqrt\lambda}T$, negligible against $Ta$ since $a\gg\lambda^{2/3}$.
* Uniformity: all bounds are suprema over $u$ with energy at most one on the block. No property of fits is used. Selection by the data does no harm.

**Parameters.** I recomputed all exponents with exact fractions at $n^{8/9}$, $n^{4/3}$, $n^2$. They are linear in $\log_nG$, so the ends suffice.

| quantity, exponent of $n$ | (ii) at $n^{8/9}$, $n^{4/3}$ | (iii) at $n^{4/3}$, $n^2$ |
|---|---|---|
| $\kappa$ | $0$, $\frac1{15}$ | $\frac1{15}$, $0$ |
| $\lambda^{2/3}/a$ | $-\frac1{27}$, $-\frac1{45}$ | $-\frac1{45}$, $-\frac19$ |
| $\mu$ | $0$, $\frac2{15}$ | $\frac2{15}$, $0$ |
| $\nu W$ | $\frac49$, $\frac4{15}$ | $\frac4{15}$, $0$ |
| $hW$ | $\frac29$, $\frac4{15}$ | $\frac4{15}$, $0$ |
| $h$ | $-\frac19$, $-\frac13$ | $-\frac13$, $-1$ |

Where the exponent is $0$ the condition comes from $C_*$ or $K_h$: $\mu\ge K_hC_*^{1/2}$ at $n^{8/9}$, and $\nu W\ge C_*$, $\mu\ge cC_*^{1/2}$ at $n^2$. At $n^2$ the exponent $-\frac19$ is for $\lambda\asymp TG^{-1/2}$. For $\lambda\asymp C_*b$ the ratio is $b^{1/6}$, the same power. So D2 holds on the whole closed range.

**Lemmas D2 and D3 with the new pair $(W,h)$.** The proofs use only $h\le\frac14$, $\mu\ge1$, $\nu W\ge C$, $hW\ge C$, $h/v\le\mu$ and the strip at each site. They never use $h=\theta W^2$. For case (iii) I redid both parts with $r=1$, $p=0$. Numerically, with $C_*=4,K_h=3$ in (ii) ($n=10^9,10^{12}$) and $C_*=12$ or $30$ in (iii) ($n=10^4,10^6$), over 480 heights in all, many placed just outside a bad neighbourhood: hits in (a) at least $0.44\,hW$, the sum in (b) at most $4.2\mu$, and the success probability of a window at least $0.035$, with no trend in $n$ or $G$.

**Lemma D4 again.** The set $S_A$ is still deterministic. The sum over $r\le4/h$ gives $C\log(1/h)/(hW)+CA\nu/(Th^2)$, and $\nu/(Th^2)=K_h^{-2}$ exactly. The strip enters nowhere else. The leaves stop at length $w$, where $1/(T^2w)\asymp1/(\nu W)\le Cn^{-4/15}$. Part (2) does not depend on $h$ and $W$.

**The count of chains, redone.** The weight of a bin in a dyadic class is $C\sqrt y(y+y_{\rm old})^2$ for every $G$, since $\theta\nu^{-1/2}q_b^{5/2}=s$. So the product over $N$ bins, summed over classes, is at most $\exp(CN+C\sum\log_+y_i)$. By (J) at scale $Yb$ at most $CKJY^{-1/2}$ bins have $y_i\ge Y$. Hence $\sum\log_+y_i\le\sum_k\min(N,CKJ2^{-k/2})\le CN(1+\log\frac{CKJ}N)$. **There is no $\log(\lambda/b)$**, because the windows have length $w\asymp C_*b$. The distance $d$ enters only through the set of usable times. The exponent $c_3C_*^{-1/2}J$ beats this for $N\le\eta'J$. (J) counts cells of all scales, so nothing hides in long bins.

**Other cases.**
* Bins shorter than $2d$ cells have no usable time. Every time in them is within $d$ cells of a knot, so within $\lambda/2$ in $t$. Lemma T counts it.
* A window in the left half at distance $d$ has $i\ge d$ and $q-i\ge q/2\ge d$, so strip at least $\theta d^2\ge h$. Right windows are the same with (3').
* A window in one half leaves the other half to randomize the count of the bin. So the product of the count probabilities survives.
* $W$ cells have $t$-length at most $f^+w\le2w$, since $f^+\le2$ for a linear density. So removal 3 is enough.
* Merging bins of equal height keeps a minimizer, does not raise the count and makes heights strictly increasing, as the weights need. Ties between minimizers are covered by the union over chains.
* Both alternatives in (b) give the stated bound, since $T\lambda^{-1/2}\le CJ$.

**Proposition M.** The parameter checks are right: $\mu(c\theta W^2)\asymp C_*^{5/2}$, $\theta W^3\asymp C_*^3n^{2/5}G^{-1/5}\ge cC_*^3$. Badness is monotone in $h$. $D\asymp\lambda^2$ in both cases.

**Section 3.3.** The share $1/(\Lambda y^3)$ is right up to a constant ($\frac6{\pi^2}\cdot4$). The power $(\log n)^{-3c/40}$ is right.

**Section 4.** The exponents of $E_{\rm cl}$, the value of $s_{\rm eff}$, the scaling $cc'=1$, $c'=c^4$ and the integral $1.0157$ are right.

**Simulations.** All rows of the main table, the near-end table and the lattice table agree with the raw files. "viol" is $0$ in all samples. The cost kernel satisfies the Monge condition between different gaps, so the divide and conquer step is exact up to the tolerance for ties. I compiled `finegrid.cpp` and compared it with its $O(G^2)$ check in 10 new samples ($n=60$, $G=90$ and $n=100$, $G=800$): the same cost and count.

## What I did not check

* The quoted facts themselves: the crossing event, the good blocks, Lemma 1 of grid-law.md, the Hoelder sum over leaves with exponent $\frac1{30}$, and step 2 of section 7 there. I only checked that the new parameters meet their assumptions.
* Lemma 2 and Lemma T by simulation.
* The upper bound $CJ$ up to $n^2$.
* Theorem P and limit-constants.md, beyond the comparison of exponents.
* The heuristics of sections 3.2 and 3.3 beyond the arithmetic above. I agree that section 3.2 is a reason and not a proof that window positions do not help. It is marked so.
* I did not rerun the surveys or the lattice program.
