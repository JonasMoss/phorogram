# Referee report on tolerance-extension.md

Fresh referee. L = [limit-theorem.md](../notes/limit-theorem.md), GD = [general-densities.md](../notes/general-densities.md), $T=n^{1/3}$. "Fit" means any histogram, "excess" means $L(H)-L_*$.

## 1. Verdicts

| Claim | Verdict |
|---|---|
| §2, lower half for excess $o(n^{-7/3})$ | **Correct** |
| §3, shared budget, inequality (1), moments, cut-off, concentration | **Correct**. Minor wording (issues 3 to 5) |
| §1, limits A and B at $o(n^{-b_\beta})$, a.s. and (for A) in $L^p$ | **Correct**, given L |
| §1, bullets (bounded support, $t^{1/6}$, normal, Cauchy, $\alpha$-tails) | **Correct** |
| §4, failed contacts $\le S_V-m^V$, no optimality, ties allowed | **Correct**. It is even an identity, see section 3 |
| §4, Borel law from the count, under the hypotheses of §1 | **Correct** |
| The general statement: *any* fits with excess $o(n^{-2/3})$ and $m/n^{2/3}\to\kappa I$ have Borel contents | **Not proved by §4, and false in general under (T)**. The Cauchy density is a counterexample. True for bounded support, and under a tail condition stated in issue 1. That needs one extra argument (issue 2) |
| §5, boundary split and refinement | **Correct** |
| §5, consequence 1 (necessary and sufficient) | **Correct** |
| §5, consequence 2, exponent $(2+1/\alpha)/3$ for $\alpha\le1/5$ | **Correct**. It is $7/3$ at $\alpha=1/5$ and $4$ at $\alpha=1/10$ |

No fatal error and no gap in what the note itself claims. The note never states the general statement. Issues 1 and 2 matter only if another proof uses it.

## 2. Issues

**1. The general statement fails without control of the tails.** Location: §4, if used outside §1. Severity: **fatal for the general statement**, none for the note.

*Why the proof stops.* §4 bounds $m-m^V$ by $m_{\mathbb R\setminus V}$ and then uses Lemma 7. That lemma, also in the version of §3, needs excess $o(n^{-(1+1/\beta)/3})$. For $\beta<1$ this is stricter than $o(n^{-2/3})$.
Above it, bins missing in $V$ can be replaced by extra bins in the tail. The count is then right and the contents are wrong.

*Counterexample.* Cauchy density, which satisfies (T). Fix small $\eta>0$ and start from a fit with excess tending to zero as fast as we like. Two modifications:

* (A) merge $\lfloor\eta T^2\rfloor$ disjoint pairs of neighbouring bins with contents $(1,1)$. (B) the same with contents $(2,2)$.
* Pairs of both kinds, of width $O(1/n)$ and in a fixed compact set, have a positive share. This follows from the consecutive law of L and because in an active block a bin with $k$ observations has $nF$-length at most $k+4\delta$. One merger costs $O(n^{-3})$, all together $O(\eta n^{-7/3})$.
* In both cases add the same $\lfloor\eta T^2\rfloor$ occupied bins in the right tail by §5, with $p=\delta n^{-1/3}$, $t\asymp p^2$ and $c\delta\ge\eta$. Insert the grid points one at a time. Each insertion raises the count by at most one, so the number can be hit exactly.
  At most one bin is then only partly refined. By (2) of GD its remainder costs at most $Ct\log^2n/n=o(tp)$. The total cost is $O(\delta^3n^{-1})$.

Both fits have excess $O(n^{-1})=o(n^{-2/3})$ and count $(\kappa I+o(1))T^2$. Their numbers of singletons differ by $2\lfloor\eta T^2\rfloor$. So at least one of the two sequences violates the Borel law. $\square$
The same works for every tail $x^{-1-\alpha}$, $\alpha>0$, since $(2+1/\alpha)/3>2/3$.

*Repair.* What is true, with (T), $I>0$ and $m(H_n)/n^{2/3}\to\kappa I$:

* (a) excess $o(n^{-2/3})$ **and no escape of bins**: for the sets $V_h(G)$ of L,
$$
\inf_{G,h}\ \limsup_n n^{-2/3}m_{\mathbb R\setminus V_h(G)}(H_n)=0. \tag{E}
$$
* (E) is automatic for excess $o(n^{-2/3})$ if the **support is bounded**: in §3 drop the density cut-off and use $\sum_J|J|\le|{\rm support}|$. The extra charge is $Cn\sqrt{\tau_n}=o(n^{2/3})$.
* (E) is automatic for excess $o(n^{-(1+1/\beta)/3})$ if $Q(t)=O(t^\beta)$, $\beta<1$, by §3 as written. For $\beta<1/6$ this is stricter than $n^{-7/3}$.
* (E) is automatic for excess $o(n^{-7/3})$, with no condition on $Q$. By §2, applied to bins meeting $G$ (these lie in $V_h$ if Lemma 1 of L is used at $h/2$), $\liminf m^V/T^2\ge\kappa I_G$. So $m-m^V\le(\kappa I-\kappa I_G+o(1))T^2$.

**2. The crossing limit needs a packing argument for excess $o(n^{-2/3})$.** Location: §4, "the crossing limit on $G$". Severity: **gap for the general statement**, none for the note.
Step 4 of Proposition 5 of L is written for $n\tau_n\to0$: one local replacement at the chosen place must gain more than $\tau_n$. With $\tau_n=o(n^{-2/3})$ the product $n\tau_n=o(T)$ may tend to infinity. L is therefore quoted within its hypotheses in the note, but not in the general statement.

*Repair (I checked that it closes the step).* For $R,\delta>0$ let $A_{R,\delta}$ be the set of places $t_0\in TF(G)$ for which some knots $p<q$ of $H$ in $[t_0-R,t_0+R]$ satisfy $n\bigl(L_{[p,q]}(H)-\inf_\pi L_{[p,q]}(\pi)\bigr)>\delta$.
At least $|A_{R,\delta}|/(4R)$ of these windows are disjoint, and the improvements in them add up. Hence
$$
|A_{R,\delta}|/T\le4Rn\tau_n/(\delta T)\to0 .
$$
So at a random place the local excess tends to zero in probability, for the fixed sample path. In Step 4 of L the inequality holds with an extra $\delta$ outside a set of vanishing probability. Let $n\to\infty$, then $\delta\to0$. The other parts of L §§2 to 4 use only $\tau_n\to0$ (Lemma 1) and the energy bound $\Lambda T$, which holds for $n\tau_n\le T$.
This is the argument sketched at the end of tolerance.md, section 4, and in part 2 of Theorem 1 of mean-constant.md. It must be cited or written if §4 is used for estimators.

**3. Moments of $\Xi_U$ and $K_J$.** §3. Minor. The proof gives a different majorant $\Xi_U^{(p)}$ for each $p$. Either take $\Xi_U=\inf_{p\in\mathbb N,\,p\ge4}\Xi_U^{(p)}$, or say that one large even $p$ is fixed first (the concentration step for $K_J^2$ needs moments of order $2p$). Both work.

**4. Order of the two operations on terminals.** §3. Minor. Say that $a<t$ refers to the original terminal and that pieces of a retained one have average at least $a/2$. Then the width bound, the comparability and $n|J'|\operatorname{Var}_{J'}^2\le2a'$ all hold with absolute factors.

**5. Error term under the root.** §4. Minor. In the display of L §7 the number of failures also occurs inside $\sqrt{j_n\log n(\cdots)}$. After the replacement it is bounded there by $S_V=O(T^2)$, which is all that is needed. One clause.

**6. Odd $r$.** §2. Minor. For odd $r$ the last piece holds one crossing and is left alone. $\lfloor r/2\rfloor\ge(r-1)/2$ gives the factor $2$ in $C_G$. Also say that each pair of crossings lies strictly inside its piece, which gives both the point of $G$ and the margins $\xi/(C_0n)$.

**7. The split of the straddling bin.** §5. Minor. $\mu$ may be large or $f$ unbounded on the left portion. This is harmless, since the saved bias is at least $cp\mu^2/t$ and the noise at most $C\mu\log n/n+Ct\log^2n/(n^2p)$. The ratios are at most $C\log n/(np)$ and $C(\log n/(np))^2$. Two lines would help.

**8. A stronger upper half is available.** §1. Optional. The upper count needs only excess $o(n^{-\max\{1,(1+1/\beta)/3\}})$ with L as quoted. With issue 2 it needs $o(n^{-(1+1/\beta)/3})$, and $o(n^{-2/3})$ for bounded support. This replaces the $c_fn^{-2}$ in L §10 and drops the assumption $\inf f>0$ in tolerance.md. By §5 the exponent is sharp for exact power tails.

## 3. What I rederived

**§2.** Between robust crossings $i$ and $i+1$, $X$ falls continuously through zero, so the knot is free. Pieces $[p_{2i},p_{2i+2}]$ contain crossings $2i+1$ and $2i+2$, both in $G$. The piece has length at most $3h_1$ and a point of $G$, so (6.1) of L holds for each of its cuts.
With $|z|=c\xi^2n^{-2}$ the margins give $z^2w/(ab)\le\frac12\cdot2|z||\Delta|$, and $w\ge c\xi/n$ gives the gain $c_G\xi^3n^{-3}$. Loss is additive over bins, so all splits can be made at once.
*Numerical check:* $f=\frac12+x$ and its reflection, $n=300$, about 12000 bins with up to 27 robust crossings. The true decrease equals the sum of the single gains (relative error below $10^{-5}$, rounding). The smallest gain is $0.09\,\xi^3n^{-3}$.

**§3.**

* Spans in different cells are disjoint and the replacements act only inside them, so $\sum d_J\le L(H)-L_*$. The energy is at most $\frac{2n}a\bigl(|J|\operatorname{Var}_J^2+\frac{(\Delta W)^2}{n^2|\rm span|}+d_J\bigr)$ with $|{\rm span}|\ge b/(2an)$. This is the stated bound.
* At scale $s=\lambda2^{-j}$ the new term is $\Xi_U\sqrt{s\,nd_J/a}=\Xi_U2^{-j/2}n\sqrt{|J|d_J}$, since $\lambda=na|J|$. This gives (1).
* Lemma 1 of GD with $p$-th powers: $\sum_j2^{-j/2+j/p}\min(2^j,2E)^{1-1/p}\le C\sqrt{1+E}$ for $p>2$. The $p$-th norm of the window maximum gives $\sum_j2^{-j/2+j/p}<\infty$.
* $n\,Q(2t)\le Cd^\beta n^{2/3}$, and $|\{f\ge t/2\}|\le Ct^{\beta-1}=C_dR$. The extra charge is $n\sqrt{R\tau_n}$, which is $o(n^{2/3})$ exactly for $\tau_n=o(n^{-(1+1/\beta)/3})$.
* Splitting: $O_d(n^{1/6})$ pieces, extra baseline $O_d(n^{7/12})$. $\sum|J|^2\le C_dR^2n^{-1/6}$, Rosenthal, and the factor $\sqrt n$ for conditioning give the failure bound $C_{d,p}n^{1/2-p/12}$, summable for $p>18$ and at most $n^{-2}$ for $p\ge30$.
* The supremum over fits is inside: $Y_J,K_J$ do not depend on the fit, only $d_J$ does.

**§4.** Let an occupied bin between two knots have $q$ interior contacts. $X$ starts at $0$, decreases strictly between observations and is positive just before the right end. Down-passages through zero are exactly the contacts, and they alternate with up-passages. So the bin has $q+1$ observations with $X_-\le0<X$. Here $X_->-1$ is automatic. Hence
$$
\#\{\text{interior contacts in the bins counted by }m^V\}\le S_V-m^V,
$$
with equality on these bins up to observations with $X_-=-1$ exactly. Only additive $S$ from outside $[a_i,b_i]$ is lost. No property of the fit is used.

* *Ties:* knots at observations (then $X_-=0$, $X=1$, counted once), empty bins (counts repeat, but $B$ is strictly increasing on the bin of the contact, so $B=c$ has one solution), and several optimal fits (the bound is deterministic) are all harmless.
* *Numerical check:* 55000 occupied bins of arbitrary, non-optimal partitions, many with knots at observations or $10^{-9}$ beside them, $n=5,40,300$, non-monotone perturbation of a linear density. 29000 contacts, and $S=q+1$ in every bin.
* Failures have distinct contacts, as in Lemma 8(c) of L. The bin of a failure is occupied because $B$ rises on it, and it lies between two knots of the component because end blocks are excluded.
* The limsup in the note is right: $m-m^V\le m_{\mathbb R\setminus V}+2\cdot\#\text{components}$ and $I_{\mathbb R\setminus V_h}\le I_{\mathbb R\setminus G}$. $\Omega$ vanishes as $h\to0$ at fixed $G$, then $I_G\to I$. The rest of L §7 uses energy, tube time and events of the sample only. Total variation and fixed patterns follow as there.

*Quantitative form, worth stating.* Under (E) and excess $o(n^{-2/3})$, without assuming the count limit,
$$
\limsup_n\sup_k|D_k/m-p_k|\le C\,\frac{\kappa I-\ell}{\ell},\qquad \ell=\liminf_n m/n^{2/3}>0 .
$$

**§5.** Both widths are at least $p/(4t)$ because $f\le t$ on $[x_0,\infty)$. Pieces have length in $[h,3h]$, also when no grid point fits. $(H-f)^2\le H^2+f^2$ and $\int_{x_0}^\infty f^2\le tp$. $\sum N_i^2\le Cnp$ fails with probability $O(\sqrt n(np)^{-2})=O(n^{-5/6})$ for the sample.
At least $cnp$ cells beyond $x_2$ are occupied, and a bin serves at most four. The old exterior count is $o(n^{2/3})$ by Lemma 7 of L, so nothing is counted twice.

*Consequence 1.* $b=(1+1/\beta)/3$ is $\beta=1/(3b-1)$. If $p/t^\beta\to\infty$ then $tp=o(p^{1+1/\beta})=o(n^{-b})$ at $n=\lfloor p^{-3}\rfloor$. Right.

*Consequence 2.* $t\asymp p^{1+1/\alpha}$, $p=\delta n^{-1/3}$, cost $C\delta^{2+1/\alpha}n^{-(2+1/\alpha)/3}$:

| $\alpha$ | $\beta=\alpha/(1+\alpha)$ | sufficient, $(1+1/\beta)/3$ | cost exponent, §5 | cost in $\delta$ |
|---|---|---|---|---|
| 1/5 | 1/6 | 7/3 | 7/3 | $\delta^7$ |
| 1/7 | 1/8 | 3 | 3 | $\delta^9$ |
| 1/10 | 1/11 | 4 | 4 | $\delta^{12}$ |

$\alpha=1/7$ at $n^{-3}$ agrees with the older heuristic in GD, section 9. At $\alpha=1/5$ both halves of the count fail at $cn^{-7/3}$.
*Simulation* of the refinement, $n=10^4,\dots,10^7$, $\delta=1,\frac12$, $\alpha=1,\frac15,\frac1{10}$: the bound on the cost divided by $tp$ stays between $1.1$ and $1.8$. Divided by $n^{-(2+1/\alpha)/3}$ it is constant in $n$ and scales with $\delta^{2+1/\alpha}$. Occupied cells number $0.84$ to $1.05$ times $\delta n^{2/3}$.

## 4. Taken on trust

L §§2 to 5 and 7 (read closely, not refereed again), with its inputs: tube lemma, Corollary 4, uniqueness of the ground state and $\omega(r)\to\kappa$ from mean-constant.md, the exceptional-set estimate, the renewal steps of borel-law.md. Theorem 2 of tolerance.md for sharpness at $cn^{-7/3}$. The last round of tolerance.md that nobody reread (pilot with a jump, tolerance form of 4(d)) is **not** used here.
All quotations are within their hypotheses: L §§2 to 4 with $n\tau_n\to0$, Lemma 7 at $\tau\downarrow0$ in §5, the cells of the compact note in the bounded-variation form (1.1), and the interval inequality of Proposition 4 of GD, which holds for every density.

## 5. Worth keeping

Keep §4 with the exact contact identity, because it makes the Borel law a corollary of the count limit, and state it with condition (E) and the packing step if it is to cover estimators. Keep the shared budget of §3 and the two-sided criterion $Q(t)=O(t^{1/(3b-1)})$ of §5 as one theorem on tolerance. §2 can be two sentences pointing to Theorem 2 of tolerance.md.
