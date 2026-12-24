# Referee report on `cantor-densities.md`, sections 1 to 3

*By an AI agent.*

## Verdict

**Correct after repairs.** Theorem 1 holds as stated, given [V], if "partition" means partition of $[0,1]$ (finding 3). I found no fatal error. There are four gaps (findings 1 to 4). Each is closed below with tools already in the note. The other findings are minor.

Taken as given: Theorem 1, Lemma 1, Lemma 2 and Lemma 10 of [V] = [variance-general.md](../notes/variance-general.md). Section 4 of the note was a placeholder and was not read. Referee version: the uncommitted file of 24 December 2026, 61 lines.

| Part | Verdict |
|---|---|
| Lemma 1 | Correct for occupied bins (finding 7) |
| Lemma 2 | Correct (finding 8) |
| Contacts exactly at observations | Claim true, argument does not work as written (finding 1) |
| Consequence (a) | Correct |
| Consequence (b) | Correct, given finding 1. The count is preserved in the limit (finding 9) |
| Lemma 3 | Correct (finding 10) |
| Order of choices | Not circular. $J_K$ does not enter the $C^1$ norm |
| "Close enough" at $n_K$, $n_K'$ | The law of the sample also changes, which is not mentioned (finding 2) |
| $f'>0$ on the rises in the limit | Needs relative perturbations with a convergent product (finding 4) |
| $\{f'=0\}$, $f$ constant on no interval, limit laws | Correct (finding 12) |

## Gaps

**1. Contacts exactly at an observation (section 2, first paragraph of "Consequences"). Severity: gap.**

Two steps fail as written.

* "While $X_i$ is not a knot, the loss does not depend on its place between its neighbours." This is false if a knot lies in one of the two gaps next to $X_i$. When $X_i$ passes that knot, the counts change.
* "By Lemma 2 for the restricted problem the chord there is determined by the rest of the data." In case (b) Lemma 2 says nothing about $H$ inside a flat interval. It only gives $\int_{S_k}H$. Case (b) is where the claim is needed: at a contact at $X_i$ inside $S_k$, a small change of $A$ decides whether there is a meeting in the gap before $X_i$, in the gap after it, or in both.

*Repair.* Let $s<t$ be rational and $i\le n$. Let $\mathcal R(i,s,t)$ be the problem for samples with $X_i\in(s,t)$ and no other observation in $[s,t]$, over partitions with **no knot in $(s,t)$**. Now neither the class nor the loss depends on the place of $X_i$ in $(s,t)$. Lemma 2 holds for this class with the same proof. There are countably many triples. So for almost every $\theta$ its conclusion holds for all of them and all $n$, almost surely.

Suppose a minimizer $P$ of the full problem has $X_i$ inside a bin, with a contact at $X_i$. Take $s<X_i<t$ inside this bin, so close to $X_i$ that $[s,t]$ has no other observation and lies inside one $S_k$ or outside all of them. Then $P$ is also a minimizer of $\mathcal R(i,s,t)$. Let $\mathcal A$ be the set of the curves $A$ on $(s,t)$ of all minimizers of $\mathcal R(i,s,t)$.

*Claim: $\mathcal A$ is finite.* Given the claim, $\mathcal A$ is a function of the other observations. Each of its curves is strictly increasing on $(s,t)$, since the bin contains $X_i$. A contact needs $A(X_i)\in\{\frac{j-1}n,\frac jn\}$ with $j$ the rank of $X_i$. This leaves finitely many places for $X_i$, which has a density given the others. So the probability is zero.

*Proof of the claim.* Outside the flat intervals, and always in case (a), $\mathcal A$ has one element by Lemma 2. Let $(s,t)\subset S_k=[\alpha,\beta]$. By Lemma 2 all minimizers have the same $A=A^*$ outside $\bigcup S_j$, ends included. Let $r\le q$ be the first and last knot in $S_k$. If there is none, $A$ is the chord from $A^*(\alpha)$ to $A^*(\beta)$. Otherwise $A$ is linear on $[\alpha,r]$, $[r,q]$ and $[q,\beta]$ ([step-counts.md](../notes/step-counts.md), "Straight pieces". It only deletes knots, so it is allowed in $\mathcal R$). It is enough that $(r,A(r))$ and $(q,A(q))$ have finitely many possible values.

* If $r=\alpha$ then $A(r)=A^*(\alpha)$.
* If $r>\alpha$, the bin that ends at $r$ starts before $\alpha$. So its slope $\sigma$ is the slope of $A^*$ just before $\alpha$, and $(r,A(r))$ lies on a fixed line. Its height is one of $0,\frac1n,\dots,1$. If $\sigma>0$ this gives finitely many points.
* If $r>\alpha$, $\sigma=0$ and $r<q$, the bin that ends at $r$ is empty. Then $r\le s$, since $X_i$ is not in this bin. Let the chord over $[r,q]$ carry $c$ observations. $c>0$, since adjacent empty bins are merged. Its part of the loss is $\frac{c^2}{n^2(q-r)}-\frac{2ca}n$ with $a$ the height of $f$ on $S_k$. Moving $r$ to the left as far as $\alpha$ changes no count and lowers the loss. This is a contradiction.
* If $r=q>\alpha$ and $\sigma=0$, then also consider the bin that starts at $q$. If $q=\beta$ the point is fixed. If $q<\beta$, its slope $\sigma'$ is that of $A^*$ just after $\beta$. So $(q,A(q))$ is on two fixed lines. Either they meet in one point, or they are equal and $A$ is the same curve for every place of $q$.
* The point $q$ is treated in the same way from the right. $\square$

**2. The law of the sample changes with the density (section 3, "By consequence (a), at the sample size $n_K$ the counts of every density close enough to $g_K$ are those of $g_K$"; also the choice of $\beta_{K+1}$ and "Limit"). Severity: gap, one sentence.**

Consequences (a) and (b) compare the minimizers for two densities on **the same sample**. The theorem needs the count for $f$ on a sample **from $f$**. The note never makes this step.

*Repair.* $\|P_f^{\otimes n}-P_g^{\otimes n}\|_{TV}\le\frac n2\int|f-g|$. So also ask that every later density is within $n^{-5}$ of $g_K$ in the sup norm for $n=n_K$, and of $\hat g_{K+1}$ for $n=n_{K+1}'$. Then the two samples can be coupled so that they agree off an event of probability $n^{-4}$. All counts are at most $n$, so second moments change by $O(n^{-2})$. Both conditions can be met: $J_K$ is chosen after $n_K$, and $\beta_{K+1}$ after $n_{K+1}'$.

**3. Partitions of $[0,1]$ or of the line (section 2, first paragraph, against [V, Theorem 1]). Severity: gap in the statement of the setting.**

The class of step-counts.md, section 1, consists of partitions of $[0,1]$. [V] uses partitions of $\mathbb R$, by the setting of [general-densities.md](../notes/general-densities.md). There a bin may reach beyond $0$ or $1$. These are different problems for a density on $[0,1]$. On the line $f$ is not monotone, since it falls to $0$ at $1$. So Lemma 1 does not exclude a contact in a bin $[l,r)$ with $r>1$, and consequence (a) is not proved there.

*Repair.* Say in Theorem 1 that partitions are partitions of $[0,1]$, and add this remark. *[V, Theorem 1] holds for partitions of $[0,1]$.* All observations lie in $(0,1)$. So the problem on $[0,1]$ is the problem on the line with forced knots at $0$ and $1$. Every comparison in sections 3 to 7 of [V] inserts knots, or replaces knots strictly between two knots of the minimizer. None of them removes $0$ or $1$ or adds a knot outside $[0,1]$. Lemmas 1, 5, 6, 7, Proposition 8 and Lemma 9 of [V] therefore keep their proofs. [V] itself uses this for its half-line problems, and [variance-clt.md](../notes/variance-clt.md) is written on $[0,1]$. In Lemma 10, if a flat interval starts at $\alpha=0$, then $l=0$ is a knot, and the case "$l\in[\alpha,\alpha+\omega)$" applies. The same holds at $1$. $\square$

**4. Infinitely many perturbations on the same rise (section 3, "changes by at most $10\%$", "arbitrarily small in $C^1$", "A rise is never changed again, except by the perturbations, so $f'>0$ inside it"). Severity: gap in the construction, easy.**

A rise made in step $K$ is perturbed again in every later step. "Small in $C^1$" does not keep $f'>0$ in the limit: a rise has points with $\hat g'$ as small as one wants. "At most $10\%$" in every step does not help either, since $\prod0.9=0$.

*Repair.* Ask that the perturbation in step $K$ changes the derivative by at most the factor $1\pm2^{-K-5}$ at every point of every rise. This is possible. Take each $\varphi_i$ in $C^1$ with $\varphi_i'$ supported in a compact subset $D_i$ of the open rises. There the derivative $g'$ has a positive minimum. Take $\epsilon_i\le2^{-i}\,2^{-K-5}\min_{D_i}g'/\|\varphi_i'\|_\infty$, and also $\epsilon_i\|\varphi_i\|_{C^1}$ summable and small. Such $\varphi_i$ are still dense in $L^2$ in the space needed: functions that are constant near the ends of the rises and on each flat interval, and $C^1$ elsewhere, are dense in $L^2$ among the functions that are constant on each flat interval. Then on a rise $f'\ge\prod_K(1-2^{-K-5})\,g'>0$, with $g'$ the derivative when the rise was made. The same choice keeps the maximal flat intervals, monotonicity and the zeros at the ends for all $\theta$ in the cube.

## Minor points

**5. Condition (C) (section 3, "Such a density satisfies (C), by [V, Lemma 2]", and "(C) still holds").** [V, Lemma 2] has two hypotheses that are not satisfied. It has no flat pieces. It asks that $|f'|$ is monotone near each zero. With infinitely many $\varphi_i$ the supports may accumulate at the zero, and $|f'|$ need not be monotone there.

*Repair, directly.* Let the unperturbed slopes be exactly linear near each zero $z$. By finding 4 the density at any stage has $f'=c|x-z|(1+\rho)$ there with $|\rho|\le\frac1{10}$. Cut at the points $z\pm x_01.5^{-j}$. On each piece $f'$ varies by at most the factor $1.5\cdot\frac{1.1}{0.9}<2$. $f$ varies by less than a factor 2 near $z$. $p_j\asymp1.5^{-j}$ and $q_j\asymp1.5^{-5j}$, so $\sum\sqrt{p_j\log(2/q_j)}<\infty$. Finitely many pieces cover the rest of the finitely many rises. There are finitely many flat intervals, and they are maximal because $\hat g'>0$ next to them. So (C) holds for all $g_K$ and $\hat g_K$. It is not needed for $f$, and it fails for $f$.

**6. "Open conditions", "close enough" (section 3).** Consequences (a) and (b) say: for each sequence $f_j\to g_\theta$, almost surely for large $j$. The construction needs a radius $\delta$ that is fixed before the later densities are known. This follows. Let $\pi(h)$ be the probability that the count for $h$ is not of the required kind. If $\sup\{\pi(h):\|h-g_\theta\|_\infty<\delta\}$ did not tend to $0$ with $\delta$, there would be $f_j\to g_\theta$ with $\pi(f_j)\ge c>0$, against the almost sure statement and dominated convergence. In (b) take only strictly increasing $h$. State this once.

Then the final density must lie in all these balls. Write the condition out: with $\delta_K$ the smallest radius chosen so far, the total sup norm change of step $K'>K$ is at most $2^{-K'}\delta_K/4$, and the first change after $n_K$, from $g_K$ to $\hat g_{K+1}$, is at most $\delta_K/2$. Only $f$ itself has to be strictly increasing and in the balls. The intermediate $\hat g_{K+1}$ need no counts at $n_K$.

**7. Lemma 1.**

* It must say *occupied* bin. Inside an empty bin $A$ is constant and equal to the empirical distribution function in every point. So every point is a contact, a knot there has $z=0$ for all places, and the proof does not apply. Minimizers can have empty bins: for increasing $f$, a long empty stretch before the first observations can be split off with gain. This does no harm. Adjacent empty bins are merged, and the counts are of occupied bins.
* The reference is wrong. The formula is the split identity (I3), first form in (2.1), of borel-law.md, not Lemma 1 there. The constant is $c=1$. $\bar f_1,\bar f_2$ belong to the moved knot, but they are continuous in it, which is enough. In an occupied bin $z$ is strictly monotone in the place of the knot, so both signs occur. The two new bins have nonnegative counts.
* Knots strictly between observations are covered. There the count is unique.

**8. Lemma 2.** Correct. $\Phi$ is a finite minimum of affine functions and continuous on the cube. If $H$ is a minimizer at $\theta$, its affine function touches $\Phi$ from above at $\theta$. So the derivative is as claimed for every minimizer. Add the following.

* The set of bad $(\theta,\text{sample})$ is measurable, since $\Phi$ is an infimum over ordinary partitions with rational knots and is jointly Borel.
* Fubini is used for the product of uniform laws in $\theta$ and Lebesgue measure on $[0,1]^n$. The law of the sample depends on $\theta$, but it is absolutely continuous.
* The null set of $\theta$ must serve all $n$ at once, because $n_K$ is chosen after $\theta$. It does, as a countable union.
* "Dense" should be "dense in $L^2$". In (a) the difference of two minimizers is then orthogonal to all functions of mean zero, so it is constant, and it has integral zero. In (b) it is orthogonal to all functions of mean zero that are constant on each $S_k$. So it vanishes almost everywhere outside $\bigcup S_k$ and has integral zero over each $S_k$. **So $A$ agrees at every point outside $\bigcup S_k$, and at the ends of each $S_k$.** This last fact is used and should be said.

**9. Consequence (b).** Correct, with this fuller proof. $\bigl|L_{f_j}-L_{g_\theta}\bigr|\le2\|f_j-g_\theta\|_\infty$ for all partitions, without the term $\int f^2$. The minimizers $P_j$ have bounded loss, so subsequences converge in the closed class. Occupied bins cannot collapse. An empty bin can, but its two knots have the same count, so the number of occupied bins stays. The limit $P$ is a minimizer for $g_\theta$.

Suppose $P$ has a contact $x$ in a gap, inside an occupied bin, with count $i$. $A$ has positive slope there. Take a small window $V$ around $x$, inside the gap and the bin. $A<\frac in$ at its left end and $A>\frac in$ at its right end. For large $j$ this holds for $A_j$. So $P_j$ has a knot in $V$: otherwise one occupied bin covers $V$ and has a contact in it, against Lemma 1. Let $V$ shrink. $P$ has a knot at $x$, a contradiction. By finding 1 there are no contacts at observations inside bins. So every meeting of $P$ is a knot of $P$. This argument needs no difference between the inside and the outside of the $S_k$.

"$m^\pm(f_j)$ tends to the count of a minimizer" is not quite right. The full counts of different minimizers may differ, and the minimizer may change with $j$. What is proved, and is enough: **almost surely, for large $j$, $m^\pm(f_j)$ is the count of some minimizer of $g_\theta$ without contacts inside occupied bins.** Hence $\underline m\le m^\pm(f_j)\le m^+(g_\theta)$, with $\underline m$ the smallest such count.

*Check.* For $g=1$ the count with all free cuts is $\#\{i\le n:P_n(i/n)=i/n\}$. I computed the minimizer for $f=1+10^{-4}(x-\frac12)$ by dynamic programming over the observations, with both counts, and 401 points near each $\frac in$. The two counts agreed in 60 of 60 samples for $n=5$ and in 60 of 60 for $n=12$.

**10. Lemma 3.** Correct. [V, Lemma 10] and items 1 to 5 after it hold for all limiting minimizers on one event. The sentence "$m^+$ uses every meeting" in [V] is used only through this property, and the minimizers in finding 9 have it. Corollary 4 of mean-constant.md is uniform over all curves of energy at most one, so item 3 covers all minimizers at once. The envelope [V, Lemma 1] bounds the counts of all minimizers and gives third moments. State the conclusion as $\|m^+(g_\theta)-\underline m\|_2=o(\sqrt n)$. For "outside the $S_k$" say why: there $A$ is the same for all minimizers, and all meetings are knots, so the occupied bins agree except for at most two bins per end of a flat interval. The number of flat intervals is fixed while $n\to\infty$.

**11. Bookkeeping in section 3.**

* The order is $\hat g_K$, then $n_K'$, then $\beta_K$, then the generic $g_K$, then $n_K>n_K'$, then $J_K$, then the generic $\hat g_{K+1}$, then $n_{K+1}'>n_K$. Each choice uses earlier ones only. A table with this order would help. The first index is $K=0$, without $n_0'$, so "within $\frac1K$" should be $\frac1{K+1}$. Drop $n_0$ to get the order in Theorem 1. Say that $n_K$ and $n_{K+1}'$ are taken larger than all earlier ones.
* The bound on the slope is right. In a flat interval take $J$ equal cells. In each cell use a flat part of relative length $1-\eta_K$ and a rise that carries the whole increase of $\psi$ over the cell. The slope is at most $2\sup\psi'/\eta_K$, for every $J$.
* The changes sum to $C\eta$, not $\eta$. Use $\beta_K\le c\,2^{-K}\eta\,\eta_K$ with a small absolute $c$, also for $K=0$.
* "Constant on the rises" means constant on each rise, with different constants, so that $\psi$ is continuous.

**12. The limit.** Correct. Let $F_K$ be the union of the closed flat intervals of $\hat g_K$. These sets decrease. A point outside $\bigcap F_K$ is inside a rise, where $f'>0$ by finding 4, or it is one of countably many end points. So $\{f'=0\}$ is $\bigcap F_K$ up to a countable set. The note only shows $f'=0$ on $\bigcap F_K$. It should say this second half, since $p$ is the probability of the whole set $\{f'=0\}$. Next, $|\bigcap F_K|\ge\prod(1-\eta_K)\ge1-\frac\eta4$ and $f\le1+\eta$ on the complement, so $p\ge1-\eta$. $p_K\to p$ by uniform convergence and because $F_K$ decreases. An interval on which $f$ is constant would lie in $\{f'=0\}$, so up to countably many points in every $F_K$, whose intervals have lengths tending to $0$ (take $J_K\ge2$). Lyapunov's condition is $\sum q_k^{3/2}\le\max_k\sqrt{q_k}\to0$.

**13. Wording of the statement.**

* "Although $f'=0$ on almost all of the mass" should be "on mass at least $1-\eta$". It is never all of it.
* $v'\ne v$ holds exactly if $v\ne2-\frac\pi2$, because $p>0$. The conditional statement is right, and it is good that it is marked as conditional. The task description "tends to one constant along one sequence and to another along a second one" is **not** proved without this condition.
* The theorem holds for some constructed $f$, not for every density with such a set $Z$. A sentence should say so. The bullet "$f'(x)$ is not what the sample sees" is a heuristic reading, not part of the theorem.
* A true addition: along $n_K'$, $\|m^+-m^-\|_2=o(\sqrt n)$. So $m^-$ also gets the Rayleigh part there, unlike for the density $\hat g_K$ with real flat intervals, where $\operatorname{Var}m^-/n\to(1-p_K)v$.

## What I tried and could not break

| Attack | Outcome |
|---|---|
| Empty bins, knots in gaps, bins of height 0 | Harmless (findings 7, 9) |
| Several minimizers of $\hat g_K$ with different curves in $S_k$ | Allowed. Their full counts agree up to $o(\sqrt n)$ by Lemma 3 |
| Occupied bins lost in the limit $f_j\to g$ | Impossible: $\int H^2\ge\frac1{n^2h}$ |
| $J_K$ in the $C^1$ norm, circular choice | No |
| $n_{K+1}'$ depends on $J_K$, so on $n_K$ | Yes, and this is allowed. No rate is claimed |
| Lemma 3 at growing number of flat intervals | Not needed. $\hat g_{K+1}$ is fixed while $n\to\infty$ |
