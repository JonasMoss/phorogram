# Referee report on `practical-first-estimate.md`, sections 1 to 3

*By an AI agent. I rederived every step of sections 1 to 3 by hand. I read [bounded-variation.md](../notes/bounded-variation.md), in Lean the statements of `approx`, `near_sharp`, `excess_limit`, `exists_near_rule`, `oracleLimit`, `sum_leaves_le`, `exp_moment`, `est_risk`, `select_risk`, `rate_zero` and `rate_bound`, and the program [pilot.hpp](../sim/treepilot/pilot.hpp). Small computations are in section 7. No literature search was made. Nobody has checked this report. The new proofs in sections 3 to 6 need a second reader.*

## 1. Verdict

**The theorem and the corollary are correct.** I found no wrong idea. There are two gaps in step 2 (P1, P2) and a wrong citation in the corollary (P3). All three have repairs of a few lines. The rest is correct as written, apart from small points (P4).

**The proof can be made much simpler.**

* The random uniform points can be replaced by **fixed pseudo-counts**. Then the binomial step and the term $\log(N+1)$ disappear, $q$ is a function of the sample, and `near_sharp` applies as it stands (section 3).
* **The best tree** in place of the average over trees has the same proof, if it is chosen by the integrated weight (section 3).
* **$\alpha=1$** has a proof for the posterior mean at a random sample size (section 4). For the full sample it stays open.
* With **quadratic loss** in place of likelihood, half a page proves the theorem from `approx` (section 5). It needs no uniform points, no lower bound, no Hellinger distance, no changed tree with small oscillation, and no sum over levels. It is only a tool for proofs: in a test it was clearly worse at jumps.
* **The whole line** follows from that version with the proof that is already in Lean (section 6).

| Part | Verdict |
|---|---|
| Lemma 1, $\alpha\ge\frac12$ and $\alpha<\frac12$ | Correct |
| Uniform points, binomial step | Correct, but not needed |
| Step 2, changed tree, (2) | Two gaps, P1 and P2. The count of pieces and the error are right |
| Step 2, rounded shift | Correct |
| Step 3, (3) and (4) | Correct |
| Step 4, limits, cap, rare event | Correct |
| Corollary | True. The citation does not fit the random points, P3 |
| Case $f\ge c$ | Correct |
| Program and section 1 | Same prior. The integrals are rough at small counts, P5 |

## 2. Points, by severity

**P1. $f_1$ changes with $n$.** *Place:* step 2, "Let $h=f_1$", and "$C$ depends on $\theta$, $M$, $V$". *What is wrong:* $\theta=m/N$ with $m=\lceil n\theta_0/(1-\theta_0)\rceil$. So $\theta$ and $f_1=(1-\theta)f+\theta$ depend on $n$, while `approx` is for one fixed function. The note says this for the shift, but not here.

*Repair.* Use `approx` for $f$. If $p$ is a line on a piece, then $(1-\theta)p+\theta$ is a line, and
$$\int(f_1-(1-\theta)p-\theta)^2=(1-\theta)^2\int(f-p)^2 .$$
So the same trees serve $f_1$, with no larger error. Also $\theta_0\le\theta\le\theta_0+\frac1n$. So $C$ can be taken for $\theta_0$, and $1-\theta$ stays away from $0$. $\square$

**P2. Pieces cut off by $0$ or $1$.** *Place:* step 2, "all pieces with lines have at least four cells, after a change of constants". *What is wrong:* this is true for whole nodes. A long node can have only one, two or three cells inside $[0,1]$. No change of constants helps. The prior has no line there.

*Repair.* At most two pieces are cut off. If one has fewer than four cells, use the mean of $h$. This costs at most $4M^2/N=o(4^{-I})$ in all. Three things should be said with it:

* On a cut-off piece take the least squares line for the part inside $[0,1]$. Its error is at most the part of the old error. Then the mass is right, and the bound $\sqrt3\,\mathrm{sd}(h)$ is for this part. For the line of the whole node both would fail.
* The tree of `approx` may stop at a node with only one half inside, or split it. In the prior this node passes to its half. The function on $[0,1]$ is the same, and the number of pieces does not grow.
* A piece with one cell is a constant with prior probability one. $\square$

**P3. The corollary cites `near_sharp` for a $q$ with extra randomness.** `near_sharp` has the hypothesis `PilotRisk f q`, with $q_n$ a function of the $n$ observations only. An estimate that depends on $m$ random points is not of this kind. One cannot fix the points either, since the risk bound is a mean over them. *The direct argument in the note is right:* the triangle inequality holds for each value of the points, then Minkowski's inequality in $L^2$ of sample and points, and $L(\widehat H)\ge L_*$ always. So this is only a matter of citation. *Repairs:* pseudo-counts (section 3), or the mean of $q$ over the uniform points for a fixed sample, which has no larger risk by Jensen's inequality.

*Also:* "a fit within $\frac1{n+1}$ of the infimum" must be a measurable choice. `exists_near_rule` gives one, if $q$ is a function of the sample.

**P4. Small points.**

* *Lemma 1, integrals.* (1) contains $\int Z_g\,d\Pi_\alpha-K(\Pi_\alpha,\Pi)$, where both terms might be infinite. The form in section 3 avoids this.
* *$J$ in the safe version.* $2^J\ge N$ is used, not only $2^J\ge n$. Say that $J$ belongs to $N$. The program is fine, since $2^J\ge2n$ there for $n\le10^5$, and all that is needed is $2^{-J}\le C/N$ with $4\cdot2^{-J}\le8^{-I}$. The last holds for $2^J\ge n$ and small $\delta$.
* *Data in cells.* Say that $\int h\,(g/h_J)^\alpha=\int h_J\,(g/h_J)^\alpha$, since $g$ and $h_J$ are constant on cells. So Lemma 1 applies with $h_J$.
* *Prior mass.* The weights add up to less than one, since nodes with two or three cells have no line. Lemma 1 allows this, and the bound $8^{-D}$ is right.
* *$f\ge c$* means almost everywhere, and oscillations and suprema are essential ones.
* *Section 1.* "Only two integrals" is three at a cut-off node.

**P5. The program.** Its prior is the one of section 1. I compared: the levels and the shift, the length $w$ of the inner part in $\tau$, the law of $t$ and $Z$, the shares at whole nodes and at cut-off nodes (both halves of the prior, and their means), the line at the midpoints of the cells, "at least four cells", and the pass down. The rest are remarks.

* *The integrals.* [check.txt](../sim/treepilot/check.txt) shows differences of up to $6\%$ in one cell ($0.295$ and $0.279$), which the note does not mention. The cause is only the number of integration points. With $401$ points for $t$ and more for the cut-off nodes, the program agrees with the list of all trees in all three digits, in both examples. So the recursion is right.
* *The mode `exact`* still stops at nodes without observations and gives them the weight $1$. The true weight is a little smaller, since the prior mass is below one. The effect is not visible in three digits.
* *The column with uniform points* has no clipping at all, neither at $0$ nor at $\widehat B$. The note says only that the main column has no cap.

## 3. Pseudo-counts, and a shorter Lemma 1

Let $m\ge0$ be a real number, $N=n+m$, $\theta=m/N$ and $f_1=(1-\theta)f+\theta$. In the rule use the weight
$$\mathcal L(g)=\prod_{i=1}^ng(X_i)\cdot\exp\Bigl(m\int\log g\Bigr).$$
This adds $m2^{-J}$ to the count of each cell. No random points are drawn.

> **Lemma 1'.** Let $\Pi=\sum_T\Pi_T$ have total mass at most $1$, with one term for each tree. Let $\kappa=\min(\alpha,1-\alpha)$. Let $\bar q$ be the mean of $g$ under $\mathcal L^\alpha\Pi$, normalized, **or** under $\mathcal L^\alpha\Pi_{\hat T}$, normalized, where $\hat T$ maximizes $\int\mathcal L^\alpha d\Pi_T$. Then for every tree $T$ and every probability $\rho$ on the models of $T$
> $$\mathbb E\,H^2(\bar q,f_1)\le\frac1\kappa\Bigl\{\alpha\int K(f_1,g)\,d\rho+\frac{K(\rho,\Pi_T)}N\Bigr\}.$$

*Proof.* Let $r=(g/f_1)^\alpha$ and $A=\int f_1r$. By Jensen's inequality and then the inequality of the weighted means
$$\mathbb E\frac{\mathcal L(g)^\alpha}{\mathcal L(f_1)^\alpha}=\Bigl(\int fr\Bigr)^n\exp\Bigl(m\int\log r\Bigr)\le\Bigl(\int fr\Bigr)^n\Bigl(\int r\Bigr)^m\le A^N .$$
Let $D=-\log A$ and $R=(\mathcal L/\mathcal L(f_1))^\alpha$. Then $\mathbb E\int R\,e^{ND}d\Pi\le1$. For any part $\Pi'$ of $\Pi$, with $\widehat\Pi'\propto R\,\Pi'$, Jensen's inequality gives
$$\exp\Bigl(N\int D\,d\widehat\Pi'+\log\int R\,d\Pi'\Bigr)\le\int R\,e^{ND}d\Pi'\le\int R\,e^{ND}d\Pi .$$
This holds for each sample, so $\Pi'$ may be $\Pi$ or $\Pi_{\hat T}$. In both cases $\int R\,d\Pi'\ge\int R\,d\Pi_T$. So
$$N\,\mathbb E\int D\,d\widehat\Pi'\le-\mathbb E\log\int R\,d\Pi_T\le\alpha\,\mathbb E\int\log\frac{\mathcal L(f_1)}{\mathcal L(g)}\,d\rho+K(\rho,\Pi_T),$$
and the mean of $\log\frac{\mathcal L(f_1)}{\mathcal L(g)}$ is $n\int f\log\frac{f_1}g+m\int\log\frac{f_1}g=N\,K(f_1,g)$. Finally $D\ge1-A\ge\kappa H^2$ as in the note, and $H^2$ is convex. $\square$

* Steps 2 to 4 stay as they are, without $\log(N+1)$. $q$ is a measurable function of the sample, so `near_sharp` applies.
* *The random points of the note have the same bound.* For them the mean is $(\int fr)^n(\int r)^m$ exactly, which is at most $A^N$. So the binomial step can be dropped there too. That step is correct as written: $m=N\theta$ is an integer, so it is the mode, and $N+1$ values share the probability.
* *Best tree.* The average over trees and the best tree have the same theorem. Section 4 of the note has "no proof" for the best tree. The rule there is a different one: it uses $\alpha=1$, the maximum over $t$ and a fixed price $6$. The one with the integrated weight is covered.
* The program needs real counts in place of integers, and the shortcut "at most one observation" has to use the true counts.

**Can the pseudo-counts be dropped in the likelihood rule?** I have no proof and no counterexample. Step 2 needs $h\ge\theta$ in $\int(h-g_0)^2/g_0$, in the neighbourhoods and in $|t_0|\le C\,\mathrm{osc}$. The heuristic of the note is right: the Hellinger risk itself can be too large for one fixed $f$ with ever lower waves. So a proof must keep the local height as a factor. Section 5 does it with another loss.

**Can the cap be dropped?** Not by this proof. Where $\tilde q\le4M_f$, no cap is needed, since the factor $(\sqrt{\tilde q}+\sqrt h)^2$ is bounded. It is needed where $\tilde q$ is larger. A few close observations can make it large on a short interval. Even a bound like $\tilde q\le C\log n$ would not be enough, since $\mathbb EH^2=o(n^{-2/3})$ has no rate and leaves no room for a factor $\log n$. The cap is harmless, so I would keep it.

## 4. $\alpha=1$

> **Claim.** Let $Y_1,\dots,Y_N$ be independent with density $h$. Let $\Pi$ have mass at most $1$ and not change with $i$. Let $q_i$ be the posterior mean, with $\alpha=1$, from $Y_1,\dots,Y_i$. Let $I$ be uniform on the last $M$ of the numbers $0,\dots,N-1$, independent of the data. Then
> $$\mathbb E\,K(h,q_I)\le\frac NM\Bigl\{\int K(h,g)\,d\rho+\frac{K(\rho,\Pi)}N\Bigr\}.$$

*Proof.* Let $m_i=\int\prod_{j\le i}g(Y_j)\,d\Pi$. Then $q_i(Y_{i+1})=m_{i+1}/m_i$ and $m_0\le1$. So
$$\sum_{i<N}\mathbb E\,K(h,q_i)=\mathbb E\log\frac{\prod_jh(Y_j)\,m_0}{m_N}\le N\int K(h,g)\,d\rho+K(\rho,\Pi).$$
All terms on the left are nonnegative. $\square$

Since $H^2\le K$, steps 2 to 4 give the theorem for $q_I$, with $M=\lceil N/10\rceil$ for example. The factor $10$ is the one that $\alpha=0.9$ has, and at least about $90\%$ of the data are used. The mean over several $I$, or over all, has the same bound by convexity.

* $\tau$ must be computed from $N$ and not from $i$.
* The observations must be independent with density $f_1$. *Simple way:* replace each $X_i$ by a uniform point with probability $\theta$. Then $N=n$ and nothing has to be conditioned on. If $f\ge c$, do nothing. The mean over the added randomness makes $q$ a function of the sample again.

For $\alpha=1$ and the *full* sample I found no proof. For $\alpha=1$ one has $A(g)=1$, so Lemma 1 has nothing left.

## 5. A short proof with quadratic loss

**The rule.** Let $B>0$, $\lambda=\frac1{4B}$ and $z\le\frac14$. $P_n$ is the mean over the sample. Trees cut the root into halves, down to the length $\ell_0$, the least $2^{-j}|{\rm root}|$ that is at least $\frac2{nB}$. On each piece $I$ of length $w$ take
$$g=c+su,\qquad u\in[-1,1]\text{ the position in }I,\qquad c,s\in[-\tfrac B2,\tfrac B2].$$
The prior measure is flat, $z\frac{\lambda n}{4\pi}\frac w{\sqrt3}\,dc\,ds$ for each piece. This is $z\frac{\lambda n}{4\pi}$ times area in the coordinates $a_0=\sqrt w\,c$, $a_1=\sqrt{w/3}\,s$ of an orthonormal basis. The weight is
$$\exp\Bigl\{-\lambda n\Bigl(\int g^2-2P_ng\Bigr)\Bigr\},$$
and $q_B$ is the mean of $g$ under prior times weight, or the same for the best tree. All integrals are values of the error function, since the weight is a product over pieces and over $c$ and $s$. The recursion is $W=\omega_{\rm piece}+W_{\rm left}W_{\rm right}$.

> **Proposition.** Let $0\le f\le M$ on the root, where $f$ is a density or a part of one, and $B\ge4M$. If $T$ is a tree with $|T|$ pieces, none shorter than $\frac2{nB}$, and lines on them with squared error $e$, then
> $$\mathbb E\|q_B-f\|^2\le2e+62\,\frac{B\,|T|}n .$$

*Proof.* Let $\varphi=g-f$ and
$$\ell(g)=\Bigl(\int g^2-2P_ng\Bigr)-\Bigl(\int f^2-2P_nf\Bigr)=\|\varphi\|^2-2(P_n-P)\varphi .$$
$|2\lambda\varphi|\le2\lambda(B+M)<1$. From $e^v\le1+v+v^2$ for $v\le1$ we get
$$\mathbb Ee^{-\lambda n\ell(g)}\le\exp\{-\lambda n\|\varphi\|^2+4\lambda^2nM\|\varphi\|^2\}\le\exp\{-\tfrac34\lambda n\|\varphi\|^2\}.$$
So
$$\mathbb E\int e^{-\lambda n\ell(g)+\frac\lambda2n\|g-f\|^2}d\Pi\le\int e^{-\frac\lambda4n\|g-f\|^2}d\Pi\le\sum_Tz^{|T|}\le2z\le1 .$$
The second inequality is a Gaussian integral over two numbers for each piece, which has the value $\frac{4\pi}{\lambda n}$. The third is `sum_leaves_le`. As in section 3, for every $\rho$ on the models of $T$
$$\frac\lambda2n\,\mathbb E\|q_B-f\|^2\le\lambda n\int\|g-f\|^2d\rho+K(\rho,\Pi_T).$$
Let $g_0$ be the least squares line on each piece of $T$. It has $|c_0|\le M\le\frac B4$ and $|s_0|\le\frac{\sqrt3}2M<\frac B4$. Let $\rho$ be uniform on the discs of radius $r$ around $(a_0,a_1)$ of $g_0$, with $r^2=\frac B{32n}$. They are allowed, since $\sqrt3\,r/\sqrt w\le\frac B4$ for $w\ge\frac2{nB}$. Then $\int\|g-f\|^2d\rho\le e+|T|\frac B{64n}$. Each disc has the prior mass $z\frac{\lambda n}{4\pi}\pi r^2=\frac z{512}$. For $z=\frac14$ this gives $K(\rho,\Pi_T)=|T|\log2048$, and $8\log2048+\frac1{32}<62$. $\square$

**The theorem on $[0,1]$.** Let $\widehat B$ be the least power of two that is at least $8$ times the largest height of the histogram with $\lceil n^{3/4}\rceil$ equal bins. Let $q=q_{\widehat B}$.

* *Height.* On the event of step 4 the largest height is in $[\frac M2,\frac{3M}2]$, so $\widehat B\in[4M,24M)$. These are at most three values. **The loss is not negative, so on this event the mean loss of $q_{\widehat B}$ is at most the sum of the three risks.** The same sample may be used. Off the event the loss is at most $2(\widehat B^2+M^2)=O(n^{3/2})$, and the event fails with probability at most $Cne^{-cn^{1/4}}$.
* *Tree.* Take the tree of `approx` with $2^I\in(\frac\delta2n^{1/3},\delta n^{1/3}]$. Nodes of length $\ell_0<\frac4{nB}$ that are split become one piece. This adds at most $\ell_0MV\le V/n$ to $e$.
* *End.* $\limsup n^{2/3}\,\mathbb E\|q-f\|^2\le C\varepsilon\delta^{-2}+C\delta$. Let $\varepsilon\to0$, then $\delta\to0$. $\blacksquare$

*What is not needed:* uniform points, a lower bound for $f$, a tail of the prior, cells, small oscillation, sums over levels, Hellinger distance. $\delta\log\frac1\delta$ becomes $\delta$, since the prior is flat with the noise level as its unit.

*Shifts.* The root has length $2$. Set $f=0$ on the root outside of $[0,1]$. This is of bounded variation, zeros are allowed, and so **there are no cut-off nodes**. The shift need not be rounded. Averages over shifts are covered by convexity. In practice one would treat the ends as in the note, since this adds jumps at $0$ and $1$.

*Lean.* This uses `approx`, `sum_leaves_le`, `exp_moment` and a Gaussian integral. It has the form of `est_risk`, $3e+86B|T|/m$, with one sample in place of two.

**It does not replace the rule of the note.** One temperature $\lambda\sim1/B$ is right only at the largest height. At height $f$ the price is too high by a factor of about $M/f$. The likelihood has the right local scale. The two rules are related: for many pseudo-counts, $\theta\to1$, the weight $\mathcal L^\alpha$ tends to the quadratic one with $\lambda=\frac{\alpha(1-\theta)}2$, up to a constant factor. A test is in section 7.

*Advice:* keep the likelihood rule as the practical one, with pseudo-counts. Use this proposition if only a short proof of existence, or a Lean proof, is wanted.

## 6. The whole line

**Quadratic loss: yes, for every density of bounded variation on $\mathbb R$.** Use two halves of the sample, each of size $m$. On each $(k,k+1]$ compute $q_B$ from the first half for each $B$ on the list of [bounded-variation.md](../notes/bounded-variation.md), section 2, clip it to $[0,B]$, and choose $B$ with the second half as in step 4 there. Let $M_k$ be as in section 4 there.

* The proposition holds on each interval. $f$ may be a part of a density, as observations outside of the interval have $\varphi=0$.
* *A good height*, for all $m\ge m_0$, where $m_0$ does not depend on $k$, as the $M_k$ are bounded. If the list has a $B\in[4M_k,8M_k]$ with $mB\ge2$, use it. If not, $M_k\le\frac C m$, and $B=0$ costs $\int f^2\le M_k^2\le CM_k/m$.
* *Short pieces.* The change of the tree costs at most $\frac4{mB}M_kV_k\le M_k/m$, as the variation $V_k$ on the interval is at most $M_k$.
* *Too large heights.* Without observations in the interval $q_B=0$, since prior and weight are symmetric. So the last step of `piece_risk` works as before.

Together $R_k\le C\{e+(|T|+s)\frac{M_k}m\}$ for every tree $T$. This is the bound of `piece_risk` with another constant. Then `rate_zero` and `rate_bound` have the same proofs, and $\sum_kM_k<\infty$ gives $m^{2/3}\sum_kR_k\to0$. With `knot_sharp` and `lineOracleLimit` the closest histogram has the oracle's limit. The theorem is not new, as `lineOneRule` has it, but the rule is simpler and has two samples in place of three.

**Likelihood: yes, but not with a fixed share of uniform points** (sketch). Let $p_k$ be the mass of an interval. A share $\theta p_k$ is too small if $p_k\ll M_k$: my bounds then have a factor that grows like a power of $M_k/p_k$, and the sum over $k$ is not controlled. *Repair:* use a pseudo-density $b\ge M_k$ of the size of $M_k$, that is, the weight $\prod_{X_i\in(k,k+1]}g(X_i)\cdot\exp(nb\int\log g)$ for densities $g$ on the interval.

* With $h=\frac{f+b}{p_k+b}$ and $r=(g/h)^\alpha$
$$\mathbb E\Bigl(\frac{\mathcal L(g)}{\mathcal L(h)}\Bigr)^\alpha\le\exp\Bigl\{n\int f(r-1)+nb\int(r-1)\Bigr\}=\exp\{-n(p_k+b)(1-A(g))\}.$$
So Lemma 1' holds with $N=n(p_k+b)$ and a random number of observations.
* $\frac12\le h\le2$, and $h$ has variation at most $1$. So all constants in steps 2 and 3 are the same for all $k$, and the cap is the number $2$.
* The estimate of $f$ is $(\hat p_k+b)\tilde q-b$. Its risk is at most $CM_k^2(nM_k)^{-2/3}+Cp_k/n$ if $nM_k\ge1$. $\sum M_k^{4/3}<\infty$, so dominated convergence works.
* The heights $b$ are chosen by a second sample.

I did not write this in full. With such large pseudo-counts it is close to the quadratic rule, and the good local scale of the likelihood is mostly lost.

## 7. What I checked, and what not

**Lemma 1.** The two inequalities for $g^\alpha h^{1-\alpha}$ have the right exponents. They give $A\le1-(1-\alpha)H^2$ for $\alpha\ge\frac12$ and $A\le1-\alpha H^2$ for $\alpha<\frac12$. The mean of $\sum\log(f_1/g)$ is right.

**Step 2.**

* The extension of $h$ by constants to the root adds no variation. The factor $2$ from the length of the root is a constant.
* First change: at most $\ell\sum\mathrm{osc}^2\le\ell MV$, and the number of pieces goes down. Second change: at most $2V/\theta$ such nodes on each of about $3I$ levels, one more piece for each split, and new least squares lines do not increase the error. So both counts are complete.
* $|p-\bar h|\le\sqrt3\,\mathrm{sd}$ at the ends of a line, and $\mathrm{sd}\le\frac12\mathrm{osc}$. So $p\ge0.56\,\theta$.
* $8^{-I}\ge\delta^{-3}/N\ge8/N$. Means over cells of a line are its values at the midpoints, so $g_0$ is in the model. $K\le\chi^2$ uses that both have mass one.
* The shift: $\int(h(x+s)-h(x))^2\le V^2|s|$. Correct for a fixed tree of the exact shift.

**Step 3.**

* The chain rule: at a split $g_0$ has the share of $h$, and in a piece the masses of $h$, $g_0$ and $g$ in the conditional term agree.
* The bound at a line, with $\tau^2w\le\frac1N$, and $1-|t_0|\ge\frac\theta{2M}$ for whole nodes and for lines.
* Cut-off nodes: the second half of the prior has mass $1$ and mean $r_1$. The neighbourhood of $s_0$ costs $C\log N$ and has error at most $C/N$.
* The density of $t$, with $Z\le1$, and the bound $C+3\log(2+|t_0|/\tau)$.
* $x\log(2+a/x)$ increases. $\sqrt N\le(2/\delta)^{3/2}2^{3I/2}$ gives both sums over levels. $\log^2N$ is from at most $2(J+2)$ cut-off nodes.

**Step 4.** The order of the limits is right: $n\to\infty$, then $\varepsilon\to0$, then $\delta\to0$, with $C$ free of both. On $\mathcal A$ one has $f_J\le M_f\le\widehat B$, so clipping does not increase the distance. A maximum of one-sided limits exists, so some bins are nearly full. Bernstein's inequality gives the stated probability, and the heights are at most $\lceil n^{3/4}\rceil$.

**$f\ge c$ without uniform points.** Correct. $f_1=f$, $N=n$, $\theta=c$. P1 does not occur, P2 does. The constants tend to infinity for $c\to0$.

**`approx`, `oracleLimit`.** Used as stated. `approx` needs bounded variation on $[0,1]$, one fixed function, and gives all large $J$.

**Test of section 5.** Loss of $q$ in the units of the note, $16$ shifts, the same samples in each row, standard errors at most $20\%$ for *jumps* and *bump*. $H$ is the largest height of the histogram with $\lceil n^{3/4}\rceil$ bins. *Tuned* has $\lambda=0.45/H$ and price $6$ in the exponent for two more numbers. This is outside of the proposition.

| $f$ | $n$ | Samples | Likelihood trees | Quadratic, constants of the proposition | Quadratic, tuned |
|---|---:|---:|---:|---:|---:|
| slope | $10^4$ | 10 | 0.03 | 0.03 | 0.03 |
| bump | $10^4$ | 10 | 0.34 | 20.0 | 0.30 |
| jumps | $10^3$ | 40 | 2.8 | 14.8 | 7.1 |
| jumps | $10^4$ | 10 | 1.9 | 33.8 | 6.2 |
| jumps | $10^5$ | 3 | 1.5 | 26.4 | 3.0 |

So the quadratic rule is not practical with the constants of the proof, and worse by a factor of about $2$ to $3$ at jumps when tuned. The program was not kept.

**Not checked.** The Lean proofs, only statements. The tables of section 4 of the note, and the program `study.cpp` apart from the way it calls the first estimate. The sketch for the likelihood on the line. Whether the pseudo-counts change the numbers of the note: I expect about the column with uniform points, but did not run it.
