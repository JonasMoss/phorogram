# Referee report on the upper bound in `many-knots-rate.md`

*Written by an AI agent (Claude), not the author of the note. No human has checked it.* I read sections 1 to 4 of [many-knots-rate.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/many-knots-rate.md) and looked for an error in every step. The lower bound (section 5) is not part of this report.

## 1. Verdict

**Theorem 1 and Theorem 3 are correct as stated, given the quoted inequalities of Doob and Rosenthal.** I found no error in the proof and no gap that needs a new idea. $K$ depends only on $\int f'^2$. The exchange argument in section 3.6, case 4, is exact.

One sentence outside the proof is false (point 1). It is a remark, and nothing in Theorem 1 or 3 uses it. The other points are wording.

## 2. Points

**1. Error in a remark, not in the proof. "A knot of the free optimum sits at an observation."** *Place:* section 1, "What happens near $G=n$". *Reason:* this is false. Let $n=1$, $f(x)=2x$ and $X_1=0.6$. A partition has at most one bin $(a,b]$ that contains $X_1$, and the loss is $\frac43-2(a+b)+\frac1{b-a}$. For fixed $a$ its derivative in $b$ is $-2-\frac1{(b-a)^2}<0$, so $b=1$. Then $-2+\frac1{(1-a)^2}=0$ gives $a=1-\frac1{\sqrt2}\approx0.293$, with loss $\approx0.162$. A knot at the observation gives $0.633$ or more, and no knot gives $0.333$. So the only optimal knot is not at an observation. This is not special to $n=1$. With observations (both one-sided values) and a grid as candidates, for $n=200$ and $f=2x$ about one third of the optimal knots were not at observations (402 of 1247). *Effect on the proof:* none. Section 4 goes to $L_*$ through $L_{\mathcal K_J}\downarrow L_*$ and never uses where the optimal knots are. *Effect on the heuristic order $\frac1G$:* probably none, since a knot that is not at an observation can be rounded without crossing one. *Repair:* "A knot of the free optimum is at an observation or between two of them. In both cases ...".

**2. Minor. The constant $c_1$.** *Place:* section 3.1. $c_1$ and $A$ "depend only on $M$", and the theorem says $K$ depends only on $Q$. *Repair:* choose them for the upper bound $1+\sqrt Q$ of $M$. All conditions on $c_1$ and $A$ are monotone in $M$. Also say the order of choice once: $M$, then $c_1$ (Lemma 7(a), case B), then $A$ (Lemma 7(a), case A), then all $K_r$. There is no circle: the constant in case B, $N\le8M256^m+64^m$, contains neither $c_1$ nor $A$.

**3. Minor. $R_\delta$ is not written down.** *Place:* section 4, one step. The statement "for every $S$ almost surely" has uncountably many $S$. It is true because $R_\delta$ does not contain $S$. *Repair:* define $R_\delta$ as the positive part of the right side of Lemma 4 minus $L_{\mathcal K}$. Then the inequality holds for every sample and every $S$, also for $S$ chosen from the sample, and also if $L_S$ is not measurable.

**4. Minor. The other convention, bins $[i,j)$.** *Place:* section 4, last step. The note only treats the limit $J\to\infty$. A set $S$ that depends on the sample can contain observations, so $F_n(s)$ and $F_n(s-)$ differ there. *Repair:* one line. The supremum in $X_k$ is the same if left limits are added, and the points of $\mathcal K_j$ are almost surely not observations. So Lemma 4 holds with the same $R$.

**5. Minor. Lemma 0 is used for a conditional law.** *Place:* Lemma 7. The noise is the empirical process of $N$ points with the law $P(\cdot\mid B)$, and $\theta$ takes the place of $p_W$. Lemma 0 only uses that the law has no atoms, so this is right. It is used from $k$ to the left as well. *Repair:* state Lemma 0 for any law without atoms and any number of points.

**6. Minor. Fixed blocks.** *Place:* case 4. "Let $m$ be the least level at which $k$ is calm" is a choice from the data, while the redrawing needs $k$ and $m$ fixed. The proof does it right: $k$ and $m$ are fixed first, and the choice goes into the event $\mathcal E(X)$. *Repair:* say that $\mathcal E(X)$ is a function of $X$ only, and that $\phi_k=0$ if $k$ is not a knot. This is the point where such an argument would normally fail.

**7. Minor. Lemma 6, case A.** $\mathbb E[X_k^2;X_k>A]\le\mathbb EX_k^8$ needs $A\ge1$. It holds, since $A\ge2c_1^{-1/2}\ge2\sqrt2$. Say so.

## 3. What I verified by hand

I did the algebra of each lemma again.

* **Lemma 0.** $\frac{E(t)-E(l)}{1-P(l,t]}$ is a martingale, since the remaining points are independent on the complement of $(l,t]$. $p_W\le\frac12$ gives the factor $2$. Doob is used with exponent $2r\ge2$ and Rosenthal with exponent $2r\ge2$ for centred independent summands. Both are inside their range.
* **Lemma 1.** Both sums and the constant $8$.
* **Lemma 2.** The tax. After $k$ is removed the merged mean differs from the old ones by $\frac b\lambda\phi_k$ and $\frac a\lambda\phi_k$, which add up to $\phi_k$. The penalty: $\frac{ab}{\lambda^2}\le\frac14$. All five claims follow, for any flags, also flags that depend on the path.
* **Lemma 3.** The sum over $e=p^24^{-j}$ gives $p^2+4\sqrt3Vp$. One bin is covered by the summand $1$.
* **Lemma 4.** The set $S'$, also its last gap. Order and mean of the random rounding. $\hat w\ge\frac w7$. The expansion of the squares, also for $\hat w=0$. Both cases for the short bins: $\Xi$ may be evaluated on all of $I\cup J$, and every point is covered at most three times. The bias, also if $\hat I$ and $I$ are disjoint. The number of short bins never enters. This is why very short bins do no harm.
* **Lemma 5.** Same expansion. Two odd knots cannot cross.
* **(3.1) and Lemma 6.** The constant $16$, also for $W_k$ cut off at an end point. $h\ge1$ and $h<1$. In case B the mean over pairs of observations.
* **Lemma 7.** All drifts and moments. (a) uses $\theta\le\frac3{2\cdot256^m}$, so the drift is at most $\frac A4\sigma$ for every $m$. (c) the drift is exactly half of $A_{m-1}\sigma$, and the noise gives $4^{-2rm}$. The conditions $k$ regular and $k$ calm are both needed and both available. The estimates for $\nu$ near $\sqrt{c_1}$ keep the term $np_W$ of Rosenthal, so no Gaussian behaviour is assumed for $d$ near $\frac1n$.
* **Lemma 8.** The knots of the partition for $X$ other than $k$ are at distance at least $2\varrho_m$, so their flags do not change. The partition that is optimal for one path is only used as a competitor for the other one, and Lemma 2 is applied to $Z$ with the flags of $Z$.
* **Exchange.** Given the counts in the two blocks and the points outside, the points of $X$ and $Z$ in the blocks are independent with the same law. So $(X,Z)$ and $(Z,X)$ have the same law exactly. "Calm at level $m$" depends on the counts only. After the exchange, $\Lambda_k(X)$ and the calm event are functions of $X$, and all the rest is in $J$.
* **Section 3.6.** The four cases cover every flagged knot. Knots near $0$ and $1$, where the blocks leave $[0,1]$, are in cases 1 to 3, because case 4 forces both bins to be longer than $2\varrho_\ell$. The exponents:
  * case 1: $\mathfrak r^{1/4}\delta\le K$ and $\frac{n^{1/12}}{nq}\le\frac1q$;
  * case 2: $\frac5{32}<\frac12$, and $\frac5{96}-\frac13+\frac{12}{100}<0$;
  * case 3: $\mathfrak r^{3/2}\mathfrak r^{-3/2}$, and $n^5n^{-6}=\frac1n\le q^{-1/4}$ for $q\le n^4$;
  * case 4: $256^{7m}4^{-30m}=4^{-2m}$, and $q^{2\eta+1-3/2}\le q^{-2\eta}$.
* **Zeros of $f$.** They are in case 1. $f\in H^1$ gives the square in (3.1), and this square is needed. On regular points $f$ varies by at most the factor $2$ on $W_k$, and $y_k$ may be as small as one likes. No constant contains $\frac1{\min f}$.
* **Section 4.** The meshes: $\frac d2\le\delta_0\le d\le2\delta_0$ and $\delta_0\ge\frac1{2n}$. One step costs its own $p$, and the penalty of one level is not carried to the next, because each step starts again from $L_{\mathcal K_{j+1}}$. So taxes are paid once per level, and the sum is geometric with ratio $2^{-1/2}$, then $2^{-\eta}$. The case $q>n^4$ and Theorem 3(b): $\mathrm{dbl}_k$ implies two observations closer than $2\delta$. All bounds are in the mean, and the last limit is monotone convergence with $0\le L_{\mathcal K_0}$ and $\mathbb EL_{\mathcal K_0}<\infty$. The set $S$ enters only in the first step.
* **Theorem 3(a)** for $n\le G<\frac n{c_1}$: a grid of width $\frac1G\le\frac1n$ is $\frac1n$-fine, so Theorem 1 applies.

The Hardy and Littlewood inequality is not used in the upper bound. The bound on $\Xi$ replaces it, and only its mean at a fixed $t$ is needed.

## 4. What I verified by computer

My own C++ program, about fifteen seconds in total. Densities $2x$, a density that is $0$ on $[\frac14,\frac34]$, and $1+\cos6\pi x$.

* *Algebra.* Exact dynamic program over pairs of knots, 1500 random cases with $n$ from $1$ to about $1000$, random flags and random $p$. Lemmas 1, 2, 3, the expansion, the $z^2$ bound, the short-bin term and the bias of Lemma 4 (average over $U$ exact), and Lemma 5 with explicit constants. No violation. The constants in Lemmas 4 and 5 are far from sharp, so there the test only checks the identities.
* *Lemma 8* with true redrawn samples and true flags of the type $X_k>A$: 3409 cases, no violation of either of its two inequalities. Equality occurs.
* *Proposition 9, case B*, $n=8$ and $n=40$, $q\le16$: the mean of $\sum\phi_k1_{\mathrm{dbl}_k}(1+X_k^2)$ falls fast in $q$. There are few repetitions for large $q$, so this is weak evidence.
* *Theorem 1 with $S$ chosen from the sample.* $S$ is a fine set without the open intervals of length $d$ around the optimal knots. $n=30,200,800$ and $n^{-1/3}\ge d\ge\frac1n$. The mean of $\sqrt{n/d}\,(L_S-L_*)$ stays bounded: between $0.15$ and $0.33$ for $2x$, and between $0.7$ and $2.2$ for the two densities with zeros inside. It does not grow with $n$ or with $\frac1d$.

## 5. What I did not check

* Theorem 2 and section 5, the simulation in section 6, and the scripts of the note.
* The numerical size of $K$. The proof gives a very large one.
* The older notes that section 1 names as sources. The upper bound does not need them, all steps are in the note.
* Lemma 7 and the bound on $J$ by simulation. I checked them by hand only.
