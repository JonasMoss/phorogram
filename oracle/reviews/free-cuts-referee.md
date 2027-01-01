# Referee report: free-cuts.md, and two additions to count-gap.md

*By an AI agent.*

**Verdict: correct after repairs.** Theorems 2 and 3, Propositions 1, 5, 6, 7 and Lemma 4 are right. Proposition 1 and its corollary use [CG, Lemma 1] outside its hypotheses. That is a real gap for Beta densities with a pole, and it has a short repair (finding 1). Two claims in the text are stronger than what is proved (findings 2 and 3). One table entry that is quoted as support for Theorem 3 is an accident of the grid (finding 4).

**The two additions to [CG]** (visible bins, Proposition 3) **are correct as they stand.**

**Two open points of the note can be closed.** Proposition 6(c) also holds for $a,b>1$ ([section 2](#2-proposition-6c-for-ab1)). There is a fixed density, constant on no interval, with $(m^+-m^-)/\sqrt n\to\infty$ in probability along a sequence of $n$ ([section 3](#3-a-fixed-density-with-a-large-gap)). So the expectation in section 7 is right for a suitable Cantor set, and "order $\sqrt n$" is too modest. Both proofs are mine and nobody has checked them.

| Item | Answer |
|---|---|
| Proposition 1, first claim, (2.1), signs | Correct |
| Proposition 1, meeting at an observation; corollary | Gap in the hypotheses, repaired (1) |
| Theorem 2, parts 1 and 2 | Correct. $L^2$ convergence is enough |
| Theorem 3, (4.1), numbers, constant $4.58$ | Correct |
| Lemma 4, Proposition 5 | Correct ("almost surely" is missing in Proposition 5) |
| Section 1, summary of the Beta family | Says more than is proved (2, 3) |
| Proposition 6 | Correct |
| Section 6 | One entry must go (4) |
| Proposition 7 | Correct |
| Section 7, fixed $f$ | First item correct and in fact proved (6). Second item: see section 3 |
| Section 8 | Sensible, two repairs of the wording (7) |
| [CG] corollary on visible bins, [CG] Proposition 3 | Correct |

## 1. Findings

### 1. Proposition 1 and its corollary: [CG, Lemma 1] does not cover these densities. Severity: gap, repaired

*Place.* Section 2, "If $z$ is an observation". Used in the corollary and in section 5, "Monotone".

*What is wrong.* [CG, Lemma 1] is stated for a **bounded** density. The conventions of the note allow $f\notin L^2$, and Beta densities with $a<1$ or $b<1$ have poles. The corollary has a second problem: a strictly monotone $f$ may have jumps at a dense countable set. Then it is not continuous off a *closed* null set, so Proposition 1 does not apply to it.

Meetings that are not observations need none of this. For them the proof is complete for every density.

*Repair.* State Proposition 1 for densities on $[0,1]$ that are continuous at almost every point and locally bounded on an open set $O$ of full measure. This covers all monotone densities (with $O=(0,1)$), all Beta densities, and all $f$ that are continuous off a closed null set. The needed form of Lemma 1 is:

> **Lemma 1'.** Let $f$ be such a density. Almost surely, if one minimizer has a knot at $X_{(i)}$ with force $\phi\ne0$, then every minimizer has a knot at $X_{(i)}$.

*Proof.* Almost surely all observations are in $O$ and are points of continuity of $f$. $V(x)$ is the least loss for the ordered sample $x$.
An occupied bin with $c$ observations and length $h$ costs $\frac{c}{nh}\bigl(\frac cn-2P(B)\bigr)$. $P(B)\to0$ uniformly as $h\to0$, because $f$ is integrable. So for $h\le h_0$ the cost is at least $\frac{c^2}{2n^2h}$, and for $h>h_0$ it is at least $-\frac{2}{h_0}$. So occupied bins of minimizers have length bounded below, locally uniformly in $x$. (By compactness this also shows that minimizers always exist on $[0,1]$, for every density.)
Take a compact neighbourhood $N\subset O$ of the sample. The map $\varphi$ in the proof of [CG, Lemma 1] can be the identity off $N$. Knots off $N$ do not move, and $P$ of a bin changes by at most $2\sup_Nf\cdot|x-x'|$. So $V$ is Lipschitz near $x$. The rest is the old proof: $V$ is differentiable at almost every $x$, and the derivative of the loss when $x_i$ and its knot move together only needs that $f$ is continuous at $x_i$. $\square$

The proof of Proposition 1 then works word for word. In the corollary, strict monotonicity excludes $\gamma(z)=0$ in all cases.

*Small wording.* "$f\notin L^2$ is allowed where minimizers exist" can be "$f\notin L^2$ is allowed". They exist.

### 2. Section 1, "The Beta family": two claims are too strong. Severity: wrong wording

*Place.* "For the others there is one crossing point $x^*(a,b)\in(0,1)$, and the simplest kind of tie occurs exactly if it is rational with a denominator that divides $n$."

* **"For the others" is false.** Lemma 4 needs $\min f>\frac12$ if $a,b<1$. For Beta$(0.1,0.5)$ the best one-bin interval is about $[0,0.0097]$, with $\frac{2P-1}{r-l}\approx11.5$ against $1$ for $[0,1]$. $f$ is monotone there, so there is no crossing. Beta$(0.2,0.6)$ and Beta$(0.3,0.95)$ are of the same kind. Write "for $a,b>1$, and for $a,b<1$ with $\min f>\frac12$".
* **"Exactly if" is proved in one direction only.** Proposition 5 assumes that the best one-bin partition is optimal for the sample. It is not shown that this happens with positive probability together with the right number of observations on the left. Write "can occur only if". Near $(1,1)$ Proposition 6(c) gives the other direction.

*What would give the other direction.* Put $j$ observations just left of $z=l+x^*(r-l)$ and $n-j$ just right of it. As the cluster shrinks, only partitions with at most two occupied bins that meet at the cluster have bounded loss. Let $G_1(u)=\int_{z-u}^z(2f-M)$ and $G_2(v)=\int_z^{z+v}(2f-M)$. If the left bin has length $u$ and a share $q$ of the observations, and the right one length $v$, the excess over the one-bin loss is
$$
\frac{q(q-G_1(u))}u+\frac{(1-q)(1-q-G_2(v))}v .
$$
Minimize over $q$. This is nonnegative for all $q$ if
$$
G_1(u)+G_2(v)+\frac{uv}4\Bigl(\frac{G_1(u)}u-\frac{G_2(v)}v\Bigr)^2\le1 .
$$
I evaluated the left side on fine grids of $(u,v)$ for pairs $(a,b)$ from $1.02$ to $1000$, and for $a,b$ between $0.55$ and $0.99$ (pairs with $x^*$ within $10^{-7}$ of an end were skipped). The maximum was $1$, taken only at the best interval. The second derivatives in $(l,z,r)$ were positive too for $a,b>1$. So "exactly if" is very likely true. It is not proved.

* "Symmetry is the case $x^*=\frac12$" reads as an equivalence. Proved is $x^*(a,a)=\frac12$.

### 3. Proposition 5: "almost surely" is missing. Severity: minor

If $z$ is an observation, a free cut need not be balanced on the null set that Proposition 1 excludes. Write "almost surely it has a free cut exactly if".

### 4. Section 6, Theorem 3 table: the entry $0.040$ for $\frac{\sin2\pi x}{2\pi}$, $n=8$, is an accident of the grid. Severity: must be corrected

*What I ran.* `tilt 3 8 0.003 20000 E`. The table does not say which $E$ was used.

| $E$ | 0 to 7 | 8 | 9 | 10 | 11 to 14, 18, 20, 24, 32 |
|---|---:|---:|---:|---:|---:|
| Share with $m^-<m^+$ | 0.078 to 0.079 | 0.035 | 0.066 | 0.040 | 0.078 |

$P_8=0.0399$ comes out for one value of $E$ only. The same value $E=10$ gives $0.132$ for the cubic at $n=6$, the number in the text. The cubic at $n=4$ is stable at $0.188$, except for $E=11$, where the program misses half of the ties ($0.094$).

*Reason.* It is not only the cubic that has further points on a chord. **For every symmetric $\psi$ the centre lies on a chord as soon as its two neighbours in $A$ are mirror images, also if the rest of $A$ is not symmetric.** This event has the probability
$$
\frac1{u_n}\sum_{k=1}^{n/2}b_k^2\,u_{n/2-k}^2=0.1875,\ 0.1119,\ 0.0808\quad\text{for }n=4,6,8 ,
$$
against $P_n=0.1875,0.0810,0.0399$. The program finds these larger numbers. For such $A$ the two losses differ, but by very little. For $\sin$ and $A=\{3,4,5,6\}$, $n=8$, I found $1.0\cdot10^{-8}$, $6.7\cdot10^{-15}$, $4.7\cdot10^{-18}$ at $\kappa=0.1,0.01,0.003$, so order $\kappa^6$. This is below the tolerance $10^{-13}$ and below double precision at $\kappa=0.003$.

*So:* "Section 6 agrees with it" (after Theorem 3) is not supported for this row. "If $\psi$ has no other coincidences" describes no $\psi$ once $n\ge6$.

*Replacement.* Equality can be tested without samples. Let $\psi$ be analytic on a neighbourhood of $[0,1]$. For a set $A$ let $\lambda_A(\kappa)$ be the least loss with the counts $A$ at places near $\frac in$. Put $t_i=\frac in-\kappa\eta_i$. Then $D/\kappa^2$ is analytic in $(\kappa,\eta)$ with a positive definite Hessian at $\kappa=0$. So $\lambda_A$ is analytic near $0$. If $m^-<m^+=1+|A|$, there is also a minimizer with the counts $A\setminus\{i\}$ for some $i$ (start with $m^-$ bins and cut at meetings). So for small $\kappa$ there is a tie on $A$ exactly if $\lambda_{A\setminus\{i\}}\equiv\lambda_A$ for some $i$. Hence **the limit of $\Pr(m^+\ne m^-)$ exists**, and it is the sum of (4.1) over these $A$.
I computed all $\lambda_{A\setminus\{i\}}-\lambda_A$ with 50 digits at $\kappa=0.01$, for all $A$, for $n=4,6,8$, and for $\psi=\frac{\sin2\pi x}{2\pi}$ and $\psi=x(x-1)(x-\frac12)$. The differences vanish exactly for the palindromes that contain $\frac n2$. The least other value was $1.1\cdot10^{-20}$, far above the error of about $10^{-45}$. So the sums are $0.1875$, $0.08102$, $0.03992$, that is $P_n$, for both. This is numerical evidence (no interval arithmetic) for equality in Theorem 3 for $n\le8$, **also for the cubic**. The sentence "these values are not evidence for or against equality" can be replaced by this.

### 5. The other tables fit the programs. Severity: minor remarks

* *Theorem 2.* My runs give all eight entries again ($0.773,0.934,0.982,0.996$ and $0.808,0.949,0.987,0.996$).
* *Beta.* 1500 samples each. All values agree with the tables within two standard errors, among them Beta$(1.05,1.0814)$ with $0.111$ and Beta$(1.05,1.0813)$ with $0$. New: on the curve $x^*=\frac14$ Beta$(1.02,1.0323)$ gave $0.129$ and Beta$(1.01,1.0161)$ gave $0.143$ $(0.009)$ at $n=4$, in line with $0.1406$ and section 2 below.
* *Line, $n=400$.* 60 samples each at $\lambda=0.1,1,5,20$ gave $1.35,1.29,1.59,2.28$ with errors near $0.09$. This fits.
* *False and missed ties in `tilt`.* Both occur (finding 4). The columns $m^\pm$ are not usable for $\lambda\ge1$: at $\lambda=5$ $m^-=0.60\sqrt n$ against $1.59\sqrt n$ meetings. The note uses the meetings only, and says so.
* *False and missed ties in `beta`.* A false tie needs $|\gamma(z)|<10^{-8}$ without $\gamma(z)=0$. That is very unlikely for a generic density, but the program cannot tell it from a tie. It can miss a tie if the grid optimum lies in the basin of another partition, since the polishing is local, or if the first scan with tolerance $0.01$ finds nothing. It does not see ties between different histograms, as the note says. So its shares are estimates of $\Pr(\text{free cut})\le\Pr(m^+\ne m^-)$.
* The Beta$(a,a)$ rows stand under the heading "Theorem 3", but $\psi=x\log x-(1-x)\log(1-x)$ is not in $C^2[0,1]$, and $f$ is not exactly $1+\kappa\psi'$. For $a<1$ the proof still works. $f\ge1-o(1)$ excludes empty bins as in Proposition 6(c). $D$ depends on $(F-x)/\kappa$ at the inner knots only, and this converges in $C^2$ on compact subsets of $(0,1)$. So a remark is enough: Theorem 3 holds for Beta$(a,a)$, $a\uparrow1$. For $a>1$ the strips at the ends need a word.
* "Limit in Proposition 6(c)" should be "Lower bound in Proposition 6(c)".
* Give the value of $E$ for every `tilt` run.

### 6. Section 7, "For one fixed $f$ (not proved)": the first item is proved, and more can be said. Severity: minor

The heading covers a proved and an unproved claim. The first is right. Let $f$ have $s$ pieces, on each of which it is strictly monotone (or zero). In a bin that meets $p$ of them $f-\bar f$ changes sign at most $2p-1$ times, and at most $p$ times if $f$ is continuous. Between two neighbouring zeros of $\gamma$ there is a sign change. So there are at most $2p-2$ zeros inside, or $p-1$. Sum over the bins of a minimizer in which equal neighbours are merged. **A minimizer has at most $2(s-1)$ free cuts, and at most as many as $f$ has turning points if $f$ is continuous.**

*Generic case.* [cantor-densities.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/cantor-densities.md), Lemma 2, is about ties between different histograms, and the note should cite it. The least loss is concave in $f$. So for $f_\theta=f+\sum\theta_i\varphi_i$, with $\varphi_i$ dense among the functions of mean zero, for almost every $\theta$ and all $n$ the optimal *histogram* is almost surely unique. Take the $\varphi_i$ and the size of $\theta$ such that $f_\theta$ is still tame with the same number of pieces. Then $m^+-m^-$ is bounded by the number above, for every $n$. **So for generic tame $f$ the gap is $O(1)$ and not only $o(\sqrt n)$.** The same remark answers the third item of section 9 for almost every $\theta$: there two different histograms do not tie.

### 7. Section 8: two repairs of the statement. Severity: minor

* "Without points on a chord" was defined for the points $\frac in$ and one $n$. For $n\to\infty$ say "$\psi$ is affine on no interval".
* Say that only $u\in H^1$ is allowed, since $\mathcal B$ has infinite energy on large $K$. Then a minimizer exists: a sequence with bounded energy has a subsequence with $u_k\to u$ uniformly and weakly in $H^1$, and $K_k\to K$, and then $u=\mathcal B+\lambda\psi$ on $K$ and $u$ is affine off $K$. That $u$ is unique should be part of the conjecture.
* "Suitably normalized" can be made precise. It should be the occupation density $\lim_{\epsilon\to0}\frac1{2\epsilon}|\{t:|\mathcal B+\lambda\psi-u|<\epsilon\}|$. At $\lambda=0$ this is the Rayleigh variable. $u$ depends on the whole path, so that the limit exists is part of the conjecture.

The scaling $\kappa=\lambda/\sqrt n$ and the exponent $\frac13$ are right: the local unit is $\lambda^{-2/3}$, and the count is of order $\sqrt n\,\lambda^{1/3}$.

### 8. Small points

* *Section 1, table, row "$f$ symmetric".* The centre is one point on a chord. There may be others, depending on $\psi$. (Three points of the cubic are on a line exactly if $i+j+k=\frac{3n}2$.)
* *Section 1, "Any small tilt without such coincidences has $m^-=m^+=1+|A|$".* Add "with probability tending to 1, for fixed $n$".
* *Section 3, remark.* "For most $\kappa$ the balance fails at a higher order, and the cut is used" is not proved. For analytic $\psi$ finding 4 gives the correct form: for all small $\kappa$, or for none.
* *Section 4, law of $A$.* "For this probability let $c_k$ be ..." should be "To see this, let $c_k$ be ...".
* *Section 4, size of $P_n$.* The renewal statement is right, and it is a case of the theorem of Chover, Ney and Wainger. The quotation can be avoided. Let $a_k=b_k^2$, and let $a^{*r}$ be the convolution powers. One of $r$ parts of $m$ is at least $\frac mr$, so $a^{*r}_m\le r\rho^{r-1}\sup_{k\ge m/r}a_k\le Cr^4\rho^{r-1}a_m$. For fixed $r$, $a^{*r}_m/a_m\to r\rho^{r-1}$, since all parts but one stay bounded. By dominated convergence $v_m/a_m\to\sum_rr\rho^{r-1}=(1-\rho)^{-2}$.
* *Section 5, direction formula.* For $a,b<1$ add the reason. $F_{a,b}(x)-x$ is analytic near $(1,1)$ with gradient $(x\log x,-(1-x)\log(1-x))\ne0$, so its zero set is a smooth curve there. For $a,b>1$ see section 2.
* *Section 5, "Large $n$".* Correct as stated. [V, Theorem 1] covers the limit law also for the unbounded Beta densities. The bound on $m^+-m^-$ is not proved for them.

## 2. Proposition 6(c) for $a,b>1$

> Let $0<j<n$, and let $(a,b)\to(1,1)$ with $a,b>1$ and $x^*(a,b)=\frac jn$. Then $\liminf\Pr(m^+\ne m^-)\ge b_jb_{n-j}/u_n$.

*Proof.* Put $a'=a-1$, $b'=b-1$, $\kappa=a'+b'$. Let $[l,r]$, $M$ be as in Lemma 4, $h=r-l$, $z=l+\frac jnh$, so $\gamma(z)=0$. Limits are for $\kappa\to0$.

*The strips.* $\int(2f-M)_+=1$ and $f\to1$ in $L^2$ give $M\to1$. $f(l)=\frac M2\to\frac12$. So $l\to0$ and $l^{a'}\to\frac12$, that is $l=e^{-(\log2+o(1))/a'}$, and likewise $1-r=e^{-(\log2+o(1))/b'}$. So both are $o(\kappa)$. $\gamma(z)=0$ divided by $\kappa$ then gives $\psi(\frac jn)=0$ for every limit direction $(\alpha,\beta)$ of $(a',b')/\kappa$. So $\frac\alpha\beta$ is the number in the direction formula of the note, and $a',b'\ge c\kappa$ with $c>0$. (This also proves that formula on this side.)

*The minimizer.* Let $A=\{j\}$. For small $\kappa$ all counts at knots are $0,j,n$, and there is a minimizer with two occupied bins. There is no empty bin between them, since $f\to1$ near $\frac jn$ and the argument of section 4 applies. So the occupied bins are $[l',t)$ and $[t,r')$ with
$$
l',\ |t-\tfrac jn|,\ 1-r'\ \le2\epsilon,\qquad\epsilon=\|f-1\|=O(\kappa).
$$

*Excess over one bin.* For a bin with share $q_i$ of the observations and $G_i=\int(2f-M)$ over it, the loss is $H_i(q_i-2P_i)=-Mq_i+H_i(q_i-G_i)$. The one-bin loss is $-M$. By $\gamma(z)=0$, $\int_l^z(2f-M)=\frac jn$ and $\int_z^r(2f-M)=1-\frac jn$. Put
$$
s_1=\int_l^{l'}(2f-M)\ge0,\qquad s_2=\int_{r'}^r(2f-M)\ge0,\qquad\delta=\int_z^t(2f-M).
$$
($s_1\ge0$ on both sides of $l$, since $2f-M$ changes sign there.) Then the excess is
$$
H_1s_1+H_2s_2+\delta(H_2-H_1).
$$
Let $\tau=t-z$, $d=l'-l$, $e=r-r'$. Then $H_1-\frac1h=c_1(d-\tau)$ and $H_2-\frac1h=c_2(\tau+e)$ with $c_1=\frac1{h(t-l')}$, $c_2=\frac1{h(r'-t)}$ between $\frac12$ and $2n$. $\delta=\vartheta\tau$ with $\vartheta\to1$. So
$$
\delta(H_2-H_1)=\vartheta\bigl((c_1+c_2)\tau^2+\tau(c_2e-c_1d)\bigr)\ge-C_n(d^2+e^2).
$$

*$s_1\ge\omega d^2$ with $\omega\to\infty$.* Let $l'>2\sqrt l$. On $[\sqrt l,l']$ $f$ is at least $2^{-1/2}-o(1)$, so $2f-M\ge0.4$. Hence $s_1\ge0.2\,l'\ge0.2\,d\ge\frac{0.1}\epsilon d^2$. Let $l'\le2\sqrt l$. $f$ is concave, since $a'+b'\le1$. So on $[0,2\sqrt l]$ its slope is at least its slope at $2\sqrt l$, which is at least $\frac12\bigl(\frac{a'}{2\sqrt l}-2b'\bigr)=:\omega_1\to\infty$. As $2f-M=2(f-f(l))$, $s_1\ge\omega_1d^2$. The same holds for $s_2$ and $e$.

As $H_1,H_2\ge\frac12$, the excess is at least $(\frac\omega2-C_n)(d^2+e^2)\ge0$ for small $\kappa$. All observations are in $(l,r)$ for small $\kappa$. So $\{0,l,r,1\}$ is a minimizer, and $m^-=1<2=m^+$. $\square$

*Check.* For Beta$(1.05,1.0814)$ with $j/n=\frac14$, and for three similar cases, the excess at 6000 random $(l',t,r')$ was positive.

## 3. A fixed density with a large gap

> **Theorem.** There are a continuous density $f$ on $[0,1]$ with $\frac12\le f\le\frac32$ that is constant on no interval, and $n_1<n_2<\cdots$, such that $(m^+-m^-)/\sqrt n\to\infty$ in probability along $n=n_K$.

So tameness, or something like it, is necessary in [CG, Theorem 1]. The proof uses [V, section 7] (counts on flat intervals, uniform over all minimizers) and [cantor, Lemma 2]. It is written in full but short.

**Construction.** $f_0=1$. In step $K$ choose a finite set of new disjoint closed intervals (*gaps*) in the inside of the flat intervals of $f_{K-1}$. Let $N_K$ be their union, and let $f_K=f_{K-1}+g_K$. Here $g_K$ is zero off $N_1\cup\dots\cup N_K$. On each gap it is analytic, zero at the ends, **of mean zero**, and generic: a sum $\sum\theta_i\varphi_i$ with random small $\theta_i$, where the $\varphi_i$ are polynomials with zeros at the ends of the gap that are dense among the functions of mean zero in $L^2$ of the gap. On the new gaps it is not zero. On old gaps it is so small that the limit is still analytic and not constant there. $\|g_K\|_\infty$ decreases fast, as chosen below, and $\sum|N_K|\le\frac12$. The lengths of the flat intervals tend to $0$. Then $f=\lim f_K$ is constant on no interval. As every gap has mean zero, $F_K(x)=x$ on the flat intervals of $f_K$, and $F(x)=x$ on $K_\infty=[0,1]\setminus\bigcup_jN_j$.

**Fact 1.** *Almost surely, for all $n$ and $K$, the knots and meetings of all minimizers for $f_K$ that lie in flat intervals of $f_K$ have finitely many places.* (Adjacent empty bins are merged.)

*Proof.* By [cantor, Lemma 2] all minimizers $H$ agree on each gap up to an additive constant. So they have the same jumps inside gaps, at the same finite set $C$ of places. Merge neighbours of equal height. Take a run of knots $s_0<s_1<\dots<s_{r+1}$, $r\ge1$, where $s_1,\dots,s_r$ are in flat intervals and are not observations, and $s_0,s_{r+1}$ are in $C$, or are observations, or are $0$ or $1$. There are finitely many choices of $s_0,s_{r+1}$ and of the counts. With $F(s_i)=s_i$ the loss of the run is, up to a constant, $\sum A_i/h_i$, where $h_i$ are the lengths, $A_i=q_i^2$ for the inner bins, $A_0=q_0(q_0+2c)$ with $c=F(s_0)-s_0$, and $A_r=q_r(q_r-2c')$ with $c'=F(s_{r+1})-s_{r+1}$. All $s_i$, $1\le i\le r$, are stationary, so $A_i/h_i^2=\mu$ for all $i$.
If $\mu\ne0$, then $h_i=\sqrt{A_i/\mu}$, and $\sum h_i$ determines $\mu$. So the places are determined.
If $\mu=0$, all $A_i=0$. No two neighbours are empty, so one of the end bins is occupied, say the first. Then $c=-\frac{q_0}2\ne0$. So $s_0$ is in a gap. It is an observation with probability zero, since $F(x)-x$ takes each of finitely many nonzero values at finitely many places only. So $s_0\in C$. But $A_0=A_1=0$, so the loss does not change if $s_1$ moves a little. All these partitions are minimizers. The height to the right of $s_0$ changes and the height to the left does not. So the jump at $s_0$ changes, a contradiction.
Meetings are determined by the ends and counts of their bins, and these ends have finitely many places. $\square$

**Fact 2.** *Almost surely no minimizer for $f_K$ has a meeting at an observation in a flat interval that is not a knot of it.*

*Proof.* Fix the other observations. Suppose that this happens for $x_i$ in a set $E$ of positive measure. Bins have length bounded below, and a meeting has distance at least $\frac1n$ times the length from the ends. So for $x,x'\in E$ close to each other the partition $P(x')$ is also allowed for the sample with $x_i=x$, with the same loss, and conversely. So $P(x')$ is a minimizer for the sample with $x$, for all $x'\in E$ near $x$. Its bin has a point $l+\frac jc(r-l)$ at $x'$. So infinitely many places occur, against Fact 1. $\square$

**Choices in step $K$, in this order.**

1. *$N_K$.* For all $k<K$ the finite sets of Fact 1 for $f_{K-1}$ at sample size $n_k$ hit $N_K$ with probability at most $4^{-K}$. This is possible: place small gaps at random, and let their size tend to $0$. The gaps also make the flat intervals $S$ of $f_K$ so short that $\sum_S\sqrt{p_S}R_S\ge K+2$ with probability at least $1-2^{-K-1}$. ($\sum p_S\ge\frac12$, so the mean is at least $c/\max\sqrt{p_S}$, and the variance is bounded.)
2. *$g_K$*, so small that all closeness conditions of earlier steps hold.
3. *$n_K$*, so large that with probability at least $1-2^{-K}$ every minimizer for $f_K$ that uses all its meetings has in total at least $(K+1)\sqrt{n_K}$ different counts at knots inside flat intervals. This is [V, section 7], items 1 to 5, as in [cantor, Lemma 3].
4. *Closeness.* If densities $h_i\to f_K$ uniformly, every sequence of minimizers for $h_i$ has a subsequence that converges to a minimizer for $f_K$, and limits of knots and meetings are knots and meetings. So for a closed set $N$ the probability that some minimizer has a knot or meeting in $N$ is upper semicontinuous at $f_K$. Hence there is $\delta_K$ such that for every density within $\delta_K$ of $f_K$, for all $k\le K$ and sample size $n_k$, and for $N=N_{k+1}\cup\dots\cup N_K$ and also with $N_{K+1}$ added (which is chosen before $g_{K+1}$), this probability is at most the one for $f_K$ plus $4^{-K}$. The change of the law of the sample is included, as it is at most $n_k\delta_K$ in total variation.
   Also, if minimizers $P_i$ for $h_i$ use all their meetings and tend to $P$, then for large $i$ every count at a knot of $P$, and every count at a meeting of $P$, is a count at a knot of $P_i$ near the same place: $A_{P_i}$ crosses the level there. (Meetings at observations are excluded by Fact 2.) So for densities within $\delta_K$ of $f_K$ the bound in item 3 holds with $K\sqrt{n_K}$, with probability at least $1-2^{1-K}$.

**End.** Let $k$ be fixed. By items 1 and 4, for $f$ and $n=n_k$, some minimizer has a knot or meeting in $\bigcup_{j>k}N_j$ with probability at most $C4^{-k}$. Off this event take a minimizer $P$ for $f$ with $m^+$ bins, and a flat interval $S$ of $f_k$. All knots of $P$ in $S$ are in $K_\infty$, where $F(x)=x$. So bins of $P$ with both ends in $S$ have $\bar f=1$, and their loss is $\sum h_i(H_i^2-2H_i)$. Dropping all knots between the first and the last knot in $S$ keeps the mean height, so by convexity it does not raise the loss. So the result is a minimizer. This holds for all $S$ at once. Hence
$$
m^+-m^-\ \ge\ K_P-3\,\#\{S\},
$$
where $K_P$ is the number of different counts at knots of $P$ in flat intervals of $f_k$. By item 4 $K_P\ge k\sqrt{n_k}$ with probability tending to $1$, and $n_k$ may be taken so large that $3\#\{S\}\le\sqrt{n_k}$. $\square$

*What this does not show.* For a **given** fat Cantor set $K$ with small bumps, as in the note, the places of the gaps are not free, and I have no proof. The theorem is about a Cantor set that is built together with the sample sizes. Suggested text for section 7: "for a suitable $K$", with this theorem.

## 4. What I checked and found right

**Proposition 1.** The split identity with $d=\rho-\gamma$, $g=-\gamma$, the factor and the signs in (2.1), and the force at a meeting. Bins next to empty bins cause no trouble, since only the inside of one bin is used. Jumps and poles inside the bin do no harm: only continuity of $\gamma$ is used when $z$ is not an observation. In the corollary, bins of equal height are merged on the almost sure event for all minimizers at once.

**Theorem 2, part 1.** (3.1) with the constant $2\epsilon$. $X_{(i)}\to U_{(i)}$, because $|F_\kappa(x)-x|\le\epsilon$. The count at a place in $J_i$ is unambiguous. Levels reached at a knot, in an empty bin, and in an occupied bin. In the last case $0<j<c$ is automatic. Minimizers and one with $m^+$ bins exist.

**Theorem 2, part 2.** The bound for $\|\eta'\|$. Weak limits are affine between neighbouring $\frac in$, $i\in S\cup\{0,n\}$, also if several knots have the same count. Weak lower semicontinuity, with strong convergence of $\psi'+r_\kappa$. The projection. The competitor is allowed for small $\kappa$. $I_S\psi=I_S(I_A\psi)$, and equality of norms gives equality of the functions. $L^2$ convergence is enough in both parts. The table in section 1 follows, with the remarks in finding 8.

**Theorem 3.** (4.1), also numerically. No empty bins. $D$ in terms of $e$, its Hessian, and convexity on the box $|e|\le C\kappa$ that contains all minimizers with these counts. The reflected partition is allowed by the sample because $A$ is symmetric. The liminf follows by Fatou's lemma. $P_2=0.5$, $P_4=0.1875$, $P_6=0.08102$, $P_8=0.03992$, $\rho=0.16540$, constant $4.5819$. $P_nn^{5/2}$ is $4.745$, $4.596$, $4.585$ at $n=100,1000,4000$.

**Lemma 4.** (a) The equation for $M$, and that the best interval is unique and does not touch $0$ or $1$. (b) The same with $M=1$. (c) The signs, exactly one zero of $\gamma$, $\gamma'\ne0$ there. The implicit function theorem applies: the derivative in $M$ is $-(r-l)$, as the boundary terms vanish.

**Proposition 6.** $\partial\log B=-1$ at $(1,1)$ in both variables. $\psi$ is right. The remainder is $O(\kappa)$ in $L^2$, since $e^y-1-y\le\frac{y^2}2e^{|y|}$ with $y=\kappa(\alpha\log x+\beta\log(1-x))+O(\kappa)$. Convexity of both functions, one positive ratio per triple. (c) $f\ge\frac1B$ for $a,b<1$, the sign argument from (2.1), and $b_1b_3/u_4=0.1406$, $b_2b_6/u_8=0.0260$. The direction formula, its value $0.6226$, and that it increases (numerically). Monotone densities include $a=1$ and $b=1$: $f$ is strictly monotone on $(0,1)$ unless $a=b=1$.

**Proposition 7.** The bound by periodicity, the factor $1-2\kappa$, and the law of the cell counts. The more general form with $1+g$ is right too.

**[CG], corollary on visible bins.** Merging gives a minimizer with $m^{\rm vis}(H)$ occupied bins. At most three of them have their first observation in $S_k$. The claim of [CG, section 4] holds almost surely for all pairs of minimizers with one $Z_n$, so the supremum over $H$ is covered. The limit law follows from that of $m^-$. "And nothing else" means up to $o(\sqrt n)$.

**[CG], Proposition 3.** All steps: $\|H-1\|\le2\kappa L$, the exclusion of other counts and of the count $j$ at the clusters, the bounds $\frac12(\Delta e)^2/h$ for empty and $-16n\kappa L\max e^2$ for occupied bins, $\max e^2\le\int(H-1)^2$. The two consequences on symmetry and on rational $r$ are right.

## 5. What I could not check

* The inputs [V], [NL], [A], [T]. I took them as given, also in section 3.
* The theorem of Chover, Ney and Wainger in its source. Finding 8 makes it unnecessary.
* The "expected" statements: almost every Beta density, and equality in Theorem 3 for all $n$.
* The conjecture of section 8. I only checked that it is well posed after finding 7, and its scaling.
* "Exactly if" in finding 2 is supported by numerics only.
