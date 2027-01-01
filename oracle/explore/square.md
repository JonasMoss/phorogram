# Unbounded densities: look at the square

*Written by an AI agent. No human has read this, and no second agent has checked it. All results are **Paper** (written proof) unless marked. We have not searched for earlier work.*

**Question.** The [limit $CJ$](rule-for-rough-densities.md#1-results) is proved for densities with $f\le M$ and a condition on the roughness of $f$. Is there one natural condition without $M$?

**Answer.** Yes, for the best bins: use the roughness of $f^2$ in place of that of $f$. The reason is $f|f'|=\frac12|(f^2)'|$, so $J$ is a roughness of $f^2$. One [rule from the data](#4-a-rule) has the limit as well, for all densities on $[0,1]$ with $V_p(f^2)<\infty$ for some $p>\frac23$. Its first estimate halves a piece only if the gain is clear compared with the local height.

## 1. Results

Let $g=f^2$. Write $b_I(h)^2=\int_I(h-\bar h_I)^2$ and $V(h)=\sup\sum_Ib_I(h)^{2/3}$ over families of disjoint intervals. Condition (A) says that $V(h)<\infty$ and that these sums go to $0$ with the total length of the family, as in [the note on the rule](rule-for-rough-densities.md#1-results). The best bins before the data have the loss $\inf_\pi\mathbb EL_\pi$, and $L_*$ is the loss of the best bins after the data.

> **Lemma 1.** For every interval, $\bar f_I\,b_I(f)\le b_I(f^2)$.

*Proof.* Let $c=(\overline{f^2}_I)^{1/2}\ge\bar f_I$. As $f\ge0$, $|f^2-c^2|=|f-c|(f+c)\ge c\,|f-c|$. So $b_I(f^2)\ge c\,\|f-c\|_{L^2(I)}\ge\bar f_I\,b_I(f)$. $\square$

> **Theorem 1 (rate).** For every density on $[0,1]$ and every $n$, $\inf_\pi\mathbb EL_\pi\le10\,V(f^2)\,n^{-2/3}+\frac2n$.

> **Theorem 2 (limit).** Let $f^2$ have condition (A). Then $J=2^{-2/3}\int_0^1|D|^{2/3}<\infty$, where $D$ is the mean-square slope of $f^2$, and
> $$n^{2/3}\inf_\pi\mathbb EL_\pi\to0.8255\,J,\qquad n^{2/3}\,\mathbb EL_*\to C\,J.$$

* **One condition in place of two.** If $f\le M$, then $b_I(f^2)\le2M\,b_I(f)$. So the old conditions imply the new one. In particular, $V_p(f^2)<\infty$ for some $p>\frac23$ is enough for Theorem 2.
* **Poles.** For $f\propto x^{-\beta}$, $V_p(f^2)<\infty$ for some $p>\frac23$ means $\beta<\frac14$. This is also exactly $J<\infty$. But $V_p(f)<\infty$ for some $p>\frac23$ only means $\beta<\frac12$. So for $\frac14\le\beta<\frac12$ the old condition without $M$ allows $J=\infty$.
* **Zeros** need no extra condition.

**Simulation** ([code](square.py)). $n^{2/3}$ times the exact mean loss of greedy bins for $f=(1-\beta)x^{-\beta}$.

| $\beta$ | $0.8255J$ | $n=10^3$ | $10^5$ | $10^7$ | $10^9$ | $10^{11}$ |
|:--|--:|--:|--:|--:|--:|--:|
| $0.1$ | 0.77 | 0.60 | 0.71 | 0.75 | 0.76 | 0.77 |
| $0.2$ | 3.14 | 1.48 | 2.03 | 2.39 | 2.63 | 2.79 |
| $0.24$ | 16.58 | 2.15 | 3.29 | 4.30 | 5.26 | 6.14 |
| $0.3$ | $\infty$ | 4.33 | 8.51 | 14.99 | 25.59 | 40.56 |
| $0.4$ | $\infty$ | 23 | 110 | 511 | 2354 | 10877 |

Near $\beta=\frac14$ the limit is reached very slowly. For $\beta>\frac14$ the loss goes like $n^{-(1-2\beta)/(1-\beta)}$ (heuristic: the bin at the pole has length $x$ with $x^{1-2\beta}=x^{-\beta}/n$). This fits the last two rows.

## 2. Cutting a block

The mean loss of a fixed bin is at most $b_I^2+\bar f_I/n$, with $b_I=b_I(f)$. For a block $B$ let $V_B$ be the supremum of $\sum b_I(f^2)^{2/3}$ over families in $B$.

> **Lemma 2.** For every $\varepsilon>0$ there is a finite partition of $B$ with $\sum(b_I^2+\bar f_I/n)\le10\,V_B\,n^{-2/3}+2\bar f_B/n+\varepsilon$.

Theorem 1 is the case $B=[0,1]$.

*Full bins.* Call $I$ full if $b_I^2=\bar f_I/n$. It costs $2b_I^2=2n^{-2/3}(\bar f_Ib_I)^{2/3}\le2n^{-2/3}b_I(f^2)^{2/3}$. So disjoint full bins cost at most $2V_Bn^{-2/3}$.

*Cutting.* We may assume $V_B<\infty$, so $f^2\in L^2(B)$. Go from left to right, from the point $z$. There are two cases.

* *$b_I^2<\bar f_I/n$ for all short $I=[z,t)$.* Both sides are continuous in $t$. Cut at the first $t$ with equality. This is a full bin. If there is none, $[z,\text{end of }B)$ is the last bin.
* *$b_I^2\ge\bar f_I/n$ for some arbitrarily short $I=[z,t)$.* As $b_I^2\le\int_If^2\to0$, also $\bar f_I/n\to0$ for them. So one of them costs as little as we like. Take it.

If this makes infinitely many cuts, they converge to some $t^*$. Then $b_I^2\to0$ along the full bins, so $\bar f_I\to0$ as well. Replace all bins after a late one by a single bin that ends at $t^*$. Its mean height is at most the largest of theirs, and its bias goes to $0$. So it costs as little as we like. Go on from $t^*$. Let the allowances for the cheap bins sum to less than $\frac\varepsilon4$. The supremum of the points reached in this way with finitely many bins is reached itself, so it is the end of $B$.

*The last bin.* Let $L$ be the last bin, with $b_L^2<\bar f_L/n$. It can be short and high, so its noise is not yet paid for. Grow $L$ to the left until it is full or equal to $B$. Call the result $L'$.

* If $L'=B$ is not full, use the single bin $B$. It costs at most $2\bar f_B/n$.
* If $L'$ is full, drop the bins inside $L'$. At most one bin $I$ sticks out to the left. Cut $I\cup L'$ at one point $t\in I\cap L'$, so that the left part has length at least $\frac14|I|$ and the right part at least $\frac14|L'|$. If $|I\setminus L'|\ge\frac12|I|$, take the left end of $L'$. If $|L'\setminus I|\ge\frac12|L'|$, take the right end of $I$. Otherwise $I\cap L'$ is longer than $\frac12|I|$ and $\frac12|L'|$, and its midpoint works. The bias of a part is at most that of the whole, and its mean height is at most $4$ times that of the whole. So each part costs at most $\frac52$ times the whole.

The full bins among the others and $I$ cost at most $\frac52\cdot2V_Bn^{-2/3}$, and $L'$ alone costs at most the same. $\square$

## 3. The limit

**The slope.** Lemma 1 of [the note on the rule](rule-for-rough-densities.md#2-a-slope-almost-everywhere) works for $f^2$. It uses boundedness only for a Lipschitz bound between points that are far apart, and there the means over intervals of a fixed length are enough. So $f^2$ has a mean-square slope $D(x)$ at almost every $x$, and $\int|D|^{2/3}\le12^{1/3}V(f^2)$.

* *If $f(x)>0$, then $f$ has the slope $D(x)/(2f(x))$.* Let $u=f(y)-f(x)$ and $w=f(y)^2-f(x)^2$. Then $w=2f(x)u+u^2$, so we need $\int u^4=o(r^3)$ over $|y-x|<r$. First $u^2\le|w|$. Where $|u|\le\delta$, $u^4\le\delta^2w^2/f(x)^2$, which adds up to $\delta^2O(r^3)$. Where $|u|>\delta$, $|w|\ge\delta f(x)$, while the line $D(x)(y-x)$ goes to $0$. So there $w$ is at most twice its distance from the line, and $\int u^4\le\int w^2=o(r^3)$.
* *If $f(x)=0$, then $D(x)=0$*, since $f^2\ge0$ on both sides of $x$.

So $J=\int(f|f'|)^{2/3}$, with the mean-square slope for $f'$, is $2^{-2/3}\int|D|^{2/3}$.

**Lower bound.** It is enough to take the points with $f(x)>0$, a slope and $f(x)+|f'(x)|\le R$. The proof in [the note on the rule](rule-for-rough-densities.md#lower-bound) looks at one block at a time. There $M$ is used only for the mass $p_I$ of pieces of length at least $\eta/N$ in $B_n(x)$. By (1) there, $p_I\le(f(x)+1)|I|$ for large $n$. Before the data, the term $\frac1n\sum p_I^2/|I|\le\frac1n\int f^2$ is negligible. Then let $R\to\infty$.

**Upper bound.** Take the blocks, the cost $\mathcal E_B$ and the limit $e_T$ of [that proof](rule-for-rough-densities.md#upper-bound). At almost every $x$ with $f(x)>0$, $\mathcal E_{B_n(x)}\to e_T(x)$, where $M$ is not used. Let $Z=\{f=0\}$ and $\delta>0$.

* *Blocks at zeros.* At almost every $x\in Z$ we have $b_I(f^2)^2=o(|I|^3)$ for $I\ni x$. So there are a compact $Z'\subset Z$ with $|Z\setminus Z'|\le\delta$ and an $r$ such that $b_I(f^2)^2\le\delta|I|^3$ for all $I$ with $|I|\le r$ that meet $Z'$. Use Lemma 2 in all blocks that meet $Z'$. In the sum of their $V_B$, intervals that meet $Z'$ add at most $\delta^{1/3}$. The others lie in these blocks outside of $Z'$. That set has length going to $0$, since $Z'$ is compact, so by (A) they add $o(1)$. The terms $2\bar f_B/n$ add up to $\frac{2N}n\int f$ over these blocks. Times $n^{2/3}$ this goes to $\frac2T\int_{Z'}f=0$.
* *Bad blocks*, with $\mathcal E_B>KT$. Let $\beta_n$ be their total length. By Lemma 2 they cost, times $n^{2/3}$, at most $10\,\alpha(\beta_n)+2Nn^{-1/3}\int_{\text{bad}}f$, where $\alpha$ belongs to $f^2$. The second term is at most $\frac2T+o(1)$.
* *The other blocks.* Use the best mesh partition. The upper limit is at most $\int_{f>0}\min(e_T/T,K)+K\delta$.

Also $\limsup\beta_n\le|\{f>0,\ e_T\ge KT\}|+\delta$. Let $n\to\infty$, $\delta\to0$, $T\to\infty$ and $K\to\infty$ in this order, as before. $\blacksquare$

## 4. A rule

**Paper**, written by an AI agent. No second agent has checked it.

> **Theorem 3 (one rule).** There is a histogram rule $\widehat H$, computed from the sample alone, with this property. Let $f$ be any density on $[0,1]$ with $V_p(f^2)<\infty$ for some $p>\frac23$. Then
> $$n^{2/3}\,\mathbb E\int(q-f)^2\to0\qquad\text{and}\qquad n^{2/3}\,\mathbb EL(\widehat H)\to C\,J,$$
> where $q$ is its first estimate. The rule knows neither $p$ nor a bound on $f$. The limits also hold for all bounded $f$ with condition (D) of [the note on the rule](rule-for-rough-densities.md#1-results).

The second limit follows from the first. Step 5 of [the old rule](../notes/bounded-variation.md#2-the-rule) gives $\|\widehat H-f\|\le\|H-f\|+2\|q-f\|+(n+1)^{-1/2}$ for every fit $H$, for any $f\in L^2$. Take the best $H$ and use Theorem 2, which applies since $V_p(f^2)<\infty$ with $p>\frac23$ implies (A) for $f^2$. For bounded $f$ with (D), use Theorem 1 of the note on the rule. So only $q$ is new.

**Idea.** Start from lines on equal pieces. Halve a piece only if the lines on its halves differ clearly from the line on the whole. The limit for "clearly" is in proportion to the local height, which is estimated by the number of observations in the piece itself. It grows slowly for short pieces. Then a piece $I$ costs about $\min(b_I(f)^2,\bar f_I/n)$, and $\min(a^2,b)\le(a\,b)^{2/3}$ turns this into the roughness of $f^2$, by Lemma 1.

### The rule

Let $m=\lfloor n/2\rfloor$. Sample A is the first $m$ observations, sample B the next $m$. For a dyadic interval $I$ of length $w$, $N_I$ is the number of observations of sample A in $I$. The *step* $\widehat D_I$ is the least squares line of sample A on each half of $I$, minus the least squares line on $I$. (For the formula see step 2 of the old rule, without clipping.)

1. *Lines with a threshold.* For $K=1,2,\dots,\lfloor\log m\rfloor+1$ let $2^{j_0}$ be the largest power of two that is at most $\max(1,m^{1/3}/K)$. Take the least squares lines on the $2^{j_0}$ equal pieces. Add $\widehat D_I$ for each dyadic $I$ with $w\le2^{-j_0}$, $N_I\ge2$ and
$$\int\widehat D_I^2\ \ge\ K\Bigl(1+\log\Bigl(1+\frac{N_I}{m^{4/3}w^2}\Bigr)\Bigr)\frac{N_I}{m^2w}.\tag{1}$$
Call the result $q_K$.
2. *The old estimate.* Let $q_0$ be the first estimate of the old rule, computed from sample A.
3. *Clip* all of them to $[0,m^{1/3}]$.
4. *Choose.* $q$ is the one that minimizes $\int q_K^2-2\,\widehat{\mathbb E}_Bq_K$, with the mean over sample B.
5. *Histogram.* As step 5 of the old rule, with this $q$ and the full sample.

Only finitely many $I$ have $N_I\ge2$, so $q_K$ is a finite sum. For large $K$ (1) already forces $N_I=0$ or $N_I\ge2$, by (2) below. Step 2 is needed only for the last sentence of Theorem 3.

### Notation for the proof

Let $f$ have $V_p(f^2)<\infty$. We may take $\frac23<p<1$, since by Hölder $V_{p'}\le V_p^{p'/p}$ for $p'<p$ on $[0,1]$. $c$, $C$ are positive constants that do not depend on $f,n,K,I$, and may change. For an interval $I$ of length $w$ let $D_I$ be the step for $f$ itself (projections of $f$ in place of least squares lines), and
$$N=m\int_If,\qquad z=m^{2/3}w,\qquad u=\frac N{z^2}=\frac{\bar f_I}{m^{1/3}w},\qquad\kappa(u)=K(1+\log(1+u)),\qquad T_I=\kappa(u)\frac N{m^2w}.$$
So (1) says $\int\widehat D_I^2\ge\widehat T_I$, where $\widehat T_I$ is $T_I$ with $N_I$ in place of $N$. Two units are useful: $m^{2/3}\frac1w\frac N{m^2w}=u$, so $m^{2/3}T_I/w=\kappa(u)u$.

The steps lie in a space of dimension 2, and the spaces for different $I$ are orthogonal to each other and to the lines on the $2^{j_0}$ pieces. This space has an orthonormal basis with $|\psi|\le C/\sqrt w$, and $\int\widehat D_I\psi$ is the mean of $\psi$ over sample A. So
$$\int D_I^2\le\min\Bigl(b_I(f)^2,\ C_1\frac{N^2}{m^2w}\Bigr),\qquad\int\widehat D_I^2\le C_1\frac{N_I^2}{m^2w},\qquad\mathbb E\int(\widehat D_I-D_I)^2\le C_1\frac N{m^2w}.\tag{2}$$
Let $R(x)$ be the largest $b_I(f^2)/|I|^{3/2}$ over dyadic $I\ni x$.

### Step 1: one interval

> **Lemma 3.** For $K\ge K_0$ and every $I$, with $\mathbf 1$ for (1),
> $$\mathbb E\int\bigl(\mathbf 1\widehat D_I-D_I\bigr)^2\le C\min\Bigl(\int D_I^2,\,T_I\Bigr)+\delta_K\frac N{m^2w}\min\bigl(N^2,(1+u)^{-3}\bigr),\qquad\delta_K\to0\ (K\to\infty).$$

*Proof.* Write $|D|$ for the norm in $L^2$ and $a=(m^{4/3}w^2)^{-1}$, so $u=aN$.

*A clear step, $|D_I|^2\ge T_I/100$.* By (2), $N\ge K/(100C_1)\ge1$. If $\widehat D_I$ is used, the error is at most $C_1N/(m^2w)\le T_I$ in the mean. If not, $|D_I|^2\le2|\widehat D_I-D_I|^2+2\widehat T_I$. For a binomial count, $\mathbb E\,N_Ig(N_I)\le N\,\mathbb E\,g(N_I+1)\le N\,g(N+1)$ if $g$ is concave and increasing. So $\mathbb E\widehat T_I\le2T_I$, as $N\ge1$. The total is at most $CT_I\le100C\min(|D_I|^2,T_I)$.

*No clear step, $|D_I|^2<T_I/100$.* The error is at most $|D_I|^2+\mathbb E|\widehat D_I-D_I|^2\mathbf 1$. Bound the last term. Let $k=\frac K{C_1}(1+\log(1+a))$. By (1) and (2), $\mathbf 1=1$ needs $N_I\ge k$.

* *Few observations, $N<k/9$.* Then $|\widehat D_I-D_I|^2\le4C_1N_I^2/(m^2w)$ where $N_I\ge k$. Also $\mathbb P(N_I\ge j)\le(eN/j)^j$. For $j\ge k$ we have $eN/j\le e^{-1}$, so this is at most $(eN/j)^3e^{-(j-3)}\le N\min(1,N^2)\,e^{-(j-3)}$. Sum $j^2$ times this over $j\ge k$. We get at most $CN\min(1,N^2)\,e^{-k/2}$. Since $1+u\le1+ak\le(1+a)(1+k)$ and $(1+a)^3\le e^{k/4}$ for large $K$, $e^{-k/2}\le(1+u)^{-3}(1+k)^3e^{-k/4}$.
* *Many observations, $N\ge k/9$.* For large $K$ this gives $N\ge1+\log(1+a)$. So $1+\log(1+u)\le1+\log(1+a)+\log(1+N)\le2N$. If $\mathbf 1=1$, one of two things has happened.
    * $N_I<N/4$. This has probability at most $e^{-N/4}$. Since $1+u\le(1+a)(1+N)$ and $(1+a)^6\le e^{k/72}\le e^{N/8}$, it is at most $(1+u)^{-6}(1+N)^6e^{-N/8}$.
    * $N_I\ge N/4$. Then $\widehat T_I\ge T_I/10$, so $|\widehat D_I-D_I|\ge\frac15\sqrt{T_I}$. By Bernstein's inequality for the two coefficients (variance at most $C\bar f_I/m$, terms at most $C/(m\sqrt w)$) the probability is at most $4\exp(-c\min(\kappa,\sqrt{\kappa N}))$. Here $\kappa N\ge\frac K2(1+\log(1+u))^2$. So it is at most $4(e(1+u))^{-c\sqrt K}$.

    Both are at most $\delta(1+u)^{-6}$ with $\delta\to0$ as $K\to\infty$. Also $\mathbb E|\widehat D_I-D_I|^4\le C(N/(m^2w))^2$, as $N\ge1$. Use Cauchy and Schwarz. $\square$

### Step 2: four facts about $f$

* (F1) $\int R^{2/3}(1+\log(1+R))<\infty$. The set $\{R>\lambda\}$ is a union of disjoint dyadic $I$ with $b_I(f^2)>\lambda|I|^{3/2}$. So $|\{R>\lambda\}|\le\lambda^{-p}\sum|I|^{1-3p/2}\,b_I(f^2)^p\le\lambda^{-p}V_p(f^2)$, and $p>\frac23$.
* (F2) $b_I(f)^2\le\sqrt w\,b_I(f^2)\le R\,w^2$ at every $x\in I$. With $s=(\overline{f^2}_I)^{1/2}$ we have $|f-s|^2\le|f-s|(f+s)=|f^2-s^2|$. So $b_I(f)^2\le\int_I|f-s|^2\le\int_I|f^2-s^2|\le\sqrt w\,b_I(f^2)$.
* (F3) $|\bar f_I^2-f(x)^2|\le4Rw$ for almost every $x\in I$. When an interval is halved, the mean of $f^2$ changes by at most $\sqrt2R|I|$. So $|\overline{f^2}_I-f(x)^2|\le3Rw$. And $\overline{f^2}_I-\bar f_I^2=b_I(f)^2/w\le Rw$.
* (F4) $f\in L^{4+\delta}$ for some $\delta>0$. In the same way $f(x)^2\le\int f^2+\sqrt2\sum_{I\ni x}b_I(f^2)|I|^{-1/2}$. Each term is at most $R|I|$ and at most $A|I|^{1-1/p}$ with $A=V_p(f^2)^{1/p}$. The sum is at most $C_{p,A}(1+R^{1-p})$. By (F1), $f^2\in L^s$ for all $s<\frac p{1-p}$, and $\frac p{1-p}>2$.

### Step 3: all intervals above one point

Fix $x$, and let $I$ run through the dyadic intervals that contain $x$ and have $w\le2^{-j_0}$. Integrals over $x$ turn sums over intervals into sums over levels: $\sum_Ie_I=\int\sum_{I\ni x}\frac{e_I}{|I|}dx$. Let
$$S(x)=\sum_{I\ni x}\frac{m^{2/3}}w\min\Bigl(\int D_I^2,\,T_I\Bigr),\qquad F(x)=\sum_{I\ni x}u\min\bigl(N^2,(1+u)^{-3}\bigr).$$

> **Lemma 4.** For almost every $x$, $S\le CK\,R^{2/3}(1+\log(1+R))$ and $F\le C(1+\log(1+R))$.

*Proof.* By Lemma 1, $\bar f_Ib_I(f)\le Rw^{3/2}$. So $\frac{m^{2/3}}wb_I(f)^2\le R^2m^{2/3}w^2/\bar f_I^2=R^2/u^2$. By (F2) it is also at most $Rz$. So each term of $S$ is at most
$$\min\bigl(R^2/u^2,\ Rz,\ \kappa(u)u\bigr).\tag{3}$$
Call $I$ *regular* if $\frac12f(x)\le\bar f_I\le2f(x)$.

*Regular intervals.* Here $u$ is, up to a factor $2$, equal to $f(x)/(m^{1/3}w)$, which doubles from level to level. In $S$ use $\kappa(u)u$ while this number is at most $R^{2/3}$, and $R^2/u^2$ after that. Both are geometric sums of the size claimed. In $F$ the sum of $u(1+u)^{-3}$ is at most $C$.

*The others.* By (F3), $\bar f_I^2\le6Rw$, so $u\le\sqrt{6R/z}$. Also $z$ halves from level to level. In $S$ use $Rz$ for $z\le R^{-1/3}$. This sums to at most $2R^{2/3}$. For $z>R^{-1/3}$ we have $u\le\sqrt6R^{2/3}$, and $\kappa(u)u\le\kappa(\sqrt6R^{2/3})\sqrt{6R/z}$ sums to at most $CK(1+\log(1+R))R^{2/3}$. In $F$ use $u$ for $z\ge1+R$, which sums to at most $C$. There are at most $2+\log_2(1+R)$ levels with $1<z<1+R$, with terms at most $1$. For $z\le1$ the term is at most $\min(u^3z^4,u^{-2})\le z^{8/5}$. $\square$

> **Lemma 5.** For fixed $K$, $\int S\to0$ as $n\to\infty$.

*Proof.* By (F1) and Lemma 4 it is enough that $S(x)\to0$ for almost every $x$. For large $n$ all $I$ in the sum have $w\le2Km^{-1/3}$.

* *$f(x)>0$.* By [section 3](#3-the-limit), $f$ has a mean-square slope at almost every such $x$. So the squared error of the best line on $I$, and with it $\int D_I^2$, is $o(w^3)$. Then $S(x)\le o(1)\,m^{2/3}\sum w^2=o(1)\,K^2$.
* *$f(x)=0$.* By section 3 the slope of $f^2$ is $0$ at almost every such $x$. So $b_I(f^2)=o(w^{3/2})$. The proof of Lemma 4 needs $R$ only for the $I$ in the sum and for shorter ones. So we may replace $R$ by the largest of these ratios, which goes to $0$. $\square$

### Step 4: the first estimate

*Fixed $K\ge K_0$.* The $2^{j_0}$ lines have noise at most $4\cdot2^{j_0}/m\le4m^{-2/3}/K$ for large $m$, whatever $f$ is, since $\sum_I\bar f_I=2^{j_0}$. All other errors are orthogonal to each other and to this one. So by Lemmas 3 to 5
$$\limsup_m\,m^{2/3}\,\mathbb E\int(q_K-f)^2\le\omega_K:=\frac4K+C\delta_K\int(1+\log(1+R)),\qquad\omega_K\to0.$$
Clipping to $[0,G]$ with $G=m^{1/3}$ adds at most $\bigl(\int_{f>G}f^2\bigr)^{1/2}$ to the distance from $f$. By (F4) the square of this is $O(G^{-2-\delta})=o(m^{-2/3})$.

*The choice.* Fix sample A. Let $g_0,\dots,g_s$ be the clipped estimates, $s\le\log m+1$, and $g=g_r$ any one of them. Let $\nu(h)=\widehat{\mathbb E}_Bh-\int hf$. Since $q$ is at least as good as $g$ in step 4, $\|q-f\|^2\le\|g-f\|^2+2\nu(q-g)$. Let $t=m^{1/3}/(1+\log m)^2$ and $\mu=\int_{f>t}f$. For $\Delta=g_i-g$ we have $|\Delta|\le G$, so
$$m\operatorname{Var}\nu(\Delta)\le\int\Delta^2f\le t\|\Delta\|^2+G^2\mu.$$
Let $Z$ be the sum over $i$ of $\nu(\Delta)^2/(t\|\Delta\|^2+G^2\mu)$. Its mean is at most $(s+1)/m$. So
$$2|\nu(q-g)|\le2\sqrt{Zt}\,\|q-g\|+2G\sqrt{\mu Z}\le4Zt+\tfrac12\|q-f\|^2+\tfrac12\|g-f\|^2+2G\sqrt{\mu Z}.$$
Take means, also over sample A:
$$\mathbb E\|q-f\|^2\le3\,\mathbb E\|g_r-f\|^2+\frac{8t(s+1)}m+4G\sqrt{\frac{\mu(s+1)}m}.$$
The second term is $O(m^{-2/3}/\log m)$. By (F4) $\mu=O(t^{-3-\delta})$, so up to powers of $\log m$ the third is $m^{1/3-1/2-1/2-\delta/6}=m^{-2/3-\delta/6}$. Hence $\limsup m^{2/3}\,\mathbb E\|q-f\|^2\le3\omega_K$ for every $K\ge K_0$. Let $K\to\infty$.

*Bounded $f$ with (D).* Take $r=0$. By Theorem 2 of the note on the rule, $m^{2/3}\,\mathbb E\|g_0-f\|^2\to0$, and clipping does not hurt once $m^{1/3}\ge M$. The choice costs $o(m^{-2/3})$ as above, with $\mu=0$ for large $m$. $\blacksquare$

**Uniform rate.** With $K=K_0$ all bounds depend on $f$ only through $p$ and $V_p(f^2)$, as $\int f^2\le1+b_{[0,1]}(f^2)$ by (F2). So $\mathbb E\int(q-f)^2\le C(p,V)\,n^{-2/3}$ for all $n\ge6$ and all densities on $[0,1]$ with $V_p(f^2)\le V$.

**Simulation** ([code](square_rule.py)). $n^{2/3}\int(q_K-f)^2$ for $f\propto|x-\frac13|^{-\beta}$, mean over 60, 20, 5 and 1 samples, so the last rows are rough. "Chosen" is step 4 among these five, without steps 2 and 3.

| $\beta$ | $n$ | $K=2$ | $4$ | $8$ | $16$ | $32$ | Chosen |
|:--|:--|--:|--:|--:|--:|--:|--:|
| $0$ | $10^3$ | 23.0 | 3.33 | 0.37 | 0.25 | 0.25 | 0.28 |
| $0$ | $10^4$ | 40.2 | 3.67 | 0.63 | 0.15 | 0.07 | 0.11 |
| $0$ | $10^5$ | 62.4 | 4.26 | 0.45 | 0.14 | 0.02 | 0.18 |
| $0$ | $10^6$ | 85.2 | 3.36 | 0.40 | 0.06 | 0.04 | 0.06 |
| $0.1$ | $10^3$ | 26.4 | 4.19 | 1.44 | 1.25 | 1.25 | 1.32 |
| $0.1$ | $10^4$ | 43.3 | 4.92 | 2.36 | 3.54 | 4.71 | 2.63 |
| $0.1$ | $10^5$ | 63.5 | 4.40 | 2.43 | 2.56 | 4.56 | 2.32 |
| $0.1$ | $10^6$ | 96.5 | 3.77 | 2.21 | 2.09 | 4.53 | 2.09 |
| $0.2$ | $10^3$ | 28.6 | 7.24 | 5.02 | 5.91 | 6.12 | 4.91 |
| $0.2$ | $10^4$ | 42.0 | 8.42 | 5.85 | 8.38 | 11.0 | 5.86 |
| $0.2$ | $10^5$ | 59.4 | 8.92 | 8.04 | 11.2 | 13.9 | 8.15 |
| $0.2$ | $10^6$ | 94.0 | 10.6 | 11.1 | 10.8 | 15.8 | 10.6 |

For small $K$ noise is taken for steps, as Lemma 3 warns. The choice is close to the best $K$. For $\beta=0$ the chosen error falls from $0.28$ to $0.06$. For the poles no fall to $0$ is visible at these $n$, so the numbers do not confirm Theorem 3 there.

## 5. Open

1. **Is it the largest class?** The proof of Theorem 1 uses only $\sup\sum(\bar f_Ib_I(f))^{2/3}$, which is at most $V(f^2)$. Is it of the same size?
2. **The border for rules.** The proof of Theorem 3 uses only (F1) and (F4). Is condition (D) for $f^2$ enough?
