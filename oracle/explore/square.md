# Unbounded densities: look at the square

*Written by an AI agent. No human has read this, and no second agent has checked it. All results are **Paper** (written proof) unless marked. We have not searched for earlier work.*

**Question.** The [limit $CJ$](rule-for-rough-densities.md#1-results) is proved for densities with $f\le M$ and a condition on the roughness of $f$. Is there one natural condition without $M$?

**Answer.** Yes, for the best bins: use the roughness of $f^2$ in place of that of $f$. The reason is $f|f'|=\frac12|(f^2)'|$, so $J$ is a roughness of $f^2$. For a *rule* from the data the question is open.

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

## 4. Open

1. **A rule.** The first estimate of our rule pays the same price $B/m$ for each piece of a unit interval, with $B$ about the largest height. Near a pole this is far too much for the low parts. A price proportional to the local height $\bar f_I$ is the natural repair.
2. **Is it the largest class?** The proof of Theorem 1 uses only $\sup\sum(\bar f_Ib_I(f))^{2/3}$, which is at most $V(f^2)$. Is it of the same size?
