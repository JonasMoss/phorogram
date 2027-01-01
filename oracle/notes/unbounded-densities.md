# The number of bins for tame densities with poles

By an AI agent. Written proof. Theorem 1 is now in Lean by another proof, [`normalLimit_tame`](../lean/TameBins/NormalAudit.lean), see [normal-limit.md](normal-limit.md), section 5. Theorem 2 covers densities that are not tame and is not in Lean. [Refereed](../reviews/unbounded-densities-referee.md) by a second agent: correct, with minor repairs. They are made here or refer to the report.

This note removes the word "bounded" from Theorem 1 of [normal-limit.md](normal-limit.md) = [NL]. It uses [variance-tails.md](variance-tails.md) = [T], [variance-all.md](variance-all.md) = [A], [variance-general.md](variance-general.md) = [V] and [variance-h1.md](variance-h1.md) = [H1].

## 1. The theorem

$m^-\le m^+$ are the least and the greatest number of occupied bins of the oracle histogram. If $f\notin L^2$, the loss is $\int H^2-2\int Hf$. "Tame" means definable in a fixed o-minimal expansion of the real field, as in [NL].

> **Theorem 1.** Let $X$ have a tame density $f$. Let $p_1,\dots,p_K$ be the probabilities of the maximal intervals on which $f$ is constant and positive. Then
> $$\frac{m^--\mathbb Em^-}{\sqrt n}\Rightarrow\sigma G,\qquad \frac{m^+-\mathbb Em^+}{\sqrt n}\Rightarrow\sigma G+\sum_{k=1}^K\sqrt{p_k}\,\bigl(R_k-\sqrt{\pi/2}\bigr),\qquad \sigma^2=v\,P\{f'(X)\ne0\}.$$
> Here $G$ is standard normal, the $R_k$ are standard Rayleigh, all are independent, and $v>0$ is the same number for all $f$. The variances converge too:
> $$\frac{\operatorname{Var}m^-}n\to v\,P\{f'(X)\ne0\},\qquad \frac{\operatorname{Var}m^+}n\to v\,P\{f'(X)\ne0\}+\Bigl(2-\frac\pi2\Bigr)P\{f'(X)=0\}.$$

**Plain reading.** This is the theorem of [NL] without the condition that $f$ is bounded. A pole may lie at an end of the support or inside it. Anything may lie on its other side: a second pole, a jump, a flat interval, or nothing. A pole leaves no trace in the limit. (Changes of $f$ at finitely many points do not matter, as in [NL].)

The proof uses only the shape of $f$. A *pole side* is a point $z$ with one of its two sides, such that $f(x)\to\infty$ as $x\to z$ from this side. Put $t=|x-z|$ and
$$\theta(x)=\frac{|x-z|\,|f'(x)|}{f(x)} .$$

> **Theorem 2.** The conclusion of Theorem 1 holds for every density $f$ on an interval $I$ with these properties.
>
> * $I$ is a finite union of intervals on the interior of each of which $f$ is convex or concave.
> * Each infinite end of $I$ is light or regular, as in [NL, Theorem 2].
> * Each pole side is of one of two kinds:
>   * *mild:* near $z$ either $\theta\to0$, or $a\le\theta\le b$ with constants $0<a\le b<1$,
>   * *critical:* near $z$ $f$ is $C^1$, and $\theta\to1$.

**Theorem 2 implies Theorem 1.** Shape and infinite ends are as in [NL]. By the monotonicity theorem $f$ is $C^2$ off finitely many points and is unbounded only near finitely many points $z$. ($f\to0$ at an infinite end, since $f$ is integrable and monotone there.) $\theta$ is definable, so it has a limit $L\in[0,\infty]$ on each pole side. If $L>1$, then $f\ge ct^{-1-\epsilon}$ near $z$ for some $\epsilon>0$, and $f$ is not integrable. So $L\le1$. If $L<1$ the side is mild, and if $L=1$ it is critical. $\square$

### Examples

| Density | Kind of pole | Covered before? |
|---|---|---|
| Gamma or Weibull with shape $s<1$ | mild, $L=1-s$ | yes, [V, Theorem 1 and Lemma 2] |
| Beta with one or both parameters below 1 | mild | yes, [V] |
| $\lvert x\rvert^{-1/2}$ in the middle | mild on both sides, $L=\frac12$ | yes, [V] |
| $\log(1/\lvert x\rvert)$ in the middle, product of two independent normals | mild on both sides, $L=0$ | yes, [V] |
| $1/(\lvert x\rvert\log^a(1/\lvert x\rvert))$ in the middle, $a>2$ | critical | yes, [V, Theorem 1]. [V, Lemma 2] gives (C) for $a>4$ only. For $2<a\le4$ check (C) directly, as [V, section 1] does for the tail |
| **the same with $1<a\le2$**, for example $1/(\lvert x\rvert\log^2(1/\lvert x\rvert))$ | critical on both sides | **new** (at an end of the support: [T]) |
| **$1/(\lvert x\rvert\log(1/\lvert x\rvert)(\log\log(1/\lvert x\rvert))^2)$ in the middle** | critical on both sides | **new** |
| **critical pole on the right of $z$, and $\lvert x\rvert^{-1/2}$, a flat interval, a jump or a zero on the left** | critical, and anything | **new** if $a\le2$ |
| **any tame pole, if the rest of $f$ fails (C) of [V]**, for example $f'\sim e^{-1/\lvert x-x_0\rvert}$ somewhere | any | **new** |

"Covered before" is about the pole. The rest of the density has to satisfy condition (C) of [V] there.

### The idea

There are two kinds of poles, and they need different arguments.

* **Mild.** The region with less than $\log^{30}n$ expected observations per scale holds only $\log^Cn$ observations, or in the case $\theta\to0$ has a count of norm $o(\sqrt n)$. Outside this region the proof in [A] works. Only its Lemma 1 has to be replaced, because it uses $\sup f<\infty$.
* **Critical.** For $1/(t\log^a(1/t))$ about $n^{1/a}$ observations lie where one scale holds a bounded number, and this can be more than $\sqrt n$. The forced knots of [T] work at this scale, but only if no bin crosses the pole. **The new point is that no bin contains the pole and $\log^6n$ expected observations on the critical side, whatever $f$ is on the other side** (Lemma 4). The reason: next to a critical pole the probability of $[z,z+q]$ is much larger than $q\,f(z+q)$. So the first $\log^6n$ observations have a mean height far above everything to their right. It pays to cut them out, and two cuts always suffice. The remaining core around $z$ holds $O(\log^6n)$ observations, which is nothing on the scale $\sqrt n$. So the two sides of the pole do not feel each other, and [T] applies to each.

## 2. Conventions

$N(J)$ counts observations, $y(J)=nP(J)$, $W=N-y$, $\omega=\log n$. $C,c$ are positive constants that may change. *Off $\Xi$* means: for all intervals $J$
$$W(J)^2\le C_1\bigl(y(J)\,\omega+\omega^2\bigr). \tag{2.1}$$
$\Pr(\Xi)\le Cn^{-9}$ in both models, for every density [V, (5)].

For a bounded interval $E$ let $m_E=y(E)/|E|$. Let $B$ be a bounded bin and $H_0=N(B)/|B|$ (this is $n$ times its height). If $B$ is cut into parts $E$, the cost, new minus old, is
$$\sum_E\Bigl[\frac{W(E)^2}{|E|}-|E|\,(H_0-m_E)^2\Bigr]. \tag{2.2}$$
This is [V, (6)]. It needs only $f\in L^1$. Call $|E|(H_0-m_E)^2$ the *saving* of $E$ and $W(E)^2/|E|$ its *noise*. If the sum of the savings exceeds the sum of the noises, $B$ is not a bin of a limiting minimizer. By (2.1)
$$\text{noise}(E)\le C\omega\,m_E\quad\text{if }y(E)\ge c\,\omega^2,\qquad \text{noise}(E)\le C\bigl(\omega m_E+\omega^2/|E|\bigr)\text{ always.} \tag{2.3}$$

*Unbounded bins.* Off $\Xi$ an unbounded bin of a limiting minimizer has $y\le C_0\omega$ [A, section 14]. That proof uses nothing about $f$.

Limiting minimizers exist for every density [V, section 2]: a bin of length $h$ with $c\ge1$ observations costs at least $(c^2-2cy)/h$, and $y\to0$ uniformly as $h\to0$.

## 3. No long bins, whatever $f$ is outside

This replaces Lemma 1 of [A], which uses $f\le F$ everywhere.

**Lemma 1.** Let $Q$ be an interval of length $w/2$ on which $nf$ lies between $m_0$ and $2m_0$ and is absolutely continuous, with $f'$ of one sign and $|f'|\ge k$ almost everywhere. Suppose that
$$\text{(i)}\ \ w\,m_0\ge\omega^2,\qquad\text{(ii)}\ \ n^2k^2w^3\ge\omega^2m_0 .$$
Then for $n\ge n_0$ (absolute), off $\Xi$, no bin of a limiting minimizer contains $Q$. **Nothing is assumed on $f$ outside $Q$.**

*Proof.* This is the argument of [V, Lemma 5]. An unbounded bin cannot contain $Q$, since $y(Q)\ge\omega^2/2>C_0\omega$. Let a bounded bin contain $Q$. Cut it at the three points that divide $Q$ into quarters. Let $Q_1,Q_2$ be the two middle quarters. Their means differ by at least $nkw/8$. So by (ii) they save at least $\frac w{16}\bigl(\frac{nkw}8\bigr)^2\ge c\,\omega^2m_0$. If $H_0\ge4m_0$, they also save at least $\frac w4\bigl(\frac{H_0}2\bigr)^2=\frac{wH_0^2}{16}$. By (i) and (2.3) their noise is at most $C\omega m_0$.

Each outer part $E$ contains a quarter of $Q$. So $y(E)\ge\frac{wm_0}8\ge\frac{\omega^2}8$, and its noise is at most $C\omega m_E$.

* $m_E\le16m_0$: the noise is at most $C\omega m_0$, a small part of $c\,\omega^2m_0$.
* $m_E>16m_0$ and $H_0\le\frac12m_E$: $E$ itself saves at least $\frac14|E|m_E^2=\frac14y(E)m_E\ge\frac{\omega^2}{32}m_E$, which is more than its noise.
* $m_E>16m_0$ and $H_0>\frac12m_E\ge8m_0$: the middle parts save at least $\frac w{16}\cdot8m_0\cdot\frac{m_E}2=\frac14wm_0m_E\ge\frac{\omega^2}4m_E$.

In each case the noise is a fraction $C/\omega$ of a saving. The middle savings are used at most three times. So the cuts gain. $\square$

**Tops of the sets $U$.** Let $U=(\alpha,\beta)$ be an interval on which $f$ is strictly monotone and convex or concave, with $|f'|$ nondecreasing towards $\beta$. So $\beta$ is the top in the words of [A], and $A=1$ there. $|f'|\ge k_1>0$ near $\beta$. I use Lemma 1 with $Q=[\beta-w,\beta-\frac w2]$.

*(a) $f$ bounded on $U$.* Take $w=w_n=n^{-1/3}\omega$ as in [A]. If $f(\beta-)>0$, then $f$ is nearly constant on $Q$, and (i) holds. If $f(\beta-)=0$, then $f$ is decreasing and concave near $\beta$. So $f(\beta-\frac w2)\ge\frac12f(\beta-w)$ and $f\ge\frac12k_1w$ on $Q$. Then $wm_0\ge\frac12k_1nw^2=c_fn^{1/3}\omega^2$, which is (i). In both cases $n^2k_1^2w^3=k_1^2\,n\,\omega^3\ge\omega^2\,n\sup_Uf$ for large $n$, which is (ii). **Here $f$ may be unbounded on the other side of $\beta$, or anywhere else.**

*(b) A mild pole side, $\beta=z$.* This is Lemma 2.

## 4. Mild pole sides

Let $z$ be a mild pole side, $t=|x-z|$, and write $f(t)$. $f$ is convex near $z$, because it tends to infinity at a finite point. So $|f'|$ is monotone, and $z$ is the top. Let $\theta\le b<1$ for $t\le t_0$. Put $\lambda(t)=n\,t\,f(t)$. Then
$$(\log\lambda)'=\frac{1-\theta}t\ge\frac{1-b}t,\qquad f(t/2)\le2^bf(t),\qquad y(0,t)\le\frac{\lambda(t)}{1-b}. \tag{4.1}$$
The last one holds as $(tf)'=(1-\theta)f\ge(1-b)f$ and $tf(t)\to0$.

**Choice of $w$.** If $a\le\theta\le b$, let $\lambda(w)=\frac{4}{a^2}\omega^{30}$. If $\theta\to0$, let $w=n^{-1/3}\omega^{10}$. In both cases $w\to0$.

**Lemma 2.** For $n\ge n_0(f)$:

1. $Q=\{\frac w2\le t\le w\}$ satisfies the hypotheses of Lemma 1. So off $\Xi$ no bin contains $Q$.
2. On $\{w\le t\le t_0\}$ the number $N(t)=(nf^2/|f'|)^{2/3}$ of [A, section 2] is at least $\Lambda_n=\omega^{20}$.
3. The number of bins with first observation in $\{t<w\}$ on this side has $L^3$ norm $o(\sqrt n)$.

*Proof.* *1.* By (4.1) $f$ varies on $Q$ by a factor at most $2^b\le2$. So $m_0=nf(w)$ and $wm_0=\lambda(w)$. By convexity $|f'|\ge k=|f'(w)|$ on $Q$, up to a one-sided derivative.
If $a\le\theta\le b$: $\lambda(w)\ge\omega^2$ is (i), and $n^2k^2w^3/m_0=\theta(w)^2\lambda(w)\ge4\omega^{30}$ is (ii).
If $\theta\to0$: $\lambda(w)\ge n^{2/3}$ gives (i). Convexity gives $k\ge\frac{f(w)-f(t_0)}{t_0}\ge\frac{f(w)}{2t_0}$ for large $n$. So $n^2k^2w^3/m_0\ge\frac{nw^3f(w)}{4t_0^2}\ge\omega^{30}\cdot\frac{f(w)}{4t_0^2}$, and $f(w)\to\infty$. This is (ii).

*2.* $N(t)^{3/2}=\lambda(t)/\theta(t)\ge\lambda(t)\ge\lambda(w)\ge\omega^{30}$, since $\lambda$ is increasing.

*3.* Take a shell $\{\frac s2\le t\le s\}$ with $\lambda(s)\ge1$. There $f(s)\le f\le2f(s)$ and $|f'|=\theta f/t\le4f(s)/s$. An interval $J$ in it is fine in the sense of [H1, section 1] if $n|J|(4f(s)|J|/s)^2\le f(s)$, that is $|J|\le s\,(16\lambda(s))^{-1/3}$. So the shell is a union of at most $C(1+\lambda(s)^{1/3})$ fine intervals, each with $y(J)\le C\lambda(s)^{2/3}$. By [H1, (5)] its count has norm at most $C\lambda(s)^{2/3}$. By (4.1) $\lambda(s)$ falls geometrically from shell to shell. When it has fallen below 1, the rest has $y\le\frac1{1-b}$. So the norm is at most $C_b(1+\lambda(w)^{2/3})$.
If $a\le\theta\le b$ this is $\omega^C$. If $\theta\to0$, then $f(t)\le C_\epsilon t^{-\epsilon}$ for every $\epsilon>0$. So $\lambda(w)\le C_\epsilon\,\omega^{10}n^{2/3+\epsilon/3}$ and $\lambda(w)^{2/3}\le n^{4/9+\epsilon}$. $\square$

*[H1, (5)] is local.* The comparison behind it is between the first and the last knot in an interval. So $f$ outside the interval is irrelevant [V, proof of Lemma 1].

## 5. The proof of [A] near a pole

Let $U$ be a set as in section 3. It is bounded, or has a light infinite end as its bottom. At a mild pole cut $U$ so that $f(\alpha)>0$. Let $w$ be $w_n$ in case (a) and as in section 4 in case (b).

**Proposition 3.** Sections 4 to 7 of [A] (Lemmas 2 to 5) and section 14 of [A] hold for the sets $U$, with $w$ in place of $w_n$, for every density $f$. It may be unbounded outside $U$, and may have a mild pole at the top of $U$.

*Proof.* I went through [A] and list every place where $F=\sup f$ is used.

| Place in [A] | Use of $F$ | Now |
|---|---|---|
| Section 2, (2.1), $k(y)(\beta-y)\le F$ | only in section 6 | see there |
| Lemma 1 | $f\le F$ on all of the bin | Lemma 1 here. A bin that meets $[\alpha,\beta-w]$ ends before $\beta-\frac w2$ |
| Lemma 2 | through Lemma 1 only: the bin ends in $U$ on the right. "Whatever $f$ is to the left" is proved there | unchanged |
| Lemma F, Lemma 3 | none, both are local | unchanged |
| Lemma 4 | none. The guards are inequalities for $W$ in the time $V$. The left guard may run over poles, the right guard runs inside $U$ up to $\beta$, where $\int\varphi<\infty$. The case "$f$ increases" there has no upper bound on $f$ | unchanged |
| Section 6, top piece | $F$ and $V=\int\lvert f'\rvert$ on the top piece only | (a): $\sup_Uf$. (b): Lemma 2, item 3 |
| Section 6, bottom | $f$ near $\alpha$ only | unchanged |
| Section 6, few observations | $f$ and $k$ on $[\alpha,\beta-w_n]$ | (a): $\sup_Uf$. (b): see below |
| Greedy cells | $k$ bounded on $[\alpha,\beta-w]$ for fixed $n$ | true, $f$ is convex |
| Section 7, windows, cut at $x_0$ | none, compact sets inside the $U$ | unchanged |
| Section 14, light ends | $f\le F$ on $U$ | $\sup_Uf$, as such a $U$ is cut before a pole |

*Four more uses of bounded $f$*, found by the referee: unbounded bins at the top, the cut at $x_0$, the bias written as an $L^2$ integral, and $N(y_0)$. All are harmless, see finding 2 of the [report](../reviews/unbounded-densities-referee.md).

*Few observations at a mild pole.* For $w\le t\le t_0$ use Lemma 2, item 2. On the rest of $U$ $f$ is bounded below and $k$ above, so $N\ge c_fn^{2/3}$ there. So the set $T'$ of [A] is empty for this $U$.

*Other tops.* A bin that crosses the top of $U$ from the other side may be of any kind. It does not contain $Q$, so it does not reach $[\alpha,\beta-w]$. $\square$

## 6. Critical pole sides

Let $z=0$ be a critical pole side, on the right. **Nothing is assumed on $f$ on $(-\infty,0)$.** Let $f$ be $C^1$, decreasing and $\frac12\le\theta\le2$ on $(0,r_0]$, with $\theta\to1$ at $0$. Put
$$Y=\omega^6,\qquad y(0,x_+)=2Y .$$

**Lemma 4 (no bin crosses a critical pole).** For $n\ge n_0(f)$, off $\Xi$, no bin of a limiting minimizer contains $[0,x_+]$. The same holds for the problem on an interval that contains $[0,x_+]$, with forced knots at its ends.

*Proof.* Let $y(0,q)=Y$. Then $q\to0$ as $n\to\infty$.

*Heights.* Let $m_2=Y/q$, the mean of $nf$ on $[0,q)$. Since $(tf)'=(1-\theta)f$ and $\theta\to1$,
$$q\,nf(q)\le\sup_{(0,q)}|1-\theta|\cdot Y=o(Y). \tag{6.1}$$
($tf(t)\to0$, as $\frac12tf(t)\le P(\frac t2,t)$.) So $y(q,2q)\le q\,nf(q)<Y$, and $x_+\ge2q$. Also $P(0,q)\ge qf(q)$, so $m_2\ge nf(q)$. As $f(q)\to\infty$, $m_2/n\to\infty$.
Let $r\ge x_+$, and let $m_3$ be the mean of $nf$ on $[q,r)$. The part up to $r_0$ adds at most $nf(q)\le\frac{m_2}{16}$, by (6.1). If $r>r_0$, the part beyond $r_0$ adds at most $\frac n{r_0-q}\le\frac{2n}{r_0}\le\frac{m_2}{16}$. So
$$m_3\le\tfrac18m_2 . \tag{6.2}$$

*The cuts.* An unbounded bin has $y\le C_0\omega$ and does not contain $[0,x_+]$. Let $[l,r)$ be a bounded bin with $l\le0$, $r\ge x_+$. Let $E_1=[l,0)$, $h_1=|l|$, $y_1=y(E_1)$, $m_1=y_1/h_1$, and $E_3=[q,r)$, with $|E_3|\ge q$. Cut at $q$. **Cut also at $0$ if $l<0$ and ($y_1\ge\omega^2$ or $h_1\ge q$).** Let $A$ be the part that ends at $q$. If there is a cut at $0$, or $l=0$, then $A=[0,q)$ and $m_A=m_2$. If not, then $A=[l,q)$ with $h_1<q$ and $y_1<\omega^2$, so $q\le|A|\le2q$ and $\frac12m_2\le m_A\le2m_2$.

*Saving.* Let $M=\max(H_0,m_2)$.

* If $H_0\le\frac{m_2}4$, then $A$ saves at least $q\bigl(\frac{m_2}4\bigr)^2=\frac{Ym_2}{16}$.
* If $H_0>\frac{m_2}4$, then by (6.2) $H_0-m_3\ge\frac{H_0}2$. So $E_3$ saves at least $\frac14qH_0^2\ge\frac14\cdot\frac{qm_2}4\cdot H_0=\frac{YH_0}{16}$.

So $A$ and $E_3$ together save at least $\frac{YM}{64}$ in both cases.

*Noise.* By (2.3), and as $\frac1q=\frac{m_2}Y$:

* $A$ and $E_3$ have length at least $q$ and mean at most $2m_2$. Their noise is at most $C\bigl(\omega m_2+\frac{\omega^2}q\bigr)\le C\omega^2M$.
* $E_1$ with $y_1<\omega^2$, $h_1\ge q$: the noise is at most $\frac{C\omega^3}q\le C\omega^3M$.
* $E_1$ with $y_1\ge\omega^2$, $m_1\le\omega^2M$: the noise is at most $C\omega m_1\le C\omega^3M$.
* $E_1$ with $y_1\ge\omega^2$, $m_1>\omega^2M$: then $m_1\ge2H_0$, and $E_1$ itself saves at least $\frac14h_1m_1^2=\frac14y_1m_1\ge\frac{\omega^2}4m_1$. This exceeds its noise $C\omega m_1$.

As $Y=\omega^6$, the noises that are not paid by $E_1$ are at most $C\omega^3M<\frac{YM}{64}$ for large $n$. So the cuts gain. $\square$

*Remarks.* (1) $m_1$ and $h_1$ are arbitrary. So the left side may hold a heavier pole, a lighter one, or nothing. (2) (6.2) is where $\theta\to1$ is used. For a mild pole $m_3$ and $m_2$ are comparable, and the lemma would need another proof. It is not needed there.

**The row of blocks.** Fix a compact interval $K\subset(0,r_0)$. From $x_+$ to $K$ cut into the A-blocks and B-blocks of [T, section 2], with $a=\frac12$, $b=2$. [T] starts at the point $x_*$ with $y(0,x_*)=1$. I start at $x_+$, and nothing else changes. The *core* is $(0,x_+)$. If the other side is critical too, the core is the union of the two parts. The count of bins with first observation in the core is at most the number of observations there. So its norms are at most $C\omega^6$, given $N=n$ too.

**Proposition 5.** Let $\mathcal T$ be a set of consecutive blocks of this row, and $Y_{\mathcal T}$ the number of bins with first observation in them. In the Poisson model, for $n\ge n_0(f)$, with an absolute constant $C$,
$$\operatorname{Var}Y_{\mathcal T}\le C\Bigl(\sum_{j\in\mathcal T}y_j+1\Bigr).$$

*Proof.* This is [T, Proposition 7]. I check what changes if there are data on $(-\infty,0)$.

*Forced knots.* Lemma 1 of [T] is local. Lemmas 2 and 4 of [T] force a knot in a block $[x,\cdot)$, $x\ge x_+$. Both consider a bin $[l,r)$ that contains points of the block. The hypothesis $P(X<z)=0$ is used there only for bins with $l<0$:

* in Lemma 2 in the paragraph "Pole, $l<0$",
* in Lemma 4 in the paragraph "Pole, $l<0$", and in Step 2 for the bin $[l_0,k)$ with $l_0<0$. Here $l_0\le x_1<k$, where $x_1\ge x_+$ is the left end of the block.

Such a bin contains $[0,x_+]$. By Lemma 4 above there is none, off $\Xi$. For $l\ge0$ and $l_0\ge0$ the proofs in [T] use $f$ and the data on $[0,r)$ only. Bins with right end beyond $K$ contain $K$. They are excluded by [V, Lemma 5], which assumes nothing on $f$ outside $K$.

*Guards.* The left guards of [T] concern $0\le l<x$ only. So Lemmas 3, 5 and 6 of [T] hold as they stand. $\lambda(x)=nxf(x)$ and the other elementary facts (2.1) to (2.4) of [T] concern the critical side only.

*Efron and Stein.* The independent pieces are the blocks, everything to the left of $x_+$, and everything to the right of the row. If a piece $i$ is resampled, the counts change only up to the next block on each side that decouples for both data sets, off an event of probability $Cn^{-9}$. On this event use $m\le N$. There are at most $Cn$ pieces. The rest is the computation in [T]. The size of the count in the two outer pieces does not occur. $\square$

*Why logarithms are harmless here.* In [T] the blocks with a bounded number of expected observations are the heart of the matter. A guard that loses $\log n$ there would spoil the theorem, since there may be $n^{1/a}\gg\sqrt n$ of these blocks. Lemma 4 loses powers of $\log n$, but it says something about one place only. The loss is the core, which is one piece with $\omega^6$ expected observations.

## 7. Proof of Theorem 2

The assembly is that of [NL, section 3]. I state what is added.

**Pieces.** $U$ runs through the sets of section 3, $S_1,\dots,S_K$ through the flat intervals with $f>0$. For $\Theta>0$ let $E_\Theta$ be the union of the parts of the regular infinite ends beyond $\pm\Theta$, as in [NL], and of the sets $\{0<|x-z|<\frac1\Theta\}$ on the critical side of each critical pole. A set $U$ that contained such a part is cut at its boundary. At a critical pole the new end point is a top of $U$. $f$ is bounded on $U$, so case (a) of section 3 applies, for each fixed $\Theta$. Mild poles are tops of sets $U$ and do not belong to $E_\Theta$. So there are finitely many pieces, and $P(E_\Theta)\to0$ as $\Theta\to\infty$.

**Middle.** By Proposition 3 the proof of [NL, (3.1)] applies: with $T=m_U-\sum_a\hat m_a$
$$\operatorname{Var}T\le Cn\Bigl[P\bigl(\textstyle\bigcup U\setminus\bigcup I_a\bigr)+\frac1L\Bigr]+o(n)\qquad(\Theta\text{ fixed}). \tag{7.1}$$
The top pieces at mild poles are new exceptional pieces. Their norms are $o(\sqrt n)$ by Lemma 2, and there are boundedly many. If a piece in $E_\Theta$ or in a flat interval is resampled, only blocks of $\bigcup U$ up to the next decoupling block change.

**Critical poles and regular ends.** Let $m_E$ count the bins with first observation in $E_\Theta$. For a critical side this is $Y_{\mathcal T}$ for the full blocks in $E_\Theta$, plus the core, plus the part of the block that contains the point at distance $\frac1\Theta$. That point has $\lambda\ge c_\Theta n$, so the last part has norm $O_\Theta(n^{1/3})$. Blocks and $K$ do not depend on $\Theta$. By Proposition 5 and [T, Proposition 7]
$$\operatorname{Var}m_E\le C\,\bigl(nP(E_\Theta)+1\bigr)+o_\Theta(n),\qquad C\text{ free of }\Theta. \tag{7.2}$$
[T, Proposition 7] for an infinite end takes everything outside the end as one piece. So poles elsewhere do not matter.

**Flat intervals.** [NL, (3.3)] rests on [V, section 7]. Lemma 10 there holds for $f\in L^1$. It uses that $f$ is not constant near an end $\alpha$ of $S_k$, tested by averages over finitely many fixed intervals. It allows a bin that reaches from $S_k$ into a pole at $\alpha$. In its Case 2 the part $E_1=[l,\alpha)$ has $l\to\alpha$, so $W(E_1)=o_P(\sqrt n)$, and only the product $|E_1|(H_0-\bar f_{E_1})$ is used, never $\bar f_{E_1}$ alone. The count in $S_k$ and the envelopes are local.

**Poisson model.** $m^\pm=\sum_a\hat m_a+T+\sum_km_{S_k}^\pm+m_E+(\text{terms of norm }o(\sqrt n))$. Let $n\to\infty$, then $L\to\infty$ and $G\uparrow$, then $\Theta\to\infty$. (7.1) and (7.2) divided by $n$ vanish in these limits. The window sum has the limit $N(0,vP(\bigcup U))$, and the flat part is independent of it, as in [NL, section 3.4]. The windows lie near a compact subset of $\bigcup U$, and [H1, sections 4 and 6] treat them for every density.

**Fixed $n$.** If $f$ has a pole, there is a set $U$. For $T$ cut at a density point $x_0$ of $G$, as in [NL, section 3.4].
For $m_E$ I follow [T, section 6], for each critical side separately. Let $x_0^{(i)}$ be an interior point of $K_i$. Consider the problem on the side of $x_0^{(i)}$ that contains the pole, with a forced knot at $x_0^{(i)}$. **This side contains the pole and everything beyond it.** It uses data of probability at most $1-c_i$ with $c_i>0$, since $f>0$ on $K_i$. $c_i$ does not depend on $\Theta$. Lemma 4 holds for this problem, off $\Xi$. So Proposition 5 holds for it with the same proof, and no bin contains $K_i$. ([T] has no exceptional event at this point. Here there is one of probability $Cn^{-9}$, which Proposition 5 allows.)
Between $K_i$ and the point at distance $\frac1\Theta$ there are at least $c_\Theta n^{1/3}$ blocks. By [T, Lemma 6] one of them decouples the full and the one-sided problem, off an event of probability $C(e^{-c_\Theta n^{1/6}}+n^{-9})$. Conditioning on $N=n$ multiplies this by at most $C\sqrt n$, and all counts are at most $n$. So the exceptional part adds $O(1)$ to second moments. For the main part conditioning costs a factor $C(c_i)$ in the variance. This gives (7.2) around the Poisson mean for fixed $n$, with another $C$ free of $\Theta$. The rest is [NL, section 3.4]. $\blacksquare$

## 8. Attempts to refute the lemmas

**By hand.**

| Possible failure | Outcome |
|---|---|
| A bin from a mild pole into a much heavier pole beyond | Lemma 1, third case. If the bin is as high as the heavy side asks, it is far too high on $Q$ |
| $\theta\to0$ extremely slowly, or $f\sim\log\log(1/t)$ | (ii) needs $f'^2/f\to\infty$. This follows from convexity and $f\to\infty$ |
| $\theta\to0$, and the top piece of length $n^{-1/3}\omega^{10}$ is too rich | Its count has norm $n^{4/9+\epsilon}$. With $\theta\to L>\frac14$ this length would be too much. So $w$ depends on the kind of pole |
| A bin symmetric around a two-sided critical pole, with equal masses | The second cut at $0$ is needed exactly here. With one cut the means of the two parts can agree |
| A far left end $l$ with $m_1\approx m_3$. Noise over all scales has a supremum that grows | It costs $\omega m_1$, and $Y=\omega^6$ pays |
| Very few observations on a very short left part | Then no cut at $0$ is made |
| Bounded left side, critical right side | Lemma 4 excludes crossing bins for the right side. For the left side Lemma 1, case (a), is used |

**By computer** (scratch programs, not kept in the project).

* *Lemmas 1 and 4 as inequalities.* $4\cdot10^5$ random configurations each, with (2.1) taken with $C_1=1$, usually as an equality and with random signs, and with lengths and masses spread over many orders of magnitude. Lemma 4 with $\omega=30$: the net gain was always at least $0.10\,YM$. Lemma 1 with $\omega=10^5$: always a gain. With $\omega=100$ Lemma 1 failed, as its constants are poor ($\omega^2/1024$ against $4\omega$). So $n_0$ is absurdly large, and both lemmas are asymptotic tools.
* *Optimal histograms.* A shortest path over observations with both counts and free knots, where the free knots are refined 12 times. This is a heuristic optimizer. Fixed $n=100$. $f\propto1/(|x|\log^a(1/|x|))$ on $|x|<e^{-2}$. "Mass" is the expected number of observations in the right half of the bin that contains the pole.

| Density | Samples | $\mathbb Em$ | $\operatorname{Var}m/n$ (SE) | Covariance of the two sides, over $n$ | Mass: median, 99% |
|---|---:|---:|---:|---:|---:|
| linear, for comparison | 6089 | 20.5 | 0.338 (0.006) | | |
| two-sided, $a=3$ | 1182 | 25.2 | 0.356 (0.015) | $-0.003$ | 0.6, 2.2 |
| two-sided, $a=2.5$ | 1122 | 29.8 | 0.328 (0.014) | $-0.004$ | 0.7, 4.6 |
| one-sided, $a=2.5$ | 1296 | 23.9 | 0.338 (0.013) | | 1.1, 5.3 |
| right $a=2.5$, left $\lvert x\rvert^{-1/2}$ | 1542 | 30.5 | 0.322 (0.012) | $-0.001$ | 1.0, 3.7 |
| $\lvert x\rvert^{-1/2}$ | 1530 | 31.2 | 0.319 (0.012) | $-0.003$ | 0.5, 2.6 |
| $\lvert x\rvert^{-0.8}$ | 1726 | 45.6 | 0.323 (0.011) | $0.003$ | 0.6, 2.2 |
| $\log(1/\lvert x\rvert)$ | 2282 | 32.8 | 0.342 (0.010) | $0.009$ | 1.2, 12.6 |

  The pole bin holds a bounded number of observations, the two sides are nearly uncorrelated, and the variance is close to that of a linear density at the same $n$. The linear row comes from 8 refinements. Samples with an observation closer than $10^{-140}$ to the pole were dropped (up to 6% for $a=2.5$).
  *What failed.* Without refinement of the free knots the optimizer gave variances that are three times too small, also for the linear density. At $n=400$ it still finds too few bins for the linear density (46 against 51 in [variance-clt.md](variance-clt.md)). For $a=2$, a case that is really new, the costs span more than the 34 digits used, and the output is worthless. So the simulations do not test $a\le2$.

**Weakest points, for a referee.**

1. Proposition 3. It is a list of the uses of $F$ in [A], not a new proof. A use that I overlooked would be a gap.
2. Proposition 5. It needs that [T, Lemmas 2 and 4] use $P(X<z)=0$ for bins with $l<0$ or $l_0<0$ only.
3. Section 7, fixed $n$: the one-sided problem now contains the other side of the pole.

**Quoted results and their hypotheses.**

| Quoted | From | Needs |
|---|---|---|
| (2.1) | [V, (5)] | any density |
| Unbounded bins | [A, section 14] | any density |
| Lemmas F, 2 to 5, sections 6 and 7 | [A] | see Proposition 3 |
| Fine intervals and envelopes | [H1, (5)], [V, Lemma 1] | local |
| Windows, window limit | [H1, sections 4 and 6] | any density with $P(\mathcal D)>0$ |
| Forced knots, rows, variance in a regular end | [T, sections 2 to 6] | regular end, no bin across $z$ |
| No bin contains $K$ | [V, Lemma 5] | $f\in C^1(K)$, $ff'\ne0$ on $K$ |
| Flat intervals | [V, section 7] | $f\in L^1$ |

All these sources are refereed notes of this project, not formalized. I relied on their proofs and did not reprove them.

## 9. Remark on the earlier notes

[NL, section 4] says that poles inside the support are not covered, and [T, sections 1 and 7] says so for two-sided poles. This is true for the theorems of these notes. But [V, Theorem 1] with [V, Lemma 2] already covers interior poles of power or logarithmic type, and $1/(|x|\log^a(1/|x|))$ with $a>4$, if the rest of the density satisfies (C). (For $2<a\le4$ condition (C) holds too, but it has to be checked directly.) [V, Lemma 5] assumes nothing outside the sloping interval, so bins across the pole are treated there. I found no error in the proofs that I used.

## 10. What is open

* **Poles where $\theta$ has no limit and is not bounded away from $1$.** *Section 2 of the referee's report has a proof for more cases, and it was [checked](../reviews/unbounded-gap-referee.md): a pole side may have $\theta\le b<1$ without a limit, or be $C^1$ with $0<a\le\theta\le b$ for any $a,b$. Then $\liminf\theta=0$ together with $\limsup\theta\ge1$ stays open, and so does $\limsup\theta=\infty$. What follows is the first version.* For example convex $f$ whose $\theta$ oscillates between $\frac12$ and $1$, or between $0$ and $\frac12$. Such $f$ are not tame. In the first case (6.2) can fail at some scales. In the second case one needs a length $w$ for which both (ii) and $\lambda(w)\le n^{3/4}/\log n$ hold, and there may be none for some $n$.
* **Infinitely many poles or changes of convexity.** Not touched.
* **The difference $m^+-m^-$ and visible bins.** [count-gap.md](count-gap.md) assumes that $f$ is bounded, for example in its Lemma 1. I did not check whether this can be dropped. The referee has a proof for poles in section 5 of the [report](../reviews/unbounded-densities-referee.md). It was [refereed](../reviews/unbounded-gap-referee.md) by a third agent: correct. So the gap theorem holds for all densities that are tame in the standard structure, see [count-gap.md](count-gap.md), section 1.
* **Rates.** Nothing is claimed. At a critical pole the error in the proof contains $P(E_\Theta)$ and powers of $\log n$.
* **All of $H^1[0,1]$ with $f'\ne0$ almost everywhere** is open as before, see [A, sections 10 and 12].
