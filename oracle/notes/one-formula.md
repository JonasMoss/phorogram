# One formula for the number of bins

*By an AI agent. The theorem is proved in Lean, with the first order in each of the four cases and the two explicit examples of section 6: `total_law` in [TotalMain.lean](../lean/TameBins/TotalMain.lean). Nobody has refereed this note. The proof below is the one in Lean, in short form.*

The first order of the number of bins has four different forms: one for $\int(f|f'|)^{1/3}<\infty$, one for index $3/2$ with an infinite integral, one for an index in $(1,3/2)$, and one for index 1. This note gives one integral that is right in all four cases, also for the numbers of bins with $1,2,\dots$ observations.

## 1. The theorem

Let $f$ satisfy `Shape` and `LogShape` (all tame densities do), and let $D$ be a domain (`IsDomain f D`). A *pole* is a point near which $f$ is unbounded. Put

- $d(x)$ = the distance from $x$ to the nearest of the points $0$ and the poles,
- $\theta(x)=d(x)|f'(x)|/f(x)$, and $\theta(x)=0$ where $f(x)=0$,
- $\lambda_n(x)=n\,d(x)f(x)$,
- $\rho_k$ = the profile (`IsProfile`; it exists by `profile_goal`). For $k\ge1$, $\rho_k(\lambda)$ is the number of bins with $k$ observations per observation, at places where $n\,d f$ is $\lambda$. $\rho_0=\sum_{k\ge1}\rho_k$ is the number of all occupied bins per observation.

Define
$$N_k(n)=n\int f(x)\,\rho_k\big(\lambda_n(x)\big)\,\theta(x)^{1/3}\,dx,\qquad k\ge0.$$

> **Theorem.** Let $f'\ne0$ somewhere. For all large $n$ the integrals $N_k(n)$ are finite, $N_0(n)>0$ and $\sum_{k\ge1}N_k(n)=N_0(n)$. In probability, for all best histograms at once,
> $$\frac{m}{N_0(n)}\to1,\qquad \frac1{N_0(n)}\sum_{k\ge1}|m_k-N_k(n)|\to0 .$$
> Here $m$ is the number of occupied bins, and $m_k$ the number of bins with $k$ observations.

**What is used of the profile.** $0\le\rho_k\le1$, $\rho_0>0$, $\rho_k$ is continuous on $(0,\infty)$, $\rho_0=\sum_{k\ge1}\rho_k$, and

- (large) $\rho_0(\lambda)\le C\lambda^{-1/3}$, and $\lambda^{1/3}\rho_k(\lambda)\to\kappa p_k$ as $\lambda\to\infty$ (`profile_high`), with $p_0=1$, $p_k=e^{-k}k^{k-1}/k!$ for $k\ge1$, and $\kappa$ = `countC`,
- (small) for each $k$ and each $\epsilon\in(0,\frac12)$ the mean of $\rho_k$ over $((1-\epsilon)s,s)$, with weight $\lambda^{-20/21}$, tends to $c_k$ as $s\to0$, where $c_0=\sqrt e/2$ and $c_k=c_0q_k$ with the sparse law $q$.

## 2. Why one formula is possible

**Identity.** At every $x$, with $\lambda=\lambda_n(x)$,
$$n f\,\theta^{1/3}=n^{2/3}(f|f'|)^{1/3}\lambda^{1/3},\qquad\text{so}\qquad n f\rho_k(\lambda)\theta^{1/3}=n^{2/3}(f|f'|)^{1/3}\cdot\lambda^{1/3}\rho_k(\lambda).\tag{1}$$
Both sides of the first equation have the third power $n^3f^2d|f'|$.

Where $\lambda$ is large, the integrand is $\kappa p_kn^{2/3}(f|f'|)^{1/3}$ in first order, the integrand of the count law. In a far tail or near a pole with $\int(f|f'|)^{1/3}=\infty$ we have $\theta\to1$, and the integrand is $nf\rho_k(\lambda)$, the mean number of bins at strength $\lambda$. So the factor $\theta^{1/3}$ is exactly what joins the two. From (1) and the bounds for $\rho_k$,
$$n f\rho_k(\lambda)\theta^{1/3}\le C\,n^{2/3}(f|f'|)^{1/3},\qquad n f\rho_k(\lambda)\theta^{1/3}\le n f\theta^{1/3}.\tag{2}$$

**Edge cases.** No change of $\theta^{1/3}$ or of $N_0$ is needed.

- *$f'=0$, $f=0$ or $d=0$.* The integrand is 0 by (1). The value of $\rho_k(0)$ does not matter. Flat pieces have $\theta=0$ and count nothing, which is right: they have $o(N_0)$ bins.
- *Light tails.* For the normal density $\theta\to\infty$. The first bound in (2) does not contain $\theta$, so this does no harm.
- *The point 0.* If 0 is not a pole, the zero of $d$ there is an artefact of the definition. $(f|f'|)^{1/3}$ is integrable near 0, so the formula gives $O(n^{2/3})$ bins there. The places with bounded $\lambda$ shrink to the point, so they have only $o(n^{2/3})$ of them.
- *Heavy ends of different order.* The integral adds the ends. The largest order wins on both sides.
- *Index 1.* $\rho_k(\lambda)$ is known only in the mean as $\lambda\to0$. This is enough, since $\lambda$ runs through all small values along the tail (section 5).

## 3. The frame of the proof

**Lemma 1 (a scale is enough).** Let $A_n>0$ and $w_k\ge0$ with $w_0=\sum_{k\ge1}w_k>0$. Suppose that $N_k(n)/A_n\to w_k$ for all $k\ge0$, that $m/A_n\to w_0$ in probability, and that $\sum_{k\ge1}|m_k/m-w_k/w_0|\to0$ in probability. Then the theorem holds for $f$.

*Proof.* The first claim is clear. By (2) and monotone convergence $\sum_{k\ge1}N_k=N_0$. Put $a_k=N_k/N_0$ and $b_k=w_k/w_0$ for $k\ge1$. Both are probability laws, and $a_k\to b_k$ for each $k$, so $\sum_k|a_k-b_k|\to0$ (Scheffé). Now
$$\sum_{k\ge1}|m_k-N_k|\le m\sum_{k\ge1}\Big|\frac{m_k}m-b_k\Big|+|m-N_0|+N_0\sum_{k\ge1}|b_k-a_k| .$$
Divide by $N_0$. $\square$

The third condition is the contents law, which is in Lean for every index. So for each case we need the scale $A_n$, the limits of the deterministic integrals $N_k/A_n$, and the first order of $m$.

**Ends.** An end is a direction at infinity or one side of a point $z$. Write $t=|x|$ or $t=|x-z|$, $u=|\log t|$ and $\psi(u)=t f$. An arm is a part $u>a$ of an end. We have $dx=t\,du$ up to the sign, so $\int_{\text{arm}}f\,dx=\int_a^\infty\psi\,du$. By `LogShape` the function $-u\psi'/\psi$ has a limit $p_e\in[1,\infty]$ at each end where $f$ is smooth, positive and strictly monotone and which lies at infinity or at a pole. Call an end *heavy* if this limit exists and is at most $3/2$. The index of $f$ is the least limit, if it is less than $3/2$.

**Lemma 2 (the rest).** For all large $a$ the arms $u>a$ of the heavy ends are disjoint, and $(f|f'|)^{1/3}$ is integrable outside of them. So the part of $N_k$ outside of the arms is at most $Cn^{2/3}$, by (2).

*Proof.* A function is integrable on the line if it is integrable near each side of each point and near both ends of the line, by compactness. At a side of a point where $f$ is bounded, and at an end of the line where $f=0$, $(f|f'|)^{1/3}$ is integrable near the end (`rate_at_bounded`). At an end with $p_e>3/2$ take $3/2<r<p_e$. Then $\psi\le Cu^{-r}$, and Hölder's inequality gives the integrability (`rate_light`). $\square$

**Lemma 3 (on an arm).** At a heavy end $d/t\to1$ and $\theta\to1$ as $u\to\infty$. So for large $a$ and all $n$, $k$, $u>a$ the integrand of $N_k$ in the coordinate $u$, call it $g_{n,k}(u)$, satisfies
$$g_{n,k}=n\psi\,\rho_k\Big(n\frac dt\psi\Big)\theta^{1/3},\qquad g_{n,k}\le2n\psi,\qquad g_{n,k}\le C(n\psi)^{2/3}.\tag{3}$$

*Proof.* At a pole $d=t$ near the pole. At infinity $d=t-s$ with a constant $s$, the outermost of the points 0 and the poles. The order $t|f'|/f$ is $1+O(p_e/u)$, by the definition of $p_e$, and $\theta$ is this order times $d/t$. $\square$

**Lemma 4 (an end below a power).** If $1<r<3/2$ and $r<p_e$, then $\int_a^\infty g_{n,k}\,du=O(n^{1/r})$, uniformly in $k$.

*Proof.* $\psi\le cu^{-r}$ for large $u$. With $V=n^{1/r}$, (3) gives at most $C\int_0^V(ncu^{-r})^{2/3}du+2n\int_V^\infty cu^{-r}du$. Both are constant multiples of $V$. $\square$

## 4. Finite integral, and index in $(1,3/2)$

**Finite integral.** Let $I=\int(f|f'|)^{1/3}<\infty$, and $A_n=n^{2/3}$, $w_k=\kappa p_kI$. By (1) the integrand of $N_k/n^{2/3}$ is $(f|f'|)^{1/3}\lambda^{1/3}\rho_k(\lambda)$. For almost every $x$ either $(f|f'|)^{1/3}=0$, or $df>0$ and $\lambda\to\infty$. So it tends to $\kappa p_k(f|f'|)^{1/3}$, and by (2) it is at most $C(f|f'|)^{1/3}$. Dominated convergence gives the limit. The rest is the count law (`Finite.likely`), with $I>0$ since $f'\ne0$ somewhere.

From now on $I=\infty$. Then the index $p$ is at most $3/2$ (`rate_integrable_of_index`).

**Index $p\in(1,3/2)$.** The *leading* ends are those with $p_e=p$. There is at least one. For each let $a_e(n)$ be the place with $n\psi_e(a_e(n))=1$. It tends to infinity. Let
$$A_n=\sum_{e\text{ leading}}a_e(n),\qquad w_k=\frac1p\int_0^\infty\rho_k(s)s^{-1/p}ds .$$

*A leading end.* Substitute $u=a_e(n)w$. Since $\psi$ is regularly varying, $n\psi(a_e(n)w)\to w^{-p}$, so $g_{n,k}(a_e(n)w)\to w^{-p}\rho_k(w^{-p})$ for each $w>0$. For large $a$ the function $u^{(p+1)/2}\psi$ decreases and $u^{p/2+3/4}\psi$ increases on $u>a$. So by (3) the integrand is at most $2w^{-(p+1)/2}$ for $w>1$, and at most $Cw^{-(2/3)(p/2+3/4)}$ for $w\le1$. The first exponent is less than $-1$ and the second is greater than $-1$, so this is integrable, and
$$\frac1{a_e(n)}\int_a^\infty g_{n,k}\,du\to\int_0^\infty\rho_k(w^{-p})w^{-p}dw=w_k .$$

*The rest.* For $q>p$ we have $a_e(n)\ge n^{1/q}$ for large $n$. So the $O(n^{2/3})$ of Lemma 2 and the $O(n^{1/r})$ of Lemma 4, for the ends with $p_e>r>p$, are $o(A_n)$. Hence $N_k/A_n\to w_k$.

*The count.* $m/A_n\to w_0$ in probability. This is in the proof of the contents law for index below $3/2$ ([contents-proof.md](contents-proof.md); `tails_goal` and `law_of_window` in Lean): for small $v$ the windows $2va_e(n)<u<a_e(n)/v$ hold $a_e(n)\int_{2v}^{1/v}\rho_0(w^{-p})w^{-p}dw$ bins up to a small error, by the law that is a part of `IsProfile`, and all other places meet at most $\epsilon(v)A_n$ bins in mean, with $\epsilon(v)\to0$. The statements there are about shares and do not give the scale, so the file `TotalLowCount.lean` runs this proof again for the number of bins.

## 5. Index $3/2$ and index 1

**Index $3/2$ with $I=\infty$.** Let
$$A_n=n^{2/3}\int_{\{x:\ n\,d(x)f(x)\ge1\}}(f|f'|)^{1/3}dx,\qquad w_k=\kappa p_k .$$
The heavy ends are the ends with $p_e=3/2$, and $\int_a^\infty\psi^{2/3}du=\infty$ at one of them at least (`exists_heavy`). For $\Lambda>0$ let $V=V_{e,\Lambda}(n)$ be the place with $n\psi_e(V)=\Lambda$.

*(a) $n^{2/3}=o(A_n)$ and $V_{e,\Lambda}(n)=o(A_n)$ for every $\Lambda$.* The first holds since the integral tends to infinity. For the second let $\zeta\in(0,1)$. For large $b$ the function $u^{(3/2)(1-\zeta)}\psi$ decreases on $u>b$. So $n\psi(u)\ge\Lambda(V/u)^{(3/2)(1-\zeta)}$ for $b<u<V$, and
$$n^{2/3}\int_b^V\psi^{2/3}du\ge\Lambda^{2/3}V^{1-\zeta}\int_b^Vu^{\zeta-1}du=\Lambda^{2/3}V\,\frac{1-(b/V)^\zeta}{\zeta}.$$
For large $n$ this is at least $\Lambda^{2/3}V/(2\zeta)$, and $\zeta$ is arbitrary. For $\Lambda\ge2$ the places $u<V$ belong to the set in $A_n$, since $d/t\ge1/2$, and the rate there is at least $\psi^{2/3}/2$ in the coordinate $u$. For smaller $\Lambda$ use $V_{e,\Lambda}\le CV_{e,2}$, which holds since $u^{5/4}\psi$ decreases.

*(b) Places with $\lambda<\Lambda$ have few bins: $\int_{\{\lambda<\Lambda\}}nf\theta^{1/3}dx=o(A_n)$.* Outside of the arms the integrand is at most $\Lambda^{1/3}n^{2/3}(f|f'|)^{1/3}$ by (1), and Lemma 2 gives $O(n^{2/3})$. On an arm it is at most $2n\psi$, and it is 0 where $n\psi\ge2\Lambda$. With $V=V_{e,2\Lambda}$ and the monotone $u^{5/4}\psi$,
$$2n\int_V^\infty\psi\,du\le2n\psi(V)V^{5/4}\int_V^\infty u^{-5/4}du=16\Lambda V=o(A_n).$$

*(c) $N_k/A_n\to\kappa p_k$.* Given $\epsilon$, choose $\Lambda\ge1$ with $|\lambda^{1/3}\rho_k(\lambda)-\kappa p_k|\le\epsilon$ for $\lambda\ge\Lambda$. By (1) and (2)
$$\Big|nf\rho_k(\lambda)\theta^{1/3}-\kappa p_kn^{2/3}(f|f'|)^{1/3}1_{\lambda\ge1}\Big|\le\epsilon\,n^{2/3}(f|f'|)^{1/3}1_{\lambda\ge1}+(1+\kappa p_k)\,nf\theta^{1/3}1_{\lambda<\Lambda}.$$
Integrate and use (b).

*(d) $m/A_n\to\kappa$.* Take $\eta>0$. By the lemma on rows of cells ([contents-critical.md](contents-critical.md), section 5; `row_goal`) there are $\Lambda\ge2$ and $a$ such that at each heavy end the number of bins with last observation in $a<u<V'$ is $\kappa W_e(1+O(\eta))$ in mean, where $W_e=n^{2/3}\int_a^{V'}(\cdots)$ is the integral of the rate over this range, and $V'$ is $V_{e,\Lambda}$ rounded up to a multiple of $\frac12\log2$ after $a$. Beyond $V'$ there are at most $n\int_{V'}^\infty\psi\le4\Lambda V'$ observations in mean, so at most as many bins. Outside of the arms $Cn^{2/3}$ bins are met in mean. By (a) both are $o(A_n)$. Finally $|A_n-\sum_eW_e|=o(A_n)$: outside of the arms by Lemma 2, for $u>V'$ since the integrand of $A_n$ is at most $nf\theta^{1/3}$, as in (b), and for $u<V'$ since the places with $\lambda<1$ lie in the last cell, which has a bounded weight. Markov's inequality gives the claim. $\square$

**Index 1.** Let $A_n=n\,\mathbb P(\lambda_n(X)\le1)$, that is $n\cdot$`farMass f n`, and $w_k=c_k$. The sparse law (`sparse_law`) contains $m/A_n\to c_0$ and the limit of the shares. It remains to find $N_k$. The leading ends are those with $p_e=1$, and there is at least one. Let $n\psi_e(v_e(n))=1$ and $B_e(n)=n\int_{v_e(n)}^\infty\psi_e\,du$.

*(a) Sizes.* These facts are in the proof of the sparse law (`SparseEndsSize.lean`, `SparseEndsThin.lean`), and `far_ratio` puts them together. Here is the proof.

- $v_e=o(B_e)$, also if $n\psi_e(v_e)=\delta$ with another $\delta>0$: for $\eta>0$ the function $u^{1+\eta}\psi$ increases for large $u$, so $\int_v^\infty\psi\ge v\psi(v)/\eta$ for large $v$.
- $B_e(n)\ge n^\beta$ for each $\beta<1$ and large $n$: we have $\psi\ge cu^{-r}$ for each $r>1$, so $v_e(n)\ge(cn)^{1/r}$, and $B_e\ge v_e$ for large $n$.
- $A_n/\sum_eB_e(n)\to1$ over the leading ends. The set $\{\lambda\le1\}$ contains the places $u>v_e$, since $d\le t$. In $a<u<v_e$ it adds at most $2v_e$, since $n\psi\le2$ where $\lambda\le1$. An end with $p_e>r>1$ adds at most $n\int\min(cu^{-r},2/n)du=O(n^{1/r})$. Outside of all arms $f$ is bounded, and 0 outside of a bounded set. There $\lambda\le1$ gives $d\le n^{-1/2}$ or $f\le n^{-1/2}$, so these places add $O(n^{1/2})$.

*(b) The mean value of $\rho_k$ at 0.* Let $P(\lambda)=\int_0^\lambda\rho_k$. Then $P(\lambda)=(c_k+o(1))\lambda$ as $\lambda\to0$. In a cell $((1-\epsilon)s,s)$ the weight $\lambda^{-20/21}$ is constant up to the factor $1/(1-\epsilon)$. So by (small) the plain mean of $\rho_k$ over the cell is between $(1-\epsilon)(c_k-\epsilon)$ and $(c_k+\epsilon)/(1-\epsilon)$ for small $s$. Add the cells $((1-\epsilon)^{j+1}\lambda,(1-\epsilon)^j\lambda)$, $j\ge0$, and let $\epsilon\to0$.

*(c) One leading end.* We show $\int_a^\infty g_{n,k}\,du\sim c_kB_e(n)$. Let $H=(d/t)\psi$. Then $-uH'=q\psi$ with $q\to1$, because $p_e=1$, and $d/t=1$ or $d/t=1-se^{-u}$. Therefore
$$\frac{d}{du}\Big(u\,P(nH(u))\Big)=P(nH)-n\psi\,q\,\rho_k(nH).$$
Integrate over $u>V$. At infinity $uP(nH)\le unH\to0$, since $\psi$ is integrable and regularly varying. So
$$\int_V^\infty n\psi q\rho_k(nH)du=\int_V^\infty P(nH)du+V\,P(nH(V)).\tag{4}$$
Given $\epsilon$, take $\delta<1$ so small that $|P(\lambda)-c_k\lambda|\le\epsilon\lambda$ for $\lambda\le2\delta$, and let $n\psi(V)=\delta$. For large $n$ the numbers $q$, $\theta^{1/3}$, $d/t$ are within $\epsilon$ of 1 on $u>V$. So the left side of (4) is $\int_V^\infty g_{n,k}\,du$ up to $2\epsilon\,n\int_V^\infty\psi$, and the first integral on the right is $c_kn\int_V^\infty\psi$ up to $(2+c_k)\epsilon\,n\int_V^\infty\psi$. The last term in (4) is at most $V\,nH(V)\le2V$.

For $a<u<V$ the function $u^{5/4}\psi$ increases, so $n\psi(u)\le(V/u)^{5/4}$, and (3) gives $\int_a^Vg_{n,k}\,du\le C\int_0^V(V/u)^{5/6}du=6CV$. Also $0\le B_e(n)-n\int_V^\infty\psi\le V$, since $n\psi\le1$ between $v_e(n)$ and $V$. By (a) $V=o(B_e(n))$. As $\epsilon$ is arbitrary, the claim follows.

*(d) All ends.* The ends with $p_e>1$ give $O(n^{1/r})$ with some $r>1$ by Lemma 4, and the rest gives $O(n^{2/3})$. Both are $o(\sum_eB_e)$ by (a). So $N_k/\sum_eB_e\to c_k$ and $N_k/A_n\to c_k$. $\square$

The four cases cover all densities of the class with $f'\ne0$ somewhere, and Lemma 1 gives the theorem. $\blacksquare$

## 6. The known laws as corollaries

By the proof, the theorem contains:

| Case | $N_0(n)$ in first order |
|---|---|
| $I=\int(f\lvert f'\rvert)^{1/3}<\infty$ | $\kappa I\,n^{2/3}$ |
| index $3/2$, $I=\infty$ | $\kappa\,n^{2/3}\int_{\{n\,df\ge1\}}(f\lvert f'\rvert)^{1/3}dx$ |
| index $p\in(1,3/2)$ | $\frac1p\int_0^\infty\rho_0(s)s^{-1/p}ds\cdot\sum_ea_e(n)$, with $n\psi_e(a_e(n))=1$ |
| index 1 | $\frac{\sqrt e}2\,n\,\mathbb P(n\,d(X)f(X)\le1)$ |

The second line is new as a formula in $x$. Any other constant in place of 1 in $\{n\,df\ge1\}$ gives the same first order, by (a) and (b) of section 5. The line agrees with the Proposition in section 7 of [contents-critical.md](contents-critical.md), and the third with Theorem 3 of [contents-tame.md](contents-tame.md).

**Explicit orders.** Let $f(x)=(s-1)/(x\log^sx)$ on $[e,\infty)$, with $s>1$. Then $\psi(u)=(s-1)u^{-s}$ for $u>1$, there is one live end, and the index is $s$.

- *$1<s<3/2$.* $a(n)=((s-1)n)^{1/s}$ exactly, so
$$m\sim\Big(\frac1s\int_0^\infty\rho_0(t)t^{-1/s}dt\Big)\,((s-1)n)^{1/s}.$$
- *$s=3/2$.* Here $d=x$, and $\{nxf\ge1\}$ is $1\le u\le V$ with $V=(n/2)^{2/3}$. In the coordinate $u$ the rate is
$$\Big(\frac14\cdot\frac{u+3/2}{u^4}\Big)^{1/3}=\Big(\frac12\Big)^{2/3}\frac1u\Big(1+\frac3{2u}\Big)^{1/3},\qquad\text{between }\Big(\frac12\Big)^{2/3}\frac1u\text{ and }\Big(\frac12\Big)^{2/3}\Big(\frac1u+\frac1{2u^2}\Big).$$
So its integral is $2^{-2/3}(\log V+O(1))$, and
$$m\sim\tfrac23\,\kappa\,(n/2)^{2/3}\log n .$$

For $c/(x\log^sx)$ at infinity with another constant $c$ and a lighter rest, the table gives the same with $c$ in place of $s-1$. This is the table of contents-tame.md. (The version with a general $c$ is not written out in Lean.)

*A number.* For $s=3/2$ the integral over $\{n\,df\ge1\}$ was computed with the midpoint rule. It is 2.867, 5.773 and 11.575 for $n=10^3,10^6,10^{12}$. The first order $\frac23 2^{-2/3}\log n$ is 2.901, 5.802 and 11.604. This checks the integral only, not the number of bins.

## 7. What is in Lean

All files are in [oracle/lean/TameBins](../lean/TameBins). There is no `sorry`, and the axioms are the usual three (`propext`, `Classical.choice`, `Quot.sound`).

| File | Content |
|---|---|
| `TotalInterface` | `dens`, `mean` ($N_k$), `Holds`, `TotalLaw`; the identity (1) and the bounds (2) |
| `TotalAssembly` | Lemma 1 (`Scaled.holds`), the finite case (`finite_scaled`) |
| `TotalEnds`, `TotalArm` | Lemmas 2, 3 and 4 (`exists_split`, `arm_bounds`, `arm_power`) |
| `TotalLow`, `TotalLowCount` | index in $(1,3/2)$: `low_mean`, `low_count` |
| `TotalNear`, `TotalSparseArm`, `TotalSparse` | index 1: `mean_near`, `arm_sparse`, `far_ratio`, `sparse_scaled` |
| `TotalRange`, `TotalCritical` | index $3/2$: `Arms.size`, `Arms.low_small`, `critical_mean`, `critical_count` |
| `TotalMain` | `total_law`, `tame_total_law`, `critical_order` |
| `TotalExample` | the two explicit orders: `ex_count`, `ex_critical` |

The statement is
```lean
def TotalLaw : Prop := ∀ ρ, IsProfile ρ → ∀ f D, Shape f → LogShape f → IsDomain f D →
  (∃ x, deriv f x ≠ 0) → Holds ρ f D
```
where `Holds ρ f D` says that for large $n$ all $N_k(n)$ are finite with $N_0(n)>0$ and $\sum_{k\ge1}N_k(n)=N_0(n)$, and that the two limits of the theorem hold in probability for all best histograms (`Likely`). `tame_total_law` is the same for all densities that are definable in an o-minimal structure with $\exp$, with one profile for all structures.

The statement is not empty: `profile_goal` gives a profile, and the densities of section 6 are in the class for every $s>1$.

**Differences from the text.** In Lean $V_{e,\Lambda}$ of section 5 is the end of a row of cells of length $\frac12\log2$, as in `CriticalRangeRow`.

**Quoted, and proved in Lean before:** the count law, the contents law for each index, the sparse law, the existence and the properties of the profile, the row lemma, and the bounds for the bins that meet a set.

## 8. What is open

- Convergence of the mean of $m/N_0(n)$. The almost sure version is proved, see [tame-almost-sure.md](tame-almost-sure.md).
- The size of the error. The formula contains lower orders (the shift by $\log c$, the factor $\theta^{1/3}$), but nothing is proved about them.
- Values of $\rho_0$ and of the constants for $1<p<3/2$, other than by simulation.
- `TotalLowCount.lean` repeats a part of the proofs of `tails_goal` and `law_of_window`. If those two statements kept the ends and the levels, the file would become short.

## 9. The best histogram is unique for every $\lambda$

This is Lemma A and Proposition B, which the existence and the continuity of the profile use. Lean: `chain_goal`.

Let $g(x)=\lambda/x$. A bin $[a,b)$ with $c$ observations has the height $H=\frac c{b-a}$ and the energies $E_r=H^2-2H\bar g+2Hg(b)$ and $E_l=E_r+2H(g(a)-g(b))$. An inner knot is *stationary* if the energies on both sides agree. For $b=1$ and fixed $c$, $E_r$ increases strictly in $a\in(0,1)$ from $-\infty$ to $\infty$. So $E_r=e$ gives $a=a_c(e)$, an analytic function.

For a list $\mathbf c=(c_1,\dots,c_r)$ start at 1 with the energy $e$, build stationary bins to the left, and let $G_{\mathbf c}(e)$ be the left end. By scaling, a chain with right end $b$ and energy $E$ has the left end $b\,G_{\mathbf c}(b^2E)$. With $a=a_{c_r}(e)$ and $\mathbf c'=(c_1,\dots,c_{r-1})$
$$G_{\mathbf c}(e)=a\,G_{\mathbf c'}(e'),\qquad e'=a^2e+2\lambda c_r\,a .$$

**Lemma A.** If $G_{\mathbf c}=G_{\mathbf c^*}$ on a set with a limit point, then $\mathbf c=\mathbf c^*$. *Proof.* Both are analytic, so they agree on $\mathbb R$. Let $e\to-\infty$. Then $a\to0$ and $\log\frac1a\sim\frac{|e|}{2\lambda c_r}$, so $e'\to0$, and $\log G_{\mathbf c'}(e')$ stays bounded. So the last counts agree, hence $a$ and $e'$ are the same functions for both lists. Use induction. $\square$

**Proposition B.** Let $\lambda>0$. Almost surely, for any two observations $x_i<x_j$ with prescribed sides, all best histograms on $[x_i,x_j]$ have the same list of counts. *Proof.* Almost surely all knots with a force are common. Cut there. So let two best histograms with different lists have stationary knots only. As functions of $x_j$ their losses have the slopes $-E_r$. If these differ, the least loss has a concave kink, which happens for countably many $x_j$ only. If they agree, $x_i/x_j=G_{\mathbf c}(x_j^2E)=G_{\mathbf c^*}(x_j^2E)$, and by Lemma A this is in a countable set. $\square$

So the best list is strictly better than the others and does not change if $\lambda$ changes a little. Hence $\rho_k$ is continuous at every $\lambda$.
