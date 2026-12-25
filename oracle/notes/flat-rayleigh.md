# Flat intervals: the Rayleigh limit and the comparison with free ends

By an AI agent. Status: complete proofs, and both parts are proved in Lean, in `lean/TameBins/Flat*.lean`. Part A (the limit for the separate problems on the flat intervals, `FlatLimit`) is `flat_limit`. Part B (the comparison with the whole problem, `Rest.FlatCompare`) is `flat_compare`, for the densities of the class `Shape`. Section 10 lists the files and says where the Lean proof of part B takes another way than the text. The proof of part B is new here and replaces Lemma 10 of `variance-general.md` for this purpose.

## 1. Results

$X_1,\dots,X_n$ are iid with density $f$. $F$ is the distribution function, $N(x)=\#\{i:X_i<x\}$, $W=N-nF$, and $\Omega=\sup W-\inf W$. $J=(\alpha,\beta)$ is a **maximal flat interval**: $f=c>0$ on $J$ up to finitely many points, and no larger interval has this property. $p=P(J)=c(\beta-\alpha)$, and $\nu=N(\beta)-N(\alpha)$ is the number of observations in $J$ (almost surely). $R$ is a standard Rayleigh variable, $P(R>x)=e^{-x^2/2}$.

Let $M_J$ be the greatest count of the best histograms of the data in $J$, for the constant density, with knots at $\alpha$ and $\beta$. (In Lean: `onFlat winHi f J`.)

**Theorem A.** Let $J_1,\dots,J_K$ be disjoint flat intervals. Then
$$\Bigl(\tfrac{M_{J_k}-\mathbb E M_{J_k}}{\sqrt n}\Bigr)_{k\le K}\Rightarrow\bigl(\sqrt{p_k}\,(R_k-\sqrt{\pi/2})\bigr)_{k\le K},\qquad R_k\text{ independent copies of }R,$$
and the means of all continuous functions of at most quadratic growth converge. Also $\mathbb EM_{J_k}/\sqrt n\to\sqrt{\pi p_k/2}$.

**Theorem B.** Let $f$ be a density, $J$ a maximal flat interval, and let the histograms have their knots in a closed interval $D$ that contains the support. For a best histogram $s$ let $m_J(s)$ be the number of its occupied bins that lie in $\bar J$. There is a random variable $\Delta_n\ge0$ with $\mathbb E\Delta_n^2=o(n)$ such that almost surely, for **every** best histogram $s$:

1. $m_J(s)\le M_J+\Delta_n$.
2. There is a best histogram $s'$ that has the knots of $s$ and further knots in $J$ only, with $m_J(s')\ge M_J-\Delta_n$.
3. There is a best histogram $s''$ with the knots of $s$ outside of $\bar J$ and at most two knots in $\bar J$. So at most three of its bins meet $J$.

There may be several best histograms with different knots outside of $J$ (if $f$ is symmetric, for example). So it matters that this holds for all of them at once.

**Consequence.** Let $J_1,\dots,J_K$ be all maximal flat intervals and let $g$ be the greatest number of bins of a best histogram with at most two knots in each $\bar J_k$. Then
$$ \Bigl|\,\text{greatest}-\sum_kM_{J_k}-g\,\Bigr|\le\Delta,\qquad \mathbb E\Delta^2=o(n).$$
For the least count the flat intervals do not matter: some best histogram with the least count has at most three bins that meet $J_k$, for each $k$. (Take 1 to 3 for the $J_k$ one after the other. The changes for $J_k$ do not touch the knots outside of $\bar J_k$. A bin that is not in any $\bar J_k$ is a bin of $s$ and of $s'$, up to at most two bins for each $k$, which are cut.)

A best histogram means a list of knots $(x,k)$, $N(x)\le k\le N(x+)$, with the least loss, where an end bin may be infinitely long if $D$ is unbounded there. The contents of these are exactly the best contents (`TameBins.Gap.exists_core`, `IsBest.mem_best`, in Lean).

# Part A

## 2. The greatest count is a number of meetings

**Lemma 1.** Almost surely $M_J=\#\{1\le j\le\nu:\ N(\alpha+j|J|/\nu)-N(\alpha)=j\}$.

*Proof.* On $[\alpha,\beta)$ the loss of a partition with counts $c_i$ and lengths $h_i$ is, for the height $c$,
$$n\sum_i h_i\Bigl(c-\frac{c_i}{nh_i}\Bigr)^2=nc^2|J|-2c\,\nu+\frac1n\sum_i\frac{c_i^2}{h_i},$$
since $\sum c_i=\nu$. So the best partitions do not depend on $c$, and we may take the height $\nu/(n|J|)$, which gives the problem for the uniform density and $\nu$ observations. There the least loss is 0, for one bin. So all best partitions have density 1 in each occupied bin, all knots are places where $N-N(\alpha)$ meets the line from $(\alpha,0)$ to $(\beta,\nu)$, and all such places may be taken. This is `uniform_greatest`. It needs that no observation lies on the grid $\alpha+j|J|/\nu$, which holds almost surely. $\square$

In Lean: `winCounts_const` (the height does not matter), `flat_hi`.

## 3. The uniform sample

Let $m_k$ be the number of meetings for $k$ uniform observations on $[0,1)$. By the exact law (`meetNo_tail`, from `uniform_oracle_tail`)
$$P(m_k>r)=\prod_{i=0}^{r}\Bigl(1-\frac ik\Bigr)=:B_k(r+1).$$

**Lemma 2.** Let $k/n\to p>0$. For $x\ge0$, $P(m_k>x\sqrt n)\to e^{-x^2/(2p)}$. If $k\le2pn$ this probability is at most $e^{1/(8p)}e^{-x^2/(8p)}$. If $g$ is differentiable and $|g'(x)|\le C(1+x)$, $g'$ continuous, then $\mathbb E\,g(m_k/\sqrt n)\to\mathbb E\,g(\sqrt p\,R)$. For fixed $g$ these means are bounded, uniformly in $k\le n$.

*Proof.* Let $r=\lfloor x\sqrt n\rfloor$. From $1-u\le e^{-u}$ and $1-u\ge e^{-u/(1-u)}$,
$$\exp\Bigl(-\frac{r(r+1)}{2k\,(1-r/k)}\Bigr)\le B_k(r+1)\le\exp\Bigl(-\frac{r(r+1)}{2k}\Bigr).$$
Both ends tend to $e^{-x^2/(2p)}$. The bound follows from the right side, with $r(r+1)\ge x^2n-xn$ and $(x-1)^2\ge0$. For a variable $Z\ge0$ with a second moment, by Fubini, $\mathbb Eg(Z)=g(0)+\int_0^\infty P(Z>x)g'(x)\,dx$. Dominated convergence gives the limit. The last sentence is the bound with $p=\frac12$. $\square$

The complex function $g(x)=e^{itx}$ gives the characteristic function, and $g(x)=x,x^2$ the moments. So one lemma serves for all. In Lean: `meet_tendsto`, `meet_bound`. There the limit is taken along any countably generated filter on the pairs $(n,k)$. This gives the uniformity in $k$ that is needed next.

## 4. Conditioning on the numbers

**Lemma 3.** Let $g_1,\dots,g_K$ be functions on $\mathbb N$ and $\bar g_k(j)=\mathbb E\,g_k(m_j)$. For disjoint flat intervals with numbers of observations $\nu_1,\dots,\nu_K$,
$$\mathbb E\prod_kg_k(M_{J_k})=\mathbb E\prod_k\bar g_k(\nu_k).$$

*Proof.* Fix $k$ and the set $A$ of the indices of the observations in $J_k$. Given $A$ the observations with index in $A$ are iid uniform on $J_k$ and independent of the others. The other factors do not depend on the places of the observations in $J_k$, only on $A$. So $g_k(M_{J_k})$ may be replaced by $\bar g_k(|A|)=\bar g_k(\nu_k)$. Do this for one $k$ after the other. $\square$

The law of $(\nu_1,\dots,\nu_K)$ is multinomial, but only $\nu_k/n\to p_k$ in probability is used, which is Chebyshev's inequality.

*Proof of Theorem A.* Let $G_k$ be functions as in Lemma 2. By Lemma 2 the function $\prod_k\mathbb E\,G_k(m_{\nu_k}/\sqrt n)$ of $(n,\nu)$ tends to $\prod_k\mathbb E\,G_k(\sqrt{p_k}R)$ if $n\to\infty$ and $\nu_k/n\to p_k$, and it is bounded. So by Lemma 3
$$\mathbb E\prod_kG_k(M_{J_k}/\sqrt n)\to\prod_k\mathbb E\,G_k(\sqrt{p_k}R_k).$$
$G_k(x)=e^{it_kx}$ gives the joint characteristic function. If one factor is $x$ or $x^2$ and the others are 1, we get the first two moments. So the centred variables converge in law, with the second moment of each coordinate. If $|\varphi|\le q:=C(1+\sum z_k^2)$, then $q\pm\varphi\ge0$. The lower limit of the means of a nonnegative continuous function is at least the mean of the limit, and the means of $q$ converge. So the means of $\varphi$ converge. $\square$

In Lean: `split_mean`, `means_replace`, `prod_limit`, `vec_quad`, `flat_limit`.

# Part B

## 5. One identity

For a histogram $s$ let $c_s$ be its **chord function**: linear between the knots, with $c_s(x)=k$ at a knot $(x,k)$. (On an infinite bin it is constant.) Let $x$ be a point in the finite bin $[l,r)$, not a knot. Put
$$h_1=x-l,\quad h_2=r-x,\quad h=h_1+h_2,\quad m=\frac{h_1h_2}h,$$
$\Delta W_1$ and $\Delta W_2$ for the increments of $W$ over $[l,x)$ and $[x,r)$ (with the counts of the knots at $l$ and $r$), $\bar f_1,\bar f_2$ for the means of $f$ over the two parts, and
$$D=n(\bar f_1-\bar f_2),\qquad w=\frac{\Delta W_1}{h_1}-\frac{\Delta W_2}{h_2}.$$

**Lemma 4.** $N(x)-c_s(x)=m(D+w)$. If the knot $(x,N(x))$ is inserted, $n^2$ times the loss changes by $m(w^2-D^2)$.

*Proof.* Let $a_i$ be the number of observations in part $i$ divided by $h_i$, and $\varphi_i=n\bar f_i$. So $a_1-a_2=D+w$. $c_s(x)$ is the average of the two knots with weights $h_2/h$, $h_1/h$. So $N(x)-c_s(x)=h_1a_1-h_1(h_1a_1+h_2a_2)/h=m(a_1-a_2)$. $n^2$ times the loss of a bin of length $h$ with $a$ and $\varphi$ is $h(a^2-2a\varphi)$. The change is
$$\sum h_ia_i^2-h\bar a^2-2\Bigl(\sum h_ia_i\varphi_i-h\bar a\bar\varphi\Bigr)=m(a_1-a_2)^2-2m(a_1-a_2)(\varphi_1-\varphi_2)=m\bigl[(D+w)^2-2(D+w)D\bigr].\ \square$$

**Consequences**, for a best histogram $s$.

**(I) Insertion.** It does not help, so $|D|\le|w|$, and
$$|N(x)-c_s(x)|\le2m|w|\le2\frac{h_2}h|\Delta W_1|+2\frac{h_1}h|\Delta W_2|\le2\Omega,\qquad m|D|\le\text{half of the third term}.$$

**(R) Removal.** If $x$ is a knot between the knots $l$ and $r$, then removing it does not help. So $|w|\le|D|$ there, and the kink $a_1-a_2$ of $c_s$ at $x$ is at most $2|D|$ in absolute value.

**(F) Free knots.** If $N(x)=c_s(x)$, the insertion of $(x,N(x))$ does not change the histogram as a function. So it is free, and so are all such insertions together.

**(∞) Infinite bins.** Let $l=-\infty$. The loss of the bin is 0. Inserting $x$ gives the new finite bin $[x,r)$ with $k$ observations and $\mu=n\int_x^rf$. It does not help, so $k=0$ or $k\ge2\mu$. So $\mu\le|\Delta W_2|$ and $k\le2|\Delta W_2|$, and $|N(x)-c_s(x)|=k\le2|\Delta W_2|$. This is (I) with $h_1=\infty$. If $r$ is a knot and the next one is $r'$, removing $r$ does not help, so the slope $a$ of the chord on $[r,r')$ is at most twice the mean of $nf$ over $[r,r')$. All this is also true on the right.

**(∂) A bounded end.** Let $D$ be bounded on the left. Then the first knot $r$ has count 0, and no observation lies to the left of it. The insertion of a knot $x\in D$ to the left of $r$ gives an empty bin, so $k=0$, $N(x)=c_s(x)=0$, and $\mu\le|\Delta W_2|$ as before. The first knot cannot be removed, since the first count has to be 0. But it can be moved: if $x<r$, $x\in D$, and $f=c$ on $[x,r']$, where $r'$ is the next knot, then $(x,0)$ in place of $(r,0)$ gives a longer bin with the same $k'$ observations. $n^2$ times its loss is $k'^2/h-2nck'$, which is strictly less for the longer bin if $k'>0$. So $k'=0$ in this case. The same holds on the right.

## 6. The knots in $\bar J$

**Lemma 5.** The knots of a best histogram in $\bar J$ lie on one line. If all of them but the first and the last are removed, the histogram is still best.

*Proof.* Let $l<r$ be the first and the last. On $[l,r]$ we have $f=c$ almost everywhere. $n^2$ times the loss of the bins between them is $\sum h_ia_i^2-2nc\sum h_ia_i$. The second sum is fixed. By convexity the first is at least $(\sum h_ia_i)^2/(r-l)$, with equality only if all $a_i$ are equal. One bin attains this. $\square$

This is statement 3 of Theorem B. So the least count needs no probability.

**Lemma 6.** Suppose that $s$ is best and has at least two knots in $\bar J$, and let $\ell$ be their line. Then $|\ell(\alpha)-N(\alpha)|\le6\Omega$, and the same at $\beta$.

*Proof.* Let $t_1$ be the first knot in $\bar J$, $q=t_1-\alpha$, $t_0<\alpha$ the knot before it, $g=\alpha-t_0$. If $q=0$ there is nothing to prove (the count of the knot at $\alpha$ is $N(\alpha)$ almost surely). Use (I) at $x=\alpha$ in $[t_0,t_1)$, with $D_\alpha=n(\bar f_{[t_0,\alpha)}-c)$ and $m_\alpha=gq/(g+q)$: $m_\alpha|D_\alpha|\le\Omega$ and $|N(\alpha)-c_s(\alpha)|\le2\Omega$. Use (R) at $t_1$. There $\bar f_2=c$ and $\bar f_1$ is the mean of $\bar f_{[t_0,\alpha)}$ and $c$ with weights $g,q$. So $D=\frac g{g+q}D_\alpha$. The kink at $t_1$ is at most $2|D|$, and
$$|\ell(\alpha)-c_s(\alpha)|=q\,|\text{kink}|\le2\frac{gq}{g+q}|D_\alpha|=2m_\alpha|D_\alpha|\le2\Omega. \tag{6.1}$$
If $t_0=-\infty$, then by (∞) $|N(\alpha)-c_s(\alpha)|\le2\Omega$ and the slope $a$ of $\ell$ is at most $2nc$. $c_s$ is constant left of $t_1$, so $|\ell(\alpha)-c_s(\alpha)|=qa\le2ncq\le2\Omega$. If there is no knot before $t_1$ and $D$ is bounded on the left, then (∂) with $x=\alpha$ shows that $\ell$ has slope 0, so $\ell(\alpha)=0=N(\alpha)$. $\square$

**Lemma 7.** For $\zeta>0$ there are $\delta>0$ and $\kappa>0$, depending on $f$ and $\zeta$, such that for all $n$ and all samples with
$$\Omega\le\kappa n,\qquad \delta^{1/2}\Omega\le\zeta\sqrt n,\qquad \omega\le\zeta\sqrt n,$$
where $\omega$ is the greater one of the oscillations of $W$ on $[\alpha-\sqrt\delta,\alpha+\sqrt\delta]$ and $[\beta-\sqrt\delta,\beta+\sqrt\delta]$, every best histogram satisfies, with $\lambda$ the line through $(\alpha,N(\alpha))$ and $(\beta,N(\beta))$,
$$\sup_{\bar J}|c_s-\lambda|\le C\zeta\sqrt n .$$
$C$ is a universal constant.

*Proof.* Take any $\delta$ with $8\sqrt\delta<\beta-\alpha$, $\delta\le1$.

*A knot near each end.* We show that there is a knot in $[\alpha-\delta,\alpha+\delta]$ if $\kappa$ is small. If not, this interval lies in the inside of one bin. If the bin is infinite on the left, (∞) with $x=\alpha$ gives $nc\delta\le\Omega$. If it is infinite on the right, (∞) with $x=\alpha+\delta/2$ gives $nc\delta/2\le\Omega$, since the new finite bin contains $(\alpha,\alpha+\delta/2)$. Both are false for $\kappa<c\delta/2$. In a finite bin, (I) for all $x$ in the interval gives $|nF(x)-c_s(x)|\le|W(x)|+2\Omega\le3\Omega$, and $c_s$ is affine there. So $F$ is within $3\kappa$ of an affine function on $[\alpha-\delta,\alpha+\delta]$. The affine functions form a closed set in $C[\alpha-\delta,\alpha+\delta]$ (it has finite dimension). $F$ is not in it, since otherwise $f$ would be equal to $c$ almost everywhere on $(\alpha-\delta,\beta)$. For the densities of the class `Shape` this contradicts the maximality of $J$. (For a general density define maximality with "almost everywhere".) So $3\kappa$ less than the distance of $F$ from this set is a contradiction.

*The values at the ends.* Let $\alpha\in[t_0,t_1)$ with $g=\alpha-t_0$, $q=t_1-\alpha$. One of $g,q$ is at most $\delta$. Say $g\le\delta$. In (I) the first term is at most $2\omega$. In the second one, $\frac g{g+q}|\Delta W_2|$ is at most $\omega$ if $q\le\sqrt\delta$, and at most $\sqrt\delta\,\Omega$ if not. The case $q\le\delta$ is the same with the parts exchanged, also for $t_0=-\infty$. So
$$|c_s(\alpha)-N(\alpha)|\le4\zeta\sqrt n,\qquad m_\alpha|D_\alpha|\le2\zeta\sqrt n. \tag{6.2}$$
The same holds at $\beta$.

*Between the ends.* $c_s-\lambda$ is piecewise linear on $\bar J$. If no knot is in $J$ we are done. If there are at least two knots in $\bar J$, then (6.1) with (6.2) gives $|\ell(\alpha)-N(\alpha)|\le8\zeta\sqrt n$, and the same at $\beta$. (In the case $t_0=-\infty$, $qa\le2ncq\le2|\Delta W_2|\le2\omega$, since $q\le\delta$. In the case (∂), $\ell(\alpha)=N(\alpha)$.) So $|\ell-\lambda|\le8\zeta\sqrt n$ on $\bar J$. $c_s=\ell$ between the first and the last knot in $\bar J$, and $c_s$ is linear on the two other parts. So the bound holds everywhere. If there is exactly one knot $t\in J$, let $t_0,t_2$ be the neighbours, $q=t-\alpha$, $q'=\beta-t$, $g,g'$ the parts of the bins outside. If $q\le\delta$ or $q'\le\delta$, say $q\le\delta$, then $c_s(t)=N(t)$ (up to 1), and $|\lambda(t)-N(t)|$ is at most $\omega+\sqrt\delta\,\Omega$, since $\lambda-nF$ is linear on $\bar J$ and equal to $W$ at both ends, and $q/(\beta-\alpha)\le\sqrt\delta$. If not, both neighbours are finite and (R) at $t$ holds with $D=\frac g{g+q}D_\alpha-\frac{g'}{g'+q'}D_\beta$. The difference at $t$ of $c_s$ and the line through its values at $\alpha$ and $\beta$ is
$$\frac{qq'}{q+q'}|\text{kink}|\le\frac{2qq'}{q+q'}\Bigl(\frac{m_\alpha|D_\alpha|}q+\frac{m_\beta|D_\beta|}{q'}\Bigr)\le4\zeta\sqrt n.\ \square$$

## 7. Bins and up-crossings

For a function $v$ on an interval $I\subset\bar J$ let $U(v;I)$ be the number of the observations $X_i\in I$ with $N(X_i)\le v(X_i)<N(X_i)+1$, the **up-crossings** of $N$ over $v$.

**Lemma 8.** Almost surely, for every best histogram $s$:

1. $M_J=U(\lambda;J)$.
2. If $s$ has at least two knots in $\bar J$, then $m_J(s)\le U(\ell;J)+2$.
3. Let $s'$ be $s$ with all free knots in $J$, that is, all $(x,N(x))$, $x\in J$, $N(x)=c_s(x)$ (if there are infinitely many, which needs a slope 0, take one for each value). Then $m_J(s')\ge U(c_s;J)-6$.

*Proof.* Let $v$ be linear on an interval with slope $a>0$. $N-v$ decreases between the observations and jumps up by 1 at each one. So it changes from positive to negative values continuously, through a zero, and from negative to positive ones only at an observation counted in $U(v;\cdot)$ or with $v(X_i)=N(X_i)+1$.

1. By Lemma 1 $M_J$ is the number of zeros of $N-\lambda$ in $(\alpha,\beta]$, and $\alpha$ is a zero too. No observation is on the grid. So right after a zero $N-\lambda<0$, and right before the next one $N-\lambda>0$. Between them is exactly one up-crossing, since after it the next sign change is through a zero.

2. Let $(t,k)$, $(t',k')$ be successive knots in $\bar J$ with $k<k'$. If $X_i=t$ and $k=N(t)$, then $X_i$ is an up-crossing of $\ell$. If not, $N-\ell<0$ right after $t$. If $k'=N(t')$, then $N-\ell>0$ right before $t'$, and there is an observation in $(t,t')$ where $N-\ell$ becomes nonnegative. It is an up-crossing, unless $\ell(X_i)=N(X_i)+1$. If $k'=N(t')+1$, then $t'=X_i$ is such an observation or there is one before it. So in the half-open interval $[t,t')$ or at $t'$ there is an observation with $N(X_i)\le\ell(X_i)\le N(X_i)+1$, a different one for each bin. Those with an integer value $\ell(X_i)$ are on a line with integer heights. Almost surely no three points $(X_i,j_i)$ with different $i$ and integers $0\le j_i\le n$ are on a line. So at most 2 are exceptions.

3. $c_s$ is linear on at most 3 parts of $J$, by Lemma 5. Take one part. Between two successive up-crossings $X_i<X_j$ of $c_s$ in it, $N-c_s$ is positive right after $X_i$ and at most 0 at $X_j$. So there is a zero in $(X_i,X_j]$, that is, a free knot, and its count is more than $N(X_i)$. So the free knots of this part have at least $U-1$ different counts, and give at least $U-2$ occupied bins. (If the slope is 0 there is at most one up-crossing.) $\square$

## 8. Up-crossings of all lines at once

By Lemma 3 (the conditional law given $A$) and an affine map, this section is about $k$ uniform observations on $[0,1)$. For $y=(y_0,y_1)$ let $v_y(t)=kt+\sqrt k\,\bigl((1-t)y_0+ty_1\bigr)$.

**Quoted, both proved in Lean** (`SharpCount/UnitWindow.lean`, `SampleEvent.lean`, `Envelope.lean`). Take an interval $I=(i/K,(i+1)/K]$, $K\ge2$, and $\varepsilon=\sqrt{K/k}\le1$. In the coordinates $t=(i+x)/K$ let $S(x)=\varepsilon\,[N(t)-N(i/K)-k(t-i/K)]$, and let $\operatorname{tri}_a(x)=(1-|x|/a)^+/a$.

* **(T)** (`unit_tube`, `cell_failure`) For $\delta,\eta>0$ there is $a>0$ and there is $\varepsilon_0$ such that for $\varepsilon<\varepsilon_0$, with probability at least $1-\eta$, for all functions $u$ on $[0,1]$ with $\int u'^2\le1$: the number of up-crossings of $S$ over $u$, times $\varepsilon$, differs from $\int_0^1\operatorname{tri}_a(S-u)$ by at most $\delta$.
* **(Q)** (`window_constant`) There is $Q_i$ with $\mathbb EQ_i^j\le C_j$ for all $j$, with $C_j$ universal, such that for all these $u$ the number of up-crossings is at most $\sqrt{k/K}\,Q_i$.

In these coordinates $v_y$ becomes a line $u$ of slope $(y_1-y_0)/\sqrt K$. So (T) and (Q) hold for all $y$ with $|y_1-y_0|\le\sqrt K$.

**Lemma 9.** For $\epsilon>0$ there are $\eta>0$ and $k_0$ such that for $k\ge k_0$, with probability at least $1-\epsilon$: for all intervals $I\subset[0,1]$ and all $|y_0|,|y_1|\le\eta$,
$$|U(v_y;I)-U(v_0;I)|\le\epsilon\sqrt k.$$

*Proof.* Take $K$ cells. $I$ contains some of them, and meets at most two others. These two contribute at most $4\sqrt{k/K}\max_iQ_i$. By (Q) $P(\max Q_i>K^{1/4})\le KC_8K^{-2}$. So they contribute at most $4K^{-1/4}\sqrt k$ with probability at least $1-C_8/K$. Fix $K$ such that this is at most $\frac\epsilon3\sqrt k$ and $C_8/K\le\epsilon/3$. Use (T) in each cell with $\eta_T=\epsilon/(3K)$ and $\delta=\epsilon/(6\sqrt K)$. This fixes $a$. $|\operatorname{tri}_a(x)-\operatorname{tri}_a(x')|\le|x-x'|/a^2$, and the curves for $y$ and for 0 differ in a cell by at most $\sqrt K\eta$. So the numbers in a cell differ by at most $\sqrt{k/K}\,(2\delta+\sqrt K\eta/a^2)$, and in all cells by at most $\sqrt{kK}(2\delta+\sqrt K\eta/a^2)\le\frac{2\epsilon}3\sqrt k$ for $\eta\le\epsilon a^2/(3K)$. $\square$

**Lemma 10.** Let $S_r=\sup\{U(v_y;[0,1]):|y_0|,|y_1|\le r\}$ (in a measurable majorant). For $r\ge1$, $\mathbb ES_r^4\le Cr^4k^2$.

*Proof.* Let $K=\lceil4r^2\rceil$. If $K>k$ then $S_r\le k\le\sqrt{kK}$. If $K\le k$ then by (Q) $S_r\le\sqrt{k/K}\sum_{i\le K}Q_i$, and $\mathbb E(\sum_{i\le K}Q_i)^4\le K^4C_4$. In both cases $\mathbb ES_r^4\le(1+C_4)K^2k^2$. $\square$

## 9. Proof of Theorem B

Statement 3 is Lemma 5. Let
$$\Delta^+=\sup_s\,(m_J(s)-M_J)^+,\qquad\Delta^-=\sup_s\,(M_J-m_J(s'))^+,$$
over all best histograms $s$, with $s'$ from Lemma 8. (If one wants measurable functions, take the majorants from the proof.) We show $\mathbb E(\Delta^\pm)^2=o(n)$.

**In probability.** Let $\epsilon>0$. By Lemma 9 and conditioning on $A$ there is $\eta$ such that with probability at least $1-2\epsilon$, for large $n$, the bound of Lemma 9 holds for the $\nu$ observations in $J$. Let $\zeta$ be so small that $C\zeta\sqrt n\le\eta\sqrt\nu$ if $\nu\ge np/2$. The processes $W/\sqrt n$ have $\mathbb E\sup|W|^2\le Cn$, and $\mathbb E\omega^2\le Cn\,P([\alpha-\sqrt\delta,\alpha+\sqrt\delta]\cup[\beta-\sqrt\delta,\beta+\sqrt\delta])$ (Doob, for the martingale $(N-nF)/(1-F)$, or the inequality of Dvoretzky, Kiefer and Wolfowitz in the interval). So $\delta$ can be chosen small enough, and then $\kappa$ by Lemma 7, such that the conditions of Lemma 7 hold with probability at least $1-\epsilon$ for large $n$. On these events $c_s$ is, for every best $s$, linear on at most three parts of $J$ and there within $\eta\sqrt\nu$ of $\lambda$. In the coordinates of section 8, $\lambda$ is $v_0$ and on each part $c_s$ is $v_y$. But the line of a short part, extended to all of $J$, need not be close to $\lambda$. So Lemma 9 is used in this form.

* For the middle part the line is $\ell$, and $|\ell-\lambda|\le\eta\sqrt\nu$ on all of $\bar J$ by the proof of Lemma 7. Lemma 9 holds as stated.
* The other two parts $[\alpha,t_1]$ and $[t_m,\beta]$ need a remark. In a cell that is contained in one part, the curve $u$ is a line with $|u-u_0|\le\sqrt K\eta$ on the cell. So its slope is at most $2\sqrt K\eta\le1$ if $\eta\le1/(2\sqrt K)$, and (T) holds. So Lemma 9 holds for each function that is linear on parts of $[0,1]$ and within $\eta$ (after the scaling) of the line, if the cells with a break are counted with the exceptional ones. In such a cell the number of up-crossings must be bounded without a bound on the slope. For $U(c_s;J)$ we only need a lower bound, where these cells are dropped, together with the at most $\sqrt{k/K}\,Q_i$ up-crossings of $\lambda$ in them. For $m_J(s)$, where we need an upper bound, only $\ell$ matters.

So by Lemma 8, with probability at least $1-3\epsilon$,
$$m_J(s)\le U(\ell;J)+2\le M_J+\epsilon\sqrt n+2,\qquad m_J(s')\ge U(c_s;J)-6\ge M_J-\epsilon\sqrt n-6$$
for all best $s$. If $s$ has at most one knot in $\bar J$, then $m_J(s)=0$.

**Uniform integrability.** $0\le\Delta^-\le M_J$, and $M_J^2/n$ is uniformly integrable by Theorem A, because $M_J/\sqrt n$ converges in law with its second moment. $\Delta^+\le\sup_sm_J(s)$, and by Lemma 6 and Lemma 8, $m_J(s)\le2+S_r$ for the $\nu$ observations in $J$ and every $r\ge6\Omega/\sqrt\nu$. If $\nu\ge np/2$ we can take $r=C_p\Omega/\sqrt n$, or 1 if this is less than 1. So
$$\mathbb E\bigl[(\Delta^+)^3;\nu\ge np/2\bigr]\le C n^{3/2}+C\sum_{j\ge0}\mathbb E\bigl[S_{2^{j+1}}^3;\ C_p\Omega\ge2^j\sqrt n\bigr]\le Cn^{3/2}\Bigl(1+\sum_j2^{3j}P(C_p\Omega\ge2^j\sqrt n)^{1/4}\Bigr)$$
by Hölder and Lemma 10. $P(\Omega\ge x\sqrt n)\le Ce^{-cx^2}$, so the sum is finite (a moment of $\Omega/\sqrt n$ of order 13 is enough). On $\{\nu<np/2\}$, which has probability at most $e^{-cn}$, $\Delta^+\le n$. So $(\Delta^+)^2/n$ is uniformly integrable. Together with the convergence in probability, $\mathbb E(\Delta^\pm)^2=o(n)$. $\blacksquare$

**Remarks.**

1. Nothing is assumed about $f$ outside of $J$: jumps at $\alpha$ and $\beta$, zeros, poles and heavy tails are allowed. The bad event has no rate, since $f$ may touch the value $c$ with infinite order. So the uniform integrability cannot be replaced by a union bound over all lines, which would lose a factor $\sqrt{\log n}$.
2. If $\alpha$ is an end of $D$, or $f=0$ on the left of $\alpha$, the proof is the same, with (∞).
3. Rate. If $f'$ jumps at $\alpha$, the knots near $\alpha$ have distance $n^{-1/3}$, so $|c_s(\alpha)-N(\alpha)|$ is of order $n^{1/3}$, and $\Delta_n/\sqrt n$ should be of order $n^{-1/12}$, since a shift of the line by $\eta\sqrt n$ changes the local time by order $\sqrt\eta$. This is slow. In a simulation (density with slopes on $[0,.3]$ and $[.7,1]$, flat between them, knots on a grid of 1500 to 2500 points, loss minimised by dynamic programming) the root mean square of $(U(c_s;J)-M_J)/\sqrt n$ was $0.55$, $0.45$, $0.31$ for $n=3\cdot10^3,10^5,3\cdot10^6$ (200, 120 and 50 samples), and that of $(c_s(\alpha)-N(\alpha))/\sqrt n$ was $0.215$, $0.139$, $0.070$. From the first to the last $n$ these are factors $1.7$ and $3.1$. The orders above predict $1.8$ and $3.2$.

## 10. What is in Lean

Both parts, with the axioms `propext`, `Classical.choice`, `Quot.sound` only:

- `TameBins.FlatPiece.flat_limit : TameBins.FlatLimit` is Theorem A.
- `TameBins.FlatPiece.flat_compare : TameBins.Rest.FlatCompare` is Theorem B at fixed large $n$, for densities of the class `Shape` and a domain $D$ as in `IsDomain`. There $\mathbb E\Delta_n^2\le\delta n$ for all large $n$, for each $\delta>0$. The class is used only at the ends of $J$: close to them $f$ is continuous.

| File | Content |
|---|---|
| `FlatRayleigh` | $\mathbb Eg(Z)$ as an integral over the tail; tail and second moment of the Rayleigh law |
| `FlatUniform` | the greatest count for the uniform density (`StepCounts` with other names, since it cannot be imported together with `H1Counts`) |
| `FlatBirthday` | Lemma 2 |
| `FlatSplit` | conditioning on the indices of the observations in an interval |
| `FlatWindow` | Lemma 1 |
| `FlatLaw` | Lemma 3 and the joint limit |
| `FlatVector` | convergence of random vectors with second moments |
| `FlatMain` | Theorem A |
| `FlatChord` | the identity of section 5; knots on the lines of a best histogram may be added |
| `FlatEnds` | the lines of a best histogram at the ends of $J$ |
| `FlatFew` | best histograms with at most two knots in $\bar J$, and which knots may be added to them |
| `FlatNear` | the lines are close to the diagonal in every cell without a knot inside; part 3 of Theorem B |
| `FlatTube`, `FlatStable` | moments of the number of up-crossings of all lines; stability under small moves of the line |
| `FlatCross` | meetings, knots on a line, and up-crossings |
| `FlatMove` | the bins in $\bar J$ and the up-crossings of the scaled sample in $J$ |
| `FlatDev` | bounds for the deviation at the ends of $J$; a knot close to a point where $F$ bends |
| `FlatEdge` | $F$ bends at the ends of a maximal flat interval, if $D$ goes on there |
| `FlatSup`, `FlatErr` | 32nd moments of the largest count error, for the uniform and for any density; the errors close to a point |
| `FlatScale` | all lines at once; from uniform samples of each size to the observations in $J$ |
| `FlatCompare`, `FlatTheorem` | Theorem B |

The Lean proof of part B is that of the text, with these changes.

- If $D$ has a least or a greatest point, the histogram is first changed so that it has a knot there (`pad`). So all infinite bins belong to unbounded sides of $D$.
- At an end of $J$ where $D$ goes on, there are three points close to it, at which $F$ is not affine. This follows since $J$ is maximal. If no knot is close to the end of $J$, then the counts at the three points are close to an affine function, and a count error is at least a constant times $n$ (`exists_near`).
- No moment inequality for products is used. Let $\sqrt n\,q$ bound all count errors, and let $R=5+4q$. There is a variable $W$ with bounded mean, such that every line within $R\sqrt n$ of the diagonal has at most $((2R)^5n^2W)^{1/4}$ up-crossings (`tube_all`, a sum over the scales $R=2^j$). The error is $\Delta_n=\sqrt{nV}$ with
$$V=\frac\delta4+c_\theta\sum_{i\le5}1_{B_i}+\theta W+\theta\,18^{12}(1+q^{32}),\qquad c_\theta=18+\frac1{4\theta^3}.$$
The $B_i$ are the unlikely events: few observations in $J$, no stability, large $q$, and large errors close to one of the two ends of $J$. Outside of them the first term is enough. On them $(u+3)^2\le nV$ for the number $u$ of up-crossings, by the inequality between the two means. First $\theta$ is taken small, then the probabilities.

`FlatSup` contains a copy of the proof in `lean/Greedy/Window32.lean`, since that file is not in a library of the project.
