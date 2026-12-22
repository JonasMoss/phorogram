# Tube counts with two scales

**Status.** Written proof. Sections 0 to 6 and section 7 have each been read by one referee (reports [D](../reviews/limit-law-referee-D.md), [C](../reviews/limit-law-referee-C.md)), without an error that matters. Sections 8 and 9 are commentary and were not refereed. Used in [limit-law.md](limit-law.md).

Restatement of L (limit-theorem.md) sections 3 and 7, attainment.md Lemma 5 and section 7, and mean-constant.md section 3, with the time scale separated from the jump scale.

## 0. Setting

$b=b_n$ deterministic, $n^{\delta-1}\le b\le n^{-\delta}$ for a fixed $\delta\in(0,\frac12)$, and
$$
M=\frac1b,\qquad \varepsilon=(nb)^{-1/2},\qquad M\varepsilon^{-2}=n,\qquad \frac M\varepsilon=\sqrt{n/b}. \tag{0.1}
$$
So $M\ge n^\delta$ and $\varepsilon\le n^{-\delta/2}$. L is $M=\varepsilon^{-1}=T$. Time $t=F(x)/b\in[0,M]$, $y=\varepsilon^{-2}t=nF(x)$. $N$ counts observations,
$$
Z=\varepsilon(N-y),\quad u=\varepsilon(nA-y),\quad X=Z-u=\varepsilon(N-nA),\quad u'=\varepsilon^{-1}(H/f-1),\quad \int(u')^2dt=n\int\frac{(H-f)^2}f\,dx .
$$
*Poisson model:* $N$ is a Poisson process of rate $\varepsilon^{-2}$ on $[0,M]$ (or $[0,\infty)$). Given $N(M)=n$ it is the sample in law.

**(0.2) Cost of conditioning.** The mean of $N(M)$ is $M\varepsilon^{-2}=n$ **exactly**, so $\Pr(N(M)=n)=e^{-n}n^n/n!\ge c\,n^{-1/2}$. An event of Poisson probability $\pi$ has sample probability at most $C\sqrt n\,\pi$.
The cost is $\sqrt n$, not a power of $M$ or $\varepsilon^{-1}$. "Summable" means sample probability at most $n^{-2}$. Borel-Cantelli needs only the marginal laws for each $n$.

**Domain.** $V\subset\mathbb R$ is a fixed finite union of compact intervals with $P>0$ on each component. $t(V)$ is its image, of length $P(V)M$. Each component of $t(V)$ has length $\ge1$ for large $n$.
A *partition system* at scale $\eta\in(0,1]$: cut each component of $t(V)$ into equal cells of length in $[\eta/2,\eta]$ and bisect repeatedly, until the length is below $2\varepsilon^2$. So cells of the last generation have length in $[\varepsilon^2,2\varepsilon^2)$. Depth $i$ has $n_i$ cells, of length $\ell\in[\eta2^{-i-1},\eta2^{-i}]$, and for $2\varepsilon^2\le\eta\le1$
$$
c_V\,M2^i/\eta\ \le\ n_i\ \le\ 2M2^i/\eta . \tag{0.3}
$$
For $\eta=1$ the cells of depth zero are the *roots*. Almost surely no observation is an end point of a cell.

**Curves.** $\mathcal U_n(\Lambda)$: functions $u$ on $t(V)$ with a finite set $D_u$ of discontinuities, absolutely continuous between them, and
$$
\#D_u+\int_{t(V)}(u')^2dt\le\Lambda M .
$$
$D_u$ and $u$ may depend on the whole sample. (L allows $D_u=\emptyset$, attainment.md allows root ends. The proofs give the present version at no cost, and (D) uses it.) $u_-$ is the left limit.

**Counts.** For $E\subset V$, $S_E(u)$ is the number of observations in $E$ with $-\varepsilon\le Z_--u_-\le0$, $S^\beta_E(u)$ the number of those without [$X_-<-\beta\varepsilon$ and $X>\beta\varepsilon$].

## 1. What is quoted, all on the unit interval

$N$ of rate $\varepsilon^{-2}$ on $[0,1]$, $0<\varepsilon\le1$, $\int_0^1(u')^2\le1$, $u(0)$ free. **These statements have the single parameter $\varepsilon$. No total time $M$ occurs in them or in their proofs.** All variables have every fixed moment bounded uniformly in $\varepsilon$ (and in $a,\beta,D$).

* (U1) *Tube.* $\int\mathbf 1_{\{|Z_--u|\le a\}}(dt+\varepsilon^2dN)\le Qa$ for $\varepsilon\le a\le1$. (count-growth.tex, Lemma 1.) With $a=\varepsilon$: $\varepsilon S\le Q$.
* (U2) $|\varepsilon S(u)-\int_0^1\rho_a(X)dt|\le R(a^{1/14}+\varepsilon/a)$ for $\varepsilon\le a\le1$, and $\varepsilon S^\beta\le R(\beta+\beta^{-1}\varepsilon^{1/7})$. (mean-constant.md, Corollary 4.)
* (U3) For Borel $D$ and $\varepsilon^2\le\delta_0\le1$, $|D|\le\delta_0$: $B_\varepsilon(D)=\sup_u\varepsilon\int_D\mathbf 1_{\{|Z_--u|\le\varepsilon\}}dN\le R_D\,\delta_0^{1/13}$. (L, Proposition 9.) Or only $\lim_{\delta_0\to0}\limsup_{\varepsilon\to0}\sup_{|D|\le\delta_0}\mathbb EB_\varepsilon(D)^8=0$ (compact-h1-counts.md (2) and the moments of $Q$).

I went through the proofs of mean-constant.md Lemmas 1, 2, Proposition 3 and Corollary 4 again with this question in mind: exponents, scales $2^i\varepsilon$, boundary, energy and martingale terms are right.

**Scaling to a cell.** Let $J$ have $t$-length $\ell\ge\varepsilon^2$. With $s=(t-t_J)/\ell$ and $Z,u$ divided by $\sqrt\ell$ (after subtracting $Z(t_J)$) one gets the unit interval with
$$
\varepsilon_J=\varepsilon/\sqrt\ell\le1,\qquad a_J=a/\sqrt\ell,\qquad \varepsilon_J/a_J=\varepsilon/a,\qquad \tfrac1{\varepsilon_J}\int_0^1\rho_{a_J}(X_J)ds=\tfrac1\varepsilon\int_J\rho_a(X)dt . \tag{1.1}
$$
The energy is unchanged. So the natural size of a count on $J$ is $1/\varepsilon_J=\sqrt\ell/\varepsilon$. (In L: $T\sqrt b$. **This $T$ is $1/\varepsilon$, not $M$.**)

## 2. (A) Leaf sums

**Lemma A.** Take a partition system at scale $\eta=1$. For each cell $J$ let $\Theta_J(u)$ be a functional of the increments of $N$ in $J$ and of $u|_J$, additive under bisection. Let $K_J\ge0$ be functions of the increments of $N$ in $J$, with $\sup_{n,J}\mathbb EK_J^p<\infty$ for every $p$ (Poisson model), and
$$
|\Theta_J(u)|\le\varepsilon^{-1}\sqrt\ell\,K_J \tag{2.1}
$$
whenever $u$ is absolutely continuous on $J$ with $\int_J(u')^2\le1$, and for **all** $u$ if $J$ is of the last generation. Put $\Sigma_j=n_j^{-1}\sum_{J\text{ at depth }j}\mathbb EK_J^8$. For every $\eta_0>0$ and $r<\infty$ there is $n_0$ such that for $n\ge n_0$, with sample probability at least $1-n^{-r}$, simultaneously for all $u\in\mathcal U_n(\Lambda)$,
$$
\frac\varepsilon M\Bigl|\sum_{\rm roots}\Theta_J(u)\Bigr|\le4(1+\Lambda)^{7/8}\sum_{j\ge0}2^{-3j/8}(\Sigma_j+\eta_0)^{1/8}. \tag{2.2}
$$
Hence almost surely, with $\vartheta_j^8=\limsup_n\Sigma_j$,
$$
\limsup_n\sup_{\mathcal U_n(\Lambda)}\frac\varepsilon M\Bigl|\sum_{\rm roots}\Theta_J(u)\Bigr|\le4(1+\Lambda)^{7/8}\sum_j2^{-3j/8}\vartheta_j . \tag{2.3}
$$

*Proof. Envelope event.* At one depth the $K_J$ are independent. By Rosenthal's inequality the $2p$-th moment of $\sum_J(K_J^8-\mathbb EK_J^8)$ is at most $C_pn_j^p$. So
$$
\Pr\Bigl(\sum_JK_J^8>\sum_J\mathbb EK_J^8+\eta_0n_j\Bigr)\le C_{p,\eta_0}n_j^{-p}\le C_{p,\eta_0,V}\,M^{-p}2^{-jp}\le C\,n^{-\delta p}2^{-jp}. \tag{2.4}
$$
Sum over $j$ and multiply by $C\sqrt n$ from (0.2). The result is below $n^{-r}$ if $\delta p>r+\frac12$. **This is the only place where $M\ge n^\delta$ is used, and the order $16p$ of the moments needed depends on $\delta$.** (In L, $\delta=\frac13$.)

*Selection.* Given $u$, bisect every cell that has energy above one or a point of $D_u$ in its interior, unless it is of the last generation. The split cells of one depth have disjoint interiors, so there are at most $\Lambda M$ of them. Hence at depth $j\ge1$ at most $2\Lambda M$ cells are selected (final), and at depth $0$ at most $n_0\le2M$. On a selected cell not of the last generation $u$ is absolutely continuous (up to the ends, with one-sided limits) and has energy at most one, so (2.1) applies. On the last generation (2.1) applies to every $u$.

*Hölder.* On the envelope event the selected cells of depth $j$ contribute at most
$$
\varepsilon^{-1}2^{-j/2}\bigl(2(1+\Lambda)M\bigr)^{7/8}\Bigl(\sum_JK_J^8\Bigr)^{1/8}\le\varepsilon^{-1}2^{-j/2}\bigl(2(1+\Lambda)M\bigr)^{7/8}\bigl(2M2^j(\Sigma_j+\eta_0)\bigr)^{1/8}
\le2(1+\Lambda)^{7/8}\frac M\varepsilon\,2^{-3j/8}(\Sigma_j+\eta_0)^{1/8}.
$$
This is (2.2). As $\Sigma_j\le C$ for all $j$, dominated convergence in $j$ and then $\eta_0\to0$ gives (2.3). $\square$

*Where the two roles of $T$ separate.* $\varepsilon^{-1}$ is the factor per leaf. $M$ is the number of roots, of selected cells and of candidates (powers $\frac78+\frac18$). Together $M/\varepsilon$. L has $2^{-j/4}$ in place of $2^{-3j/8}$, which is weaker and also true.
The constant depends on $V$ only through $n_0$, because only the upper half of (0.3) with $\eta=1$ enters (2.2).

## 3. (B) The four counts

**Lemma B.** Almost surely, for all rational $a,\beta\in(0,1)$ and all $V$ from a countable family:

1. $\displaystyle\limsup_n\sup_{\mathcal U_n(\Lambda)}\Bigl|\frac\varepsilon MS_V(u)-\frac1M\int_{t(V)}\rho_a(X)dt\Bigr|\le C_\Lambda a^{1/14}$.
2. $\displaystyle\limsup_n\sup_{\mathcal U_n(\Lambda)}\frac\varepsilon MS_V^\beta(u)\le C_\Lambda\beta$, and $\displaystyle\limsup_n\sup_{\mathcal U_n(\Lambda)}\frac\varepsilon MS_V(u)\le C_\Lambda$.
3. For a sequence of **deterministic** Borel sets $E_n\subset V$ (from a countable family of sequences): $\displaystyle\limsup_n\sup_{\mathcal U_n(\Lambda)}\frac\varepsilon MS_{E_n}(u)\le C_\Lambda\limsup_n\Bigl(\frac{P(E_n)}{P(V)}\Bigr)^{1/13}$.
4. For all large $n$, all $r\ge1$ and all $u\in\mathcal U_n(\Lambda)$: $\displaystyle\bigl|\{y\in nF(V):|N(y)-y-u/\varepsilon|\le r\}\bigr|\le C_\Lambda\frac M\varepsilon\,r$.

$C_\Lambda=C(1+\Lambda)^{7/8}$, $C$ absolute (depending on $\rho$). In 3, (U3) in its weak form gives $C_\Lambda\Omega(\limsup P(E_n)/P(V))$ with $\Omega(0+)=0$ instead.

*Proof.* Lemma A with the following $K_J$. Write $\ell$ for the length of $J$.

*Last generation.* There $\varepsilon^2\le\ell<2\varepsilon^2$, so $\varepsilon^{-1}\sqrt\ell\ge1$, and $\mathbb EN(J)=\varepsilon^{-2}\ell\le2$. All counts are at most $N(J)$, for every $u$. So **$N(J)$ is added to $K_J$ on the last generation**, in 1, 2 and 3. Also for every $u$
$$
\varepsilon^{-1}\int_J\rho_a(X)dt\le\varepsilon^{-1}\cdot2\varepsilon^2\cdot\frac Ca=\frac{2C\varepsilon}a\le C\qquad(\varepsilon\le a),
$$
so in 1 a further constant is added. Only $\varepsilon$ enters here, $M$ does not. A fixed depth $j$ is not the last one once $2^{-j-1}\ge2\varepsilon^2$. So no $\vartheta_j$ changes, because $\varepsilon\to0$.

*1.* $\Theta_J=S_J-\varepsilon^{-1}\int_J\rho_a(X)dt$. Multiply (U2) on the rescaled cell by $1/\varepsilon_J$ and use (1.1). If $\sqrt\ell\ge a\ge\varepsilon$ then $K_J=R_J\{(a/\sqrt\ell)^{1/14}+\varepsilon/a\}$ is allowed. If $\sqrt\ell<a$, then $S_J\le Q_J/\varepsilon_J$ by (U1), and $\varepsilon^{-1}\int_J\rho_a\le C\ell/(\varepsilon a)\le C\sqrt\ell/\varepsilon$, so $K_J=CQ_J$.
As $\varepsilon/a\to0$, $\vartheta_j\le C\min\{1,(a2^{j/2})^{1/14}\}$, and $\sum_j2^{-3j/8}(a2^{j/2})^{1/14}\le Ca^{1/14}$, since $\frac38>\frac1{28}$.

*2.* $K_J=\min\{Q_J,R_J(\beta+\beta^{-1}\varepsilon_J^{1/7})\}$. At fixed depth $\varepsilon_J\to0$, so $\vartheta_j\le C\beta$. The second claim is $K_J=Q_J$.

*3.* Let $D_J\subset[0,1]$ be the rescaled set $t(E_n)\cap J$. By (U3) $K_J=R_J\max(|D_J|,\varepsilon_J^2)^{1/13}$ is allowed. The cells of one depth have lengths within a factor two, so $n_j^{-1}\sum_J|D_J|\le2|t(E_n)|/|t(V)|=2P(E_n)/P(V)$: the scale $b$ cancels. By Jensen
$$
\Sigma_j\le\frac C{n_j}\sum_J\max(|D_J|,\varepsilon_J^2)^{8/13}\le C\Bigl(\frac{2P(E_n)}{P(V)}+2^{j+1}\varepsilon^2\Bigr)^{8/13}.
$$
(Weak form: by Markov at most $2\sqrt{\delta_0}\,n_j$ cells have $|D_J|>\sqrt{\delta_0}$ if $P(E_n)/P(V)\le\delta_0$. Then $\vartheta_j^8\le C\sqrt{\delta_0}+\limsup_\varepsilon\sup_{|D|\le\sqrt{\delta_0}}\mathbb EB_\varepsilon(D)^8$.)

*4.* $\Theta_J=r^{-1}\varepsilon^{-2}|\{t\in J:|X|\le\varepsilon r\}|$, the $y$-time divided by $r$. Let $\lambda=\varepsilon^{-2}\ell\ge1$ be the $y$-length of $J$, so $\varepsilon^{-1}\sqrt\ell=\sqrt\lambda$. If the energy is at most one and $1\le r\le\sqrt\lambda$, (U1) with $a_J=\varepsilon_Jr\in[\varepsilon_J,1]$ gives $\Theta_J\le Q_J\sqrt\lambda$. If $r>\sqrt\lambda$, trivially $\Theta_J\le\lambda/r\le\sqrt\lambda$. On the last generation $\lambda<2$ and $\Theta_J\le\lambda\le2\sqrt\lambda$ for all $u$.
So $K_J=2Q_J$, which does not depend on $r$: one event serves all $r\ge1$. $\square$

*Remarks.* (i) In $t$-units 4 says $|\{t\in t(V):|X|\le\varepsilon r\}|\le C_\Lambda M\varepsilon r$.
(ii) In 3 the null set depends on the sequence $(E_n)$. It is false for sets chosen after the data. $E_n$ may depend on $n$ and $b_n$.
(iii) mean-constant.md, Theorem 2 (the version in mean) handles the last generation by "$O(T^3)$ candidates, $O(T)$ selected, total $O(T^{3/2})$". In general there are $O(M\varepsilon^{-2})=O(n)$ candidates and $O(M)$ selected, total $C\,n^{1/4}M^{3/4}+CM\varepsilon/a=(M/\varepsilon)O(\varepsilon^{1/2}+\varepsilon^2/a)$. Still negligible, because $\varepsilon\to0$.

## 4. (C) Few short cells chosen after the data

**Lemma C.** Fix $V$, $\Lambda$. Almost surely there is $n_0$ such that for all $n\ge n_0$, **all** dyadic $\eta\in[2\varepsilon^2,1]$, all $\nu>0$, all $u\in\mathcal U_n(\Lambda)$ and **all** families $\mathcal F$ of at most $\nu M$ intervals in $t(V)$ of length at most $\eta$ (chosen in any way from the data and $u$)
$$
\frac\varepsilon M\,S_{\bigcup\mathcal F}(u)\le C\,\eta^{3/8}\bigl(\nu^{7/8}+\min\{\Lambda^{7/8},\,\Lambda^{1/2}\nu^{3/8}\}\bigr)\le C_\Lambda\,\eta^{3/8}(1+\nu^{7/8}). \tag{4.1}
$$
$C$ is absolute.

*Proof.* Take the partition system at scale $\eta$. An interval of length at most $\eta$ meets at most three cells of depth zero (these are longer than or equal to $\eta/2$, a.s. end points do not matter). So replace $\mathcal F$ by at most $3\nu M$ cells of depth zero.

*Envelope event.* Let $K_J=Q_J$, plus $N(J)$ on the last generation. All moments are bounded. As in (2.4), with $n_i\ge c_VM2^i/\eta\ge c_Vn^\delta2^i$,
$$
\sum_{J\text{ at depth }i}K_J^8\le C\,n_i\le2C\,M2^i/\eta\qquad\text{for all }i\ge0\text{ and all dyadic }\eta\in[2\varepsilon^2,1]
$$
with summable failure. There are only $O(\log n)$ values of $\eta$.

*Selection.* Start with the cells of $\mathcal F$ and bisect as in Lemma A. At depth $0$ at most $3\nu M$ cells occur. At depth $i\ge1$ the selected cells have parents that were split, at most $\Lambda M$ of them, and lie in $\bigcup\mathcal F$. So at most $k_i=\min(2\Lambda,3\nu2^i)M$ occur. Each holds at most $\varepsilon^{-1}\sqrt{\eta2^{-i}}K_J$ counted jumps, by (U1), or $N(J)$ on the last generation, where $\varepsilon^{-1}\sqrt\ell\ge1$. By Hölder depth $i$ contributes at most
$$
\varepsilon^{-1}(\eta2^{-i})^{1/2}k_i^{7/8}\Bigl(\frac{CM2^i}\eta\Bigr)^{1/8}=C\,\frac M\varepsilon\,\eta^{3/8}\,2^{-3i/8}\Bigl(\frac{k_i}M\Bigr)^{7/8}.
$$
Depth $0$ gives $C\eta^{3/8}\nu^{7/8}$. For $i\ge1$ use $\sum_i2^{-3i/8}\min(2\Lambda,3\nu2^i)^{7/8}$. It is at most $C\Lambda^{7/8}$. If $\nu\le\Lambda$, the terms with $\nu2^i\le\Lambda$ grow like $2^{i/2}\nu^{7/8}$ and the others decay, so the sum is at most $C\Lambda^{1/2}\nu^{3/8}$. $\square$

*Remarks.*
(i) The claim as posed (cells, rational $\nu$, limsup) is a special case. For $\nu\le1$ the bound is $C_\Lambda(\nu\eta)^{3/8}$, so for $\eta=1$ one recovers attainment.md, Lemma 5(4). That lemma alone is not enough for (C), as it would see $\nu M$ roots.
(ii) For fixed $\nu$ the bound tends to $0$ as $\eta\to0$. It is worse than the trivial $C_\Lambda$ when $\nu\ge\eta^{-3/7}$. With $p$-th moments in place of eighth it is $\eta^{\frac12-\frac1p}\nu^{1-\frac1p}$. Nothing beyond $\nu\sqrt\eta$ can be expected, since about $\eta^{-1/2}M$ cells of length $\eta$ already carry the whole zero set.
(iii) If bins are counted by their first observation, the jump that is charged to a bin can lie outside the cell of this observation, for at most one bin per cell. So bins started in $\bigcup\mathcal F$ (inside spans) number at most $S_{\bigcup\mathcal F}+3\nu M$. The extra term is $O(\varepsilon\nu)$ after scaling.
(iv) $u$ needs to be absolutely continuous only between its at most $\Lambda M$ discontinuities.

## 5. All $b$ at once

**Lemma U.** Lemma B (1, 2, 4, and 3 with sets $E_n$ not depending on $b$) and Lemma C hold almost surely with a supremum over $b\in[n^{\delta-1},n^{-\delta}]$ inside. So $b$ may be data dependent.

*Proof.* In the variable $y=nF$, with $\mathsf U=u/\varepsilon=nA-y$, nothing but the energy bound depends on $b$, because
$$
\int(u')^2dt=\int(\mathsf U')^2dy ,\qquad S_E,\ S^\beta_E\ \text{are functions of }(N,\mathsf U).
$$
Let $\beta_k=2^kn^{\delta-1}$, $O(\log n)$ values. For $b\in[\beta_k,2\beta_k)$ the bound $\Lambda/b$ is at most $\Lambda/\beta_k$, so an admissible curve for $b$ is admissible for $\beta_k$ with the same $\Lambda$. $\sqrt{n/b}$ and $\sqrt{n/\beta_k}$ differ by at most $\sqrt2$. (2.2) holds for all $k$ at once with failure $O(n^{-r}\log n)$, and $\varepsilon\le n^{-\delta/2}$ makes the bounds for $\Sigma_j$ uniform in $k$. This gives 2, 3, 4 and Lemma C
(an interval of $t$-length $\eta$ for $b$ has length at most $2\eta$ for $\beta_k$).
For 1, $\varepsilon^{-1}\int\rho_a(X)dt=\int\rho_{a/\varepsilon}(N-y-\mathsf U)dy$ depends on $a/\varepsilon$ only. So $(b,a)$ corresponds to $(\beta_k,a')$ with $a'=a\sqrt{b/\beta_k}\in[a,\sqrt2a)$. Take a finite net of $a'$ with mesh $a^3$ and use $|\rho_{a'}-\rho_{a''}|\le C|a'-a''|a^{-2}$. $\square$

## 6. (D) Contents from "failures at most $S^\circ-m^\circ$"

**Setting.** $f>0$ a.e. on $V$, so $F$ is strictly increasing there and $B=nA$ is a function of $y$. (**Needed:** uniqueness of contacts.) A *fit* $H$ is a histogram with empirical bin masses. A knot at an observation may count it on either side. $B$ is continuous and nondecreasing, and at a knot it equals the count there, with $|N-B|\le1$.
A *span* is an interval in one component of $nF(V)$ between two knots of $H$. Let a family of nonoverlapping spans be chosen, in any way, with
$$
\#\{\text{spans}\}\le\Lambda M,\qquad\sum_{\rm spans}\int(u')^2dt\le\Lambda M. \tag{6.1}
$$
$m^\circ,D^\circ_k$ count the occupied bins (with $k$ observations) inside spans, $S^\circ$ the observations of these bins with $-1\le N_--B\le0$. $p_k=e^{-k}k^{k-1}/k!$. **Optimality of $H$ is not assumed.**

**Lemma D0.** The number of interior contacts (points in the interior of an occupied bin of a span, not observations, with $N=B$) is at most $S^\circ-m^\circ$. In particular $m^\circ\le S^\circ$.

*Proof.* Let $Y=N-B$ on an occupied bin with $q_0$ interior contacts. $Y$ decreases strictly between observations. At the left end $Y=0$ (before an observation there that belongs to the bin). At the right end $Y\to0$, or $Y\to-1$ if the observation at the right end belongs to the bin. Just before a contact $Y>0$, just after it $Y<0$.
So on each of the first $q_0$ intervals between contacts $Y$ goes from $\le0$ to a positive value. On the last one it goes from $\le0$ to a positive value, or to $-1$ just before an observation of the bin at the right end. In each case some observation of the bin in this interval has $-1\le Y_-\le0$. That gives $q_0+1$ of them. $\square$

(In fact there is equality, unless some observation inside a bin has $Y_-=-1$ exactly: once positive, $Y$ returns to $\le0$ only through a contact.)

**Theorem D.** Let $q=q_n\ge\log n$ be a block length in $y$ and $d=d_n\in[1/n,1/13]$ a mesh. Put
$$
r_q=C\sqrt{q\log n},\qquad j_n=C_V+C_\Lambda\frac M\varepsilon\sqrt{\frac{\log n}q},\qquad\Delta_n=C(qd+\log n).
$$
Almost surely for large $n$, for all fits and all families of spans with (6.1),
$$
\boxed{\;\sup_{k\le n}|D_k^\circ-p_km^\circ|\le C\Bigl\{\frac{\Lambda Mq^2}{d^2}+(1+\Lambda)Mq+j_n(1+\Delta_n)+\sqrt{j_n\log n\,\bigl(S^\circ+\Lambda M+j_n(1+\Delta_n)\bigr)}+(S^\circ-m^\circ)\Bigr\}\;} \tag{6.2}
$$
Moreover $S^\circ\le C_\Lambda M/\varepsilon$.

*Proof.* $W=N-y$, $\mathsf U=B-y=u/\varepsilon$, $|\mathsf U|\le n$.

*Extension.* Let $u$ be the given curve on spans and $0$ elsewhere. It has at most $2\Lambda M$ discontinuities, so $u\in\mathcal U_n(3\Lambda)$ and Lemma B applies. $S^\circ\le S_V(u)+\Lambda M$: only an observation at the left end of a span can be missed. This gives the last claim.

*Blocks.* Cut the components of $nF(V)$ into blocks of length $q$, the last one shorter, at most $n+C_V$ blocks.
* *End* blocks contain an end point of a span: at most $2\Lambda M$. Every other block is disjoint from all spans or lies inside one.
* *Bad* blocks lie inside a span and have $\operatorname{osc}\mathsf U>d$. By Cauchy-Schwarz $d^2<q\int(\mathsf U')^2dy=q\int(u')^2dt$ on each. **The energy is the same number in $y$ and in $t$**, so there are at most $\Lambda Mq/d^2$.
* *Active* blocks lie inside a span, are not bad and contain some $y_c$. Here, in a span $\sigma$, $y_c$ is the leftmost knot with count $c$. Put $S_J=\{c:y_c\in J\}$.

*Three Poisson events.* Each has failure $n^{-A}$ in the Poisson model with $A$ free, by the maximal inequality, a Poisson tail and Hoeffding, and a union over at most $n^{C}$ cases. So each is summable at the cost $\sqrt n$. **Neither $M$ nor $\varepsilon$ enters.**
1. $\operatorname{osc}_JW\le C\sqrt{q\log n}$ and $N(\bar J)\le Cq$ for all blocks (needs $q\ge\log n$).
2. For all blocks $J$ and all $\theta\in d\mathbb Z$, $|\theta|\le n+1$: at most $\Delta_n$ observations lie within $3d$ of $\{c-\theta:c\in\mathbb Z\}\cap J$. (This set has $y$-measure at most $6d(q+1)$.)
3. Let $R_{J,\theta}=\{c\in\mathbb Z:c-\theta\in J,\,N(c-\theta)=c\}$ and $h=|R_{J,\theta}|\le q+1$. For all $J,\theta$ and $k\le n$: $|d_k(R_{J,\theta})-p_k(h-1)_+|\le C\sqrt{h\log n}$, $d_k$ the number of consecutive differences equal to $k$.
   Here $N(c-\theta)-c$ is a walk with steps $\mathrm{Pois}(1)-1$, whose return times are iid with law $(p_k)$ (borel-law.md, section 7).

*Number of active blocks.* At a knot $|W-\mathsf U|\le1$. So on an active block $|W-\mathsf U|\le1+C\sqrt{q\log n}+d\le r_q$. By Lemma B.4 the active blocks of full length number at most $q^{-1}C_\Lambda(M/\varepsilon)r_q$, and there are at most $C_V$ short ones. The total is at most $j_n$.

*Level.* On an active $J$ choose $\theta\in d\mathbb Z$ with $\sup_J|\mathsf U-\theta|\le2d$. **Claim:**
$$
|S_J\triangle R_{J,\theta}|\le2+\Delta_n+\#\{\text{interior contacts in }J\}. \tag{6.3}
$$
Let $t_c=c-\theta$. If $c\in S_J$ then $y_c=c-\mathsf U(y_c)$, so $|y_c-t_c|\le2d$. Drop the $c$ for which $t_c$ is within $2d$ outside or within $3d$ inside an end of $J$. These are at most two, as $5d<1$. For the others $V_c=(t_c-3d,t_c+3d)\subset J$, and these are disjoint, as $6d<1$. At most $\Delta_n$ of the $\bar V_c$ contain an observation. For the rest $N$ is constant on $\bar V_c$.
* If $c\in S_J$, then $y_c\in V_c$ is a knot and not an observation, so $N(t_c)=N(y_c)=c$ and $c\in R_{J,\theta}$.
* Let $c\in R_{J,\theta}$. Then $N\equiv c$ on $\bar V_c$, $B(t_c-3d)\le c-d$, $B(t_c+3d)\ge c+d$. If $V_c$ contains a knot, its count is $c$. Then $y_c$ is not to the right of it, and $y_c>t_c-3d$ as $B(y_c)=c$. So $c\in S_J$. If $V_c$ contains no knot, one bin covers $V_c$. It is occupied, $B$ is strictly increasing on it, and there is $y^*\in V_c$ with $B(y^*)=c=N(y^*)$, an interior contact in $J$.

Different $c$ give different contacts, and so do different blocks. This proves (6.3). Summed over active blocks the contacts are at most $S^\circ-m^\circ$ by Lemma D0.

*Summation.* In a span $\sigma$ the occupied bin sizes are the consecutive differences of its set of counts $R_\sigma$, and $m_\sigma=|R_\sigma|-1$. The blocks cut $R_\sigma$ into successive segments. One insertion or deletion changes $d_k$ by at most two.
* Junctions between segments: at most one difference for each active block. End and bad blocks are counted in full below.
* A bad block contains at most $Cq$ of the $y_c$, together $C\Lambda Mq^2/d^2$. An end block contains at most $Cq$ plus two for each span that meets it, together $C\Lambda Mq$.
* On active blocks replace $S_J$ by $R_{J,\theta_J}$ with (6.3), cost $2|S_J\triangle R_J|$ in $d_k$ and $|S_J\triangle R_J|+1$ in $|S_J|$, and use event 3. With $h_J=|R_{J,\theta_J}|$
$$
\sum_Jh_J\le m^\circ+\Lambda M+j_n(2+\Delta_n)+(S^\circ-m^\circ)=S^\circ+\Lambda M+j_n(2+\Delta_n),\qquad\sum_J\sqrt{h_J}\le\Bigl(j_n\sum_Jh_J\Bigr)^{1/2}.
$$
Adding up gives (6.2). $\square$

**Final display with $q=\lceil(\log n)^8\rceil$, $d=1/q$.** Multiply (6.2) by $\varepsilon/M$. For large $n$
$$
\boxed{\;\frac\varepsilon M\sup_{k\le n}|D_k^\circ-p_km^\circ|\le C_{\Lambda}\Bigl\{\varepsilon(\log n)^{32}+(\log n)^{-5/2}+(\log n)^{-5/4}+\frac{\varepsilon}{M}C_V\log n\Bigr\}+C\,\frac\varepsilon M(S^\circ-m^\circ)\;} \tag{6.4}
$$
with $C$ absolute in the last term. In L the first term reads $T^{-1}(\log n)^{32}$. **This $T^{-1}$ is $\varepsilon$, not $1/M$:** bad blocks cost $Mq^2/d^2$ against the total $M/\varepsilon$. The next two terms do not depend on $b$. $\varepsilon=(nb)^{-1/2}\le n^{-\delta/2}$ is enough.

**Corollary D.** Let fits $H_n$ (or sets of fits, uniformly) and spans $\mathcal S_{n,h}$ be given, $h$ a further parameter, with (6.1) for $\Lambda=\Lambda_h$ and all $n\ge n(h)$. Let $m,D_k$ count all occupied bins, and suppose
$$
\liminf_n\frac\varepsilon Mm\ge c_0>0,\qquad\limsup_n\frac\varepsilon M(S^\circ_h-m^\circ_h)\le\eta_1(h),\qquad\limsup_n\frac\varepsilon M(m-m^\circ_h)\le\eta_2(h).
$$
Then $\limsup_n\sup_k|D_k/m-p_k|\le C\{\eta_1(h)+\eta_2(h)\}/c_0$ for every $h$, with $C$ **absolute**. If $\inf_h(\eta_1+\eta_2)=0$, then $\sum_k|D_k/m-p_k|\to0$.

*Proof.* $0\le D_k-D_k^\circ\le m-m^\circ$, so $|D_k-p_km|\le|D_k^\circ-p_km^\circ|+(m-m^\circ)$. For $k>n$, $D_k=0$ and $p_k\le p_n\to0$. Use (6.4) for fixed $h$, where all terms with $\Lambda_h,C_V$ vanish. **So $\Lambda_h$ may blow up as $h\to0$.** Total variation: $\sum_k|D_k/m-p_k|\le2K\sup_k|D_k/m-p_k|+2\sum_{k>K}p_k$. $\square$

*Remarks.*
(i) *Powers of $\log n$ for $nb$.* In (6.2) one needs $(\log n)^3\ll q$, $d\sqrt{q\log n}\to0$ and $\varepsilon q^2/d^2\to0$. With $q=\lceil(\log n)^{3+2s}\rceil$, $d=(\log n)^{-2-2s}$ the terms are $(\log n)^{-s}$, $(\log n)^{-s/2}$ and $\varepsilon(\log n)^{10+8s}$. So $nb\ge(\log n)^{20+\kappa}$, any $\kappa>0$, is enough for (6.2) to be useful ($s=\kappa/32$). With $q=(\log n)^8$, $d=1/q$ one needs $nb\ge(\log n)^{64+\kappa}$.
(ii) *Rate.* If $nb\ge n^\delta$, take $q=\varepsilon^{-4/15}$, $d=q^{-3/4}$. The first four terms of (6.2) are then $O_\Lambda(\varepsilon^{1/15}(\log n)^{3/4})M/\varepsilon$. For $b=n^{-1/3}$ this is $n^{-1/45}$, as in borel-law.md, 8.1.
(iii) *All $b$ at once.* The three events do not involve $b$. With Lemma U, (6.2) and (6.4) hold uniformly in $b\in[n^{\delta-1},n^{-\delta}]$.
(iv) *Consecutive bins.* As in L: insertion changes a pattern count by at most $2p+1$ for patterns of length $p$, junctions cost $p$, Hoeffding within residue classes. Same condition.

## 7. (E) Brownian version

$W$ Brownian motion on $[0,1]$. $\rho_a$ as before, $0<a\le1$.

**Lemma E1.** For $a,a'\in(0,1]$ let
$$
D_{a,a'}(W)=\sup\Bigl\{\Bigl|\int_0^1[\rho_a(W-u)-\rho_{a'}(W-u)]dt\Bigr|:\ u\in H^1[0,1],\ \int_0^1(u')^2\le1\Bigr\},\quad u(0)\text{ free}.
$$
$D_{a,a'}$ is measurable, and for every $p<\infty$ $\|D_{a,a'}\|_p\le C_p(a^{1/14}+a'^{1/14})$. In particular for $p=8$.

*Proof.* *Measurability.* $\mathbb R\times\{u\in H^1:u(0)=0,\int(u')^2\le1\}$ is separable in the uniform norm, and for fixed $a,a'$ the integral is continuous in $u$ for this norm. So the supremum may be taken over a countable set. The same holds with $W$ replaced by a bounded measurable path.

*Bound.* For $\varepsilon\le\min(a,a')$ let $Z_\varepsilon$ be the compensated process of section 1, and $D^\varepsilon=D_{a,a'}(Z_\varepsilon)$. Apply (U2) with $a$ and with $a'$, to the same path and the same $u$. The count $\varepsilon S(u)$ cancels, so
$$
D^\varepsilon\le R_\varepsilon\bigl(a^{1/14}+a'^{1/14}+\varepsilon/a+\varepsilon/a'\bigr),\qquad\sup_\varepsilon\|R_\varepsilon\|_p<\infty .
$$
$Z_\varepsilon\Rightarrow W$ in $D[0,1]$ as $\varepsilon\to0$, and $W$ is continuous. By Skorokhod's theorem there are copies, along a sequence $\varepsilon\to0$, with $\|Z_\varepsilon-W\|_\infty\to0$ a.s. Since $\operatorname{Lip}\rho_a\le Ca^{-2}$,
$$
|D_{a,a'}(W)-D_{a,a'}(Z_\varepsilon)|\le C(a^{-2}+a'^{-2})\|Z_\varepsilon-W\|_\infty\to0\quad\text{for fixed }a,a',
$$
uniformly over **all** $u$. By Fatou $\|D_{a,a'}(W)\|_p\le\liminf_\varepsilon\|D^\varepsilon\|_p\le C_p(a^{1/14}+a'^{1/14})$. $\square$

**Lemma E2.** Let $(W,u)$ be random paths on $[0,1]$ on one probability space. $W-W(0)$ has the law of Brownian motion, $u\in H^1[0,1]$ a.s. and $\mathbb E\int_0^1(u')^2\le\Lambda$. The dependence is arbitrary: $u$ may depend on all of $W$ and on more. Then for $a,a'\in(0,1]$
$$
\Bigl|\mathbb E\int_0^1[\rho_a(W-u)-\rho_{a'}(W-u)]dt\Bigr|\le C(1+\Lambda)^{7/8}(a^{1/14}+a'^{1/14}). \tag{7.1}
$$

*Proof.* Let $\bar a=\max(a,a')$. For a dyadic $J\subset[0,1]$ of length $\ell=2^{-j}$ let $W_J(s)=\ell^{-1/2}(W(t_J+s\ell)-W(t_J))$, a Brownian motion, and
$$
D_J=\sup_{\int_J(v')^2\le1}\ell^{-1/2}\Bigl|\int_J[\rho_a(W-v)-\rho_{a'}(W-v)]dt\Bigr|=D_{a/\sqrt\ell,\,a'/\sqrt\ell}(W_J).
$$
($\rho_a(\sqrt\ell x)=\ell^{-1/2}\rho_{a/\sqrt\ell}(x)$ and $dt=\ell ds$. $D_{\cdot,\cdot}$ is defined by the same formula for widths above one.) Then
$$
\|D_J\|_8\le C\min\{1,(\bar a2^{j/2})^{1/14}\}. \tag{7.2}
$$
If $\bar a\le\sqrt\ell$ this is Lemma E1. If $\bar a>\sqrt\ell$ we need $\|D_J\|_8\le C$. A width $\alpha>1$ gives $\int_0^1\rho_\alpha\le C/\alpha\le C$. A width $\alpha\le1$ gives $\int_0^1\rho_\alpha(W_J-v)\le\int_0^1\rho_1(W_J-v)+D_{\alpha,1}(W_J)\le C+D_{\alpha,1}(W_J)$, uniformly in $v$.

Bisect $[0,1]$ while the energy of $u$ on the cell exceeds one. Since $\int(u')^2<\infty$, the energy of dyadic cells of length $2^{-j}$ tends to zero uniformly, so this stops at a finite random depth: **there is no last generation**. Let $\mathcal L_j$ be the leaves of depth $j$. $\#\mathcal L_0\le1$, and for $j\ge1$ $\#\mathcal L_j\le2\int_0^1(u')^2$, so $\mathbb E\#\mathcal L_j\le1+2\Lambda$. $D_J$ is a function of the increments of $W$ in $J$ and bounds the leaf for whatever $u$ was chosen. By Hölder on $\Omega\times\{J\text{ of depth }j\}$
$$
\mathbb E\sum_{J\in\mathcal L_j}2^{-j/2}D_J\le2^{-j/2}(\mathbb E\#\mathcal L_j)^{7/8}\Bigl(\sum_{J}\mathbb ED_J^8\Bigr)^{1/8}\le C(1+\Lambda)^{7/8}2^{-3j/8}\min\{1,(\bar a2^{j/2})^{1/14}\}.
$$
Sum over $j$. $\square$

**Corollary E3 (stationary pairs).** Let $W$ be two-sided Brownian motion, $u\in H^1_{loc}(\mathbb R)$, $X=W-u$, and let (increments of $W$, $X$) be stationary under shifts, with $\mathbb E\int_0^1(u')^2\le\Lambda$. Then for $a,a'\in(0,1]$
$$
|\mathbb E\rho_a(X(0))-\mathbb E\rho_{a'}(X(0))|\le C(1+\Lambda)^{7/8}(a^{1/14}+a'^{1/14}).
$$
So $\kappa_X=\lim_{a\to0}\mathbb E\rho_a(X(0))$ exists, $\kappa_X\le C(1+\Lambda)^{7/8}$, and $|\mathbb E\rho_a(X(0))-\kappa_X|\le C(1+\Lambda)^{7/8}a^{1/14}$.

*Proof.* $X(t)$ has the law of $X(0)$ for each $t$. $\rho_a\le C/a$ is bounded, so by Fubini $\mathbb E\int_0^1\rho_a(X)dt=\mathbb E\rho_a(X(0))$. Use (7.1). For the bound on $\kappa_X$ take $a'=1$. $\square$

*Remarks.* (i) Only this is used of stationarity: the one-point law of $X(t)$ is constant on $[0,1]$. Ergodicity, adaptedness and uniqueness of $u$ are not used. $W$ need not be Brownian in a filtration to which $u$ is adapted, because $D_J$ is a supremum over all curves.
(ii) $W$ must be a Brownian motion under the law that is used. For a statement conditional on a variable $\gamma$, $W$ must be Brownian given $\gamma$, for example independent of it, and $\Lambda$ is the conditional energy. **It is not enough to condition on an event that involves $W$.** On an event $A$ with $\Pr(A)=\pi$ the factor $\pi^{-1/8}$ appears in $\|D_J\|_8$, by $\mathbb E[D_J^8|A]\le\pi^{-1}\mathbb ED_J^8$.
(iii) With two different mollifiers $\rho,\tilde\rho$ the same proof bounds $\int\rho_a-\int\tilde\rho_{a'}$, since both are compared with the same $\varepsilon S$. So $\kappa_X$ does not depend on $\rho$.
(iv) $L^8$ in E1 is not special. The exponent $\frac1{14}$ is that of Corollary 4.

## 8. Every place where L uses $M=1/\varepsilon$

| Place | In L | In general | Role |
|---|---|---|---|
| Leaf bound | $T\sqrt b\,K_J$ | $\varepsilon^{-1}\sqrt\ell\,K_J$ | jump size |
| Candidates at depth $j$ | $c_VT2^j\le n_j\le2T2^j$ | $c_VM2^j\le n_j\le2M2^j$ | time |
| Selected cells | $2(\Lambda+1)T$ | $2(1+\Lambda)M$ | time |
| Normalization | $T^{-2}$ | $\varepsilon/M$ | product |
| Failure of $\sum K_J^8$ | $T^{-p}2^{-jp}$ | $M^{-p}2^{-jp}$ | time |
| Last generation | length below $2T^{-2}$, $\mathbb EN(J)\le2$ | below $2\varepsilon^2$, same | jump size |
| Mollifier on last generation | $C/(Ta)$ | $C\varepsilon/a$ | jump size |
| Relative error in Corollary 4 | $1/(Ta)$ | $\varepsilon/a$ | jump size |
| Number of depths | $O(\log T)$ | $O(\log(1/\varepsilon))$ | jump size |
| Time in tube | $C_\Lambda T^2r$ | $C_\Lambda(M/\varepsilon)r$ | product |
| $y=T^2t$ | $T^2$ | $\varepsilon^{-2}$ | jump size |
| Conditioning | $T\cdot T^2=n$ | $M\varepsilon^{-2}=n$ | both, must be exact |
| Bad blocks | $\Lambda Tq/d^2$, relative cost $T^{-1}q^2/d^2$ | $\Lambda Mq/d^2$, relative cost $\varepsilon q^2/d^2$ | time, then jump size |
| Active blocks | $T^2\sqrt{\log n/q}$ | $(M/\varepsilon)\sqrt{\log n/q}$ | product |
| End blocks | $C_hq$ or $CTq$ | $C\Lambda Mq$, relative cost $\varepsilon q$ | time |
| Bins of height above $C_0$ | $O_G(T)$ observations | $O(M)$ observations, relative $\varepsilon$ | time |

For the last line: such a bin of width $w$ has $H_0\ge2f$, so it costs $nL_{\rm bin}\ge nwH_0^2/4$ and holds $nwH_0\le4nL_{\rm bin}/H_0$ observations.

## 9. How much of $n^{\delta-1}\le b\le n^{-\delta}$ is needed

* *Upper end, $M\ge n^\delta$.* Used only in (2.4) and its analogue in section 4, because the inputs are stated as "all fixed moments". If one has polynomial growth $\|K_J\|_p\le(Cp)^{D}$, then $M\ge(\log n)^{D'}$ is enough, for some $D'$ depending on $D$. Indeed for centered independent terms
$$
\Bigl\|\sum_J(K_J^8-\mathbb EK_J^8)\Bigr\|_p\le C\sqrt{p\,n_j}\,\max_J\|K_J^8\|_p\le(C'p)^{D''}\sqrt{n_j},
$$
  so with $p=\log n$ the failure probability in (2.4) is at most $\bigl\{(C'\log n)^{D''}/(\eta_0\sqrt{n_j})\bigr\}^{\log n}$, which is $n^{-\omega(1)}$ if $M\ge(\log n)^{2D''+2}$.
  The draft's proof has $R$ polynomial in variables with exponential tails and $Q\le R(1+Q^{5/6})$, hence $Q\le CR^6$. So such a $D$ should exist for $Q$ and for the $R$ of (U2). **No note states or refereed this.** For fixed moments only, a power of $n$ is what the proof needs.
* *Lower end.* Lemmas A, B, C need only $\varepsilon\to0$, that is $nb\to\infty$. (D) needs $nb\ge(\log n)^{20+\kappa}$. If $nb$ stays bounded, everything fails: $\varepsilon\not\to0$, and (U2) says nothing.
* *In probability.* For Lemmas A to C with limits in probability, $M\to\infty$ and $nb\to\infty$ are enough. Treat the cells in the two halves of $[0,M]$ separately. An event on one half costs a constant factor for the conditioning, and $p=1$ in (2.4) suffices.

## 10. Hidden assumptions

1. $b_n$ is one deterministic sequence, or the uniform version of section 5 is used.
2. $M\varepsilon^{-2}=n$ exactly. If $t$ is normalized with another constant, rescale before conditioning.
3. $V$ is fixed while $b\to0$ (or its components have $P\ge b$ and $|t(V)|\ge cM$). For a window shrinking with $n$ only $|t(V)|\ge n^{\delta'}$ is needed for the failure probability, and the bounds stay relative to $M$.
4. $E_n$ in Lemma B.3 is deterministic. Data dependent sets are covered only as few short intervals (Lemma C).
5. In (D) $f>0$ a.e. on $V$, and the energy bound (6.1) has to come from elsewhere. $S^\circ$ uses the **true** curve $u$ of the fit on spans.
6. (6.1) is what fails first for other fits: the energy must be $O(M)$, that is $n\int(H-f)^2/f=O(1/b)$ on the spans. For a fit far from calibrated at scale $b$ nothing is claimed.
7. The local limit (L, Proposition 5) is not part of this audit. It uses $T$ also through $f(x)=f(x_0)\{1+\gamma s/T\}$ and must be redone with $M$ and $\varepsilon$: $\gamma s$ then has the coefficient $\varepsilon^{-1}M^{-1}=n^{1/2}b^{3/2}$ in $u'$.

## 11. Check

Exact arithmetic, 4000 random samples with $4\le n\le40$ and random knots, some at observations with either count. 31538 occupied bins: $S=1+\#$contacts in every one. 5729 blocks that are not bad: (6.3) never violated, with the actual number of observations in place of $\Delta_n$. 2145 contacts occurred. This tests the deterministic parts of (D) only.
