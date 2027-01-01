# The count and the bin contents under one condition

Target: Theorems A and B of [theorems.md](theorems.md) under (T) alone.

**Result.** Both hold under (T), with nothing added. Both hold **almost surely**, A also in every $L^p$, $p<\infty$.

**Status.** Refereed by two other agents: [A](../reviews/limit-referee-a.md) (sections 0 to 6, Theorem A) and [B](../reviews/limit-referee-b.md) (sections 7 and 8, Theorem B). Both found it correct, with no gap.
The repairs made afterwards were reread by the same referees and found correct. **What Lean has.** Both theorems almost surely for every density in $H^1[0,1]$ ([`oracle_count_ae`, `oracle_contents_ae`](../lean/AlmostSure/FinalMain.lean)), and for tame densities ([tame-almost-sure.md](tame-almost-sure.md)). *Not in Lean:* condition (T), which allows jumps, singular parts and countably many pieces, and convergence in $L^p$ for $p>1$. The inputs are refereed notes, listed in [section 1](#1-what-is-quoted). Section 8 is an independent second proof of one of them, with a rate.

## 0. Statements

Setting, $L$, $L_*$, $m^\pm$ and $I_R(f)=\int_R(f|f'|)^{1/3}$ as in [general-densities.md](general-densities.md), section 1. $T=n^{1/3}$, $p_k=e^{-k}k^{k-1}/k!$. $D_k(H)$ is the number of bins with exactly $k$ observations.
All samples are the first $n$ terms of one iid sequence. $\kappa$ is the constant of [mean-constant.md](mean-constant.md). For $\tau>0$ let $\mathcal H_n(\tau)=\{H:L(H)<L_*+\tau\}$.

**Condition (T).** There are disjoint bounded intervals $S_k$ covering $\mathbb R$ up to a null set for $f$, with
$\sum_kw_k^{2/3}<\infty$, $w_k=|S_k|\max(\sup_{S_k}f,\operatorname{Var}_{S_k}f)$.

**Theorem A.** Under (T),
$$
\lim_{\tau\downarrow0}\ \sup_{H\in\mathcal H_n(\tau)}\Bigl|\frac{m(H)}{n^{2/3}}-\kappa I(f)\Bigr|\longrightarrow0\qquad\text{almost surely and in }L^p\text{ for every }p<\infty .
$$

**Theorem B.** Under (T) with $I(f)>0$,
$$
\lim_{\tau\downarrow0}\ \sup_{H\in\mathcal H_n(\tau)}\ \sum_{k\ge1}\Bigl|\frac{D_k(H)}{m(H)}-p_k\Bigr|\longrightarrow0\qquad\text{almost surely.}
$$

**Tolerance.** Let $\eta_n\to0$. If
$$
\sup_k|S_k|\,w_k<\infty, \tag{0.1}
$$
both hold with the supremum over $\mathcal H_n(\eta_nn^{-3})$. (0.1) holds for bounded support and for Cauchy tails with dyadic pieces, and fails for the dyadic pieces of $x^{-1-\alpha}$, $\alpha<1$. Shorter pieces, of length $x^{(1+\alpha)/2}$, satisfy (T) and (0.1) for every $1/5<\alpha\le1$.
It says the same as "$|S_k|\le Cn$ whenever $nw_k\ge1$": if $|S_k|w_k\le M$ and $nw_k\ge1$ then $|S_k|\le Mn$. Conversely take $n=\lceil1/w_k\rceil$, which gives $|S_k|w_k\le C(1+w_k)$, and $w_k$ is bounded.

Jumps, singular parts, zeros, poles, tails, constant pieces, and densities that are monotone on no interval are all allowed.

## 1. What is quoted

| | Input | Source | Status there |
|---|---|---|---|
| Q1 | Tube lemma: $Q$ with all fixed moments, all curves at once. Oscillation and Bernstein bounds. | [draft](../note/count-growth.tex), section 2 | audited, partly Lean |
| Q2 | $m\le S$ bin by bin. Gain from two robust crossings in one bin. | [mean-constant.md](mean-constant.md), section 2 | refereed |
| Q3 | Tube jumps against fixed width, and the count of non-robust jumps (Corollary 4). | same, section 3 | refereed |
| Q4 | At most one ground state for almost every path (Theorem 3), scaling. | same, sections 4, 5 | refereed |
| Q5 | Existence of the ground state law, $\omega(r)=\mathbb E\rho_r(X(0))$, and $\lvert\omega(r)-\kappa\rvert\le Cr^{1/14}$ for $r\le1$, $\kappa\in(0,\infty)$. | same, sections 6, 7 | refereed |
| Q6 | Exceptional sets, estimate (2): uniform over deterministic Borel sets, supremum over sets outside the probability. | [compact-h1-counts.md](compact-h1-counts.md), section 2. Or Proposition 9 below, which gives more. Either one suffices. | [refereed](../reviews/compact-h1-referee.md). Proposition 9: [refereed](../reviews/limit-referee-b.md) |
| Q7 | Local count envelopes: estimate (1), bounded variation, higher moments. | [compact-h1-counts.md](compact-h1-counts.md), sections 1, 4 and 5.1 | refereed, general form (1.1) checked by [referee A](../reviews/limit-referee-a.md) |
| Q8 | Finiteness of $L_*$, split identity (1), cutting (2), locality, comparator (Lemma 2), $I(f)<\infty$ (Theorem 3, first line of its proof). | [general-densities.md](general-densities.md), sections 1, 2, 5, 6 | refereed |
| Q9 | Tube time (Lemma 2), blocks, levels (Lemma 3 apart from forced contact), first returns: (I4), (3.2), (3.3), (5.1), (5.2), (6.1), (7.1), (7.3). For consecutive bins also section 8.2. | [borel-law.md](borel-law.md) | refereed. The main theorem there (linear density) is in Lean |

Standard facts used without a reference: Egorov, differentiation of measures, Dvoretzky–Kiefer–Wolfowitz, Hoeffding, Rosenthal, Bernstein for Poisson counts, the functional limit theorem, Skorokhod representation.

Not used: any lower count bound from the other notes, condition (M) or (S), Proposition 7 or Theorem 6 of general-densities.md, and the unrefereed remark in compact-h1-referee.md.
An older proof for $H^1$ on $[0,1]$ with equal bins as comparator was the model for sections 4 and 5. It does not cover (T).

**Two points on Q3 and Q7.**

* Corollary 4 bounds the error by variables $R$ with all fixed moments, uniformly in $\varepsilon$ (stated at the start of section 3 there).
* Q7 in the form used here. Let $S$ be a bounded interval with $q=P(S)$, $w=|S|$, $V=\operatorname{Var}_S f<\infty$. A deterministic subdivision of $S$ into cells $J$, $\lambda_J=nP(J)$, and variables $Y_J$, functions of the increments of the Poissonized sample in $J$, satisfy:
  if $N=n$ and $\tau\le\min_{\lambda_J>4}\lambda_J/(n^2|J|)$, every $H\in\mathcal H_n(\tau)$ has at most $\sum_JY_J$ occupied bins with first observation in $S$, and
$$
\mathbb E\sum_JY_J\le C\bigl[\sqrt{nq}+n^{2/3}(wqV)^{1/3}\bigr],\qquad \|Y_J\|_{p}\le C_p\sqrt{\lambda_J}\ (\lambda_J>4),\qquad Y_J=N(J)\ (\lambda_J\le4). \tag{1.1}
$$
  Here $\mathbb E$ and $\|\cdot\|_p$ refer to the Poisson model. The number of cells is finite. The comparison is local, so the rest of the line does not matter. Origin of the general form:
  * *Bounded variation:* compact-h1-counts.md, section 4, with $V$ the variation on the interior.
  * *Every $p>2$:* A1 is written for $p=12$, with sixteenth moments on the leaves. Replace 16 by any $r>p$. The leaf bound becomes $(1+2B_U)^{1-1/r}(\sum K_J^r)^{1/r}$, and the sums over depths and over windows are $\sum_i2^{-i/2+i/r}$ and $\sum_j2^{-j/2+j/p}$. Both converge.
    Spans shorter than one cost $C(1+\lambda_J)^{1/p}\le C\sqrt{\lambda_J}$.
  * *Tolerance:* the comparison with one chord needs only $n\tau\le P(J)/|J|$, which is the stated condition.

**Conditioning.** An event of the Poisson model of probability $\pi$ has probability at most $C\sqrt n\,\pi$ for the sample. "Summable" means at most $n^{-2}$ for the sample. Then Borel–Cantelli applies, without independence in $n$.

## 2. The good set

Assume $I(f)>0$ in sections 2 to 5. Take $f$ right-continuous inside each $S_k$. It is differentiable at almost every point there.

Let $G$ be a compact set with $P(G)>0$, contained in the union of the interiors of the $S_k$, such that for some $f_0,g_0>0$
$$
f_0\le f\le1/f_0,\qquad g_0\le|f'|\le1/g_0\quad\text{on }G,
$$
$$
e(h)=\sup\Bigl\{\frac{|f(y)-f(x)-f'(x)(y-x)|}{|y-x|}:x\in G\cap\operatorname{int}S_k,\ y\in\operatorname{int}S_k,\ k\ge1,\ 0<|y-x|\le h\Bigr\}\longrightarrow0\quad(h\to0). \tag{2.1}
$$
By Egorov's theorem and inner regularity there are such $G$ with $I_{\mathbb R\setminus G}(f)$ as small as we like ($I(f)<\infty$, because $I_{S_k}\le w_k^{2/3}$ by Hölder). (The supremum over $y$ may be taken over rational $y$, so it is measurable.)
**Nothing is assumed about $f$ at points outside $G$ except (2.1) itself.** $G$ may be nowhere dense.

For $h>0$ let $V_h=\{y:\operatorname{dist}(y,G)\le2h\}$, a finite union of compact intervals. Fix $h_1$ so small that $e(4h_1)\le g_0/100$, $f_0/2\le f\le2/f_0$ on $V_{h_1}$, and the $4h_1$-neighbourhood of $G$ lies in the union of the open intervals $\operatorname{int}S_k$. So the restriction on $y$ in (2.1) is void for $h\le4h_1$.
By compactness only finitely many $S_k$ are met, and each component of $V_{h_1}$ lies in one of them. So $f$ **has bounded variation on** $V_0:=V_{h_1}$. Below $0<h\le h_1$. As $h\downarrow0$, $V_h\downarrow G$ and $P(V_h\setminus G)\to0$.

Constants $C_G$ depend on $f,G,h_1$ and not on $h$. Tolerances $\tau_n$ with $n\tau_n\to0$ are used up to section 4. They may depend on the sample.

**Lemma 1 (short bins at $G$).** Fix $h\le h_1$. Almost surely, for all large $n$, every $H\in\mathcal H_n(\tau_n)$ has, for every $x\in G$, a knot in $[x+\frac h2,x+\frac{3h}2]$ and one in $[x-\frac{3h}2,x-\frac h2]$.
In particular a bin that meets $G$ has length at most $3h$.

*Proof.* Suppose the first interval, $K$, has no knot. One bin contains it. Let $K'$ be the middle half of $K$, of length $h/2$, and cut it out of the bin as ten equal bins. By (2.1) $f$ is on $K$ within $\eta h$, $\eta=2e(2h)\le g_0/50$, of an affine function with slope $g=f'(x)$.
In $L^2(K')$ this error has norm at most $\eta h\sqrt{h/2}\le0.015\,|g|h^{3/2}$, while the affine function has distance $|g|(h/2)^{3/2}/\sqrt{12}\ge0.10\,|g|h^{3/2}$ from the constants.
So the old loss on $K'$ is at least $(0.085)^2g^2h^3$ and the new bias at most $(0.011+0.015)^2g^2h^3$. By (2) of general-densities.md the rest of the change is at most $C_h\|P_n-F\|_\infty^2$, since all new and remaining parts have length at least $h/20$.
Hence $c\,g_0^2h^3\le C_h\|P_n-F\|_\infty^2+\tau_n$. By the Dvoretzky–Kiefer–Wolfowitz inequality this has probability at most $2e^{-c_hn}$ as soon as $\tau_n$ is small. The bound is the same for all $x$ and $H$. $\square$

**The curve.** $t=TF(x)$, $\varepsilon=1/T$, $Z=(N-T^2t)/T$, $u=(nA-T^2t)/T$, $X=Z-u$, as in mean-constant.md. $F$ is bi-Lipschitz on $V_0$. On each component $V_{0,i}$ let $a_i,b_i$ be the first and last knots of $H$. Let $\bar u=u$ between them, continued as a constant to the rest of $V_{0,i}$.
From now on $X=Z-\bar u$. By Lemma 1 with $h=h_1$, $[x-\frac{h_1}2,x+\frac{h_1}2]\subset[a_i,b_i]$ for all $x\in G\cap V_{0,i}$, so there $\bar u=u$.

**Lemma 2 (energy).** There is $\Lambda=\Lambda_G$ such that almost surely, for all large $n$ and all $H\in\mathcal H_n(\tau_n)$, $\sum_i nL_{[a_i,b_i]}(H)\le\Lambda T$ and $\int_{TF(V_0)}(\bar u')^2dt\le\Lambda T$.

*Proof.* Fix $i$, $S=V_{0,i}$, and apply Lemma 2 of general-densities.md with $M=\lceil T\rceil$. It gives a partition of $[a_i,b_i]$ with at most $M+3$ bins of length at least $s_0=|S|/M^2$, whose bias costs at most $5n|S|V_S^2/M^2\le C_GT$. All but two bins belong to one deterministic partition $\pi$ of $S$.
In the Poisson model the noise terms $n\Delta(B)^2/|B|$, $B\in\pi$, are independent with all moments bounded, because $n|B|\ge ns_0\ge c_GT$ and $f$ is bounded. Centered moments of order $2p$ of their sum are $O(T^p)$. So the sum exceeds $C_GT$ with probability at most $C_pT^{-p}$, summable for $p=9$.
The two bins with data-dependent ends have length at least $s_0$. With summable failure $|n\Delta(B)|\le C(\sqrt{nP(B)\log n}+\log n)$ for all intervals $B$, so they cost at most $C_G(\log n)^2$. By locality $nL_{[a_i,b_i]}(H)\le C_GT+n\tau_n$. Finally $\int(u')^2dt=n\int(H-f)^2/f$ and $f\ge f_0/2$. $\square$

No equal-bin comparator is used, so jumps of $f$ in $V_0$ do no harm.

## 3. Sums over leaves, for one sample path

Let $V$ be a finite union of intervals in $V_0$. Cut the components of $TF(V)$ into equal roots with length in $[\frac12,1]$ and bisect them until the length is below $2T^{-2}$. Depth $j$ has $n_j$ cells $J$, of length $b\in[2^{-j-1},2^{-j}]$. For large $n$
$$
c_VT2^j\le n_j\le2T2^j .
$$
The upper bound is absolute, since $TF(V)$ has length at most $T$. **Only the upper bound enters the constants** $C_\Lambda$ below. The lower one depends on $P(V)$ and is used for failure probabilities only.
Let $\mathcal U_n$ be the set of curves on $TF(V)$ that are absolutely continuous on each component, with $\int(u')^2\le\Lambda T$.

**Lemma 3.** For each cell let $\Theta_J(u)$ be a functional of the increments of $N$ in $J$ and of $u|_J$, additive under bisection. Let $K_J\ge0$ be functions of the increments of $N$ in $J$ with $\sup_{n,J}\mathbb EK_J^p<\infty$ for every $p$, such that
$|\Theta_J(u)|\le T\sqrt b\,K_J$ if $\int_J(u')^2\le1$, and for **all** $u$ if $J$ is of the last generation. Put $\vartheta_j^8=\limsup_nn_j^{-1}\sum_{J\text{ at depth }j}\mathbb EK_J^8$ (Poisson model). Then almost surely
$$
\limsup_n\ \sup_{u\in\mathcal U_n}T^{-2}\Bigl|\sum_{\text{roots}}\Theta_J(u)\Bigr|\le C_\Lambda\sum_{j\ge0}2^{-j/4}\vartheta_j .
$$

*Proof.* The $K_J$ at one depth are independent. By centered moments of high order, with summable failure $\sum_JK_J^8\le\sum_J\mathbb EK_J^8+\eta n_j$ for all $j$ at once, for each rational $\eta>0$. (The failure probability at depth $j$ is $C_{p,\eta}n_j^{-p}$. This is the only use of $n_j\ge c_VT2^j$.)
Given $u$, bisect cells of energy above one. Selected cells at depth $j\ge1$ have disjoint parents of energy above one, and there are at most $2T$ roots, so at most $2(\Lambda+1)T$ cells are selected at each depth. By Hölder and $n_j\le2T2^j$ their contribution is at most
$$
C\,T2^{-j/2}(C_\Lambda T)^{3/4}\Bigl(\sum_JK_J^8\Bigr)^{1/8}n_j^{1/8}\le C_\Lambda T^2\,2^{-j/4}\Bigl(n_j^{-1}\sum_JK_J^8\Bigr)^{1/8}.
$$
The last factor is bounded for all $j$, and its upper limit is at most $(\vartheta_j^8+\eta)^{1/8}$ for each $j$. Use dominated convergence in $j$, then $\eta\to0$. $\square$

The curve $u$ and the selected cells may depend on the whole sample. Only the list of candidates is deterministic.

For $u\in\mathcal U_n$ let $S_E(u)$ be the number of observations in $E\subset V$ with $-\varepsilon\le X_-\le0$, and $S^\beta_E(u)$ the number of those that are not $\beta$-robust, that is, without $X_-<-\beta\varepsilon$, $X>\beta\varepsilon$.
$\rho_a$ is the mollifier of mean-constant.md, $\rho_a\le C/a$.

**Lemma 4.** Almost surely, for all rational $a,\beta\in(0,1)$, for every $V$ and $E$ from countable families:

1. $\displaystyle\limsup_n\sup_{\mathcal U_n}\Bigl|\frac{S_V(u)}{T^2}-\frac1T\int_{TF(V)}\rho_a(X)\,dt\Bigr|\le C_\Lambda a^{1/14}$ and $\displaystyle\limsup_n\sup_{\mathcal U_n}T^{-2}S_V^\beta(u)\le C_\Lambda\beta$.
2. For a Borel set $E\subset V$: $\displaystyle\limsup_n\sup_{\mathcal U_n}T^{-2}S_E(u)\le C_\Lambda\,\Omega\bigl(P(E)/P(V)\bigr)$, where $\Omega(\delta)\to0$ as $\delta\to0$, and $\Omega$ depends on nothing else.
3. $\bigl|\{y\in nF(V):|N(y)-y-Tu|\le r\}\bigr|\le C_\Lambda T^2r$ for all $u\in\mathcal U_n$ and all $r\ge1$, for large $n$. Here $y=T^2t=nF(x)$.

*Proof.* On a cell $J$ divide $Z,u$ by $\sqrt b$. The jump size becomes $\varepsilon_J=1/(T\sqrt b)\le1$, and $\varepsilon_J\to0$ at fixed depth.

*Last generation.* There Lemma 3 asks for a bound for all $u$, whatever the energy. The three counts $S_J,S^\beta_J,S_{E\cap J}$ are at most $N(J)$, and $T\sqrt b\ge1$. So **in 1 and in 2 the variable $K_J$ below is increased by $N(J)$ on cells of the last generation.** Its moments are bounded, as $\mathbb EN(J)\le2$.
A fixed depth is not the last generation for large $n$, so no $\vartheta_j$ changes.

*1.* $\Theta_J=S_J-T\int_J\rho_a(X)$. By Corollary 4 of mean-constant.md $K_J=R\,[(a/\sqrt b)^{1/14}+1/(Ta)]$ is allowed if $\sqrt b\ge a$, and $K_J=CQ$ otherwise. On the last generation also $T\int_J\rho_a\le C/(Ta)\le C$ for large $n$, so add $N(J)+C$ there.
Thus $\vartheta_j\le C\min\{1,(a2^{j/2})^{1/14}\}$ and $\sum_j2^{-j/4}\vartheta_j\le Ca^{1/14}$. For the second part $K_J=R(\beta+\beta^{-1}\varepsilon_J^{1/7})$, or $Q$ if this is smaller, so $\vartheta_j\le C\beta$ for each $j$.

*2.* On cells of energy at most one, with $B_\varepsilon(D)$ as in compact-h1-counts.md, section 2, $K_J=B_{\varepsilon_J}(D_J)\le Q$, where $D_J$ is the rescaled set $TF(E)\cap J$. Let $\delta=P(E)/P(V)$. The cells of one depth have lengths within a factor two, so by Markov at most $2\sqrt\delta\,n_j$ of them have $|D_J|>\sqrt\delta$, for every $V$. By (2) there and the moments of $Q$,
$\varpi(\delta)=\limsup_{\varepsilon\to0}\sup_{|D|\le\delta}\mathbb EB_\varepsilon(D)^8\to0$ as $\delta\to0$. So $\vartheta_j^8\le C\sqrt\delta+\varpi(\sqrt\delta)=:\Omega(\delta)^8$ for every $j$.

*3.* This is Lemma 2 of borel-law.md with $K_J=2Q_J$: on a leaf of $y$-length $\ell=T^2b$ and energy at most one the time is at most $Q_Jr\sqrt\ell=r\,T\sqrt b\,Q_J$, and otherwise trivially at most $2r\sqrt\ell$. $\square$

The constants depend on $V$ through $\Lambda$ only, because only $n_j\le2T2^j$ entered them. This is used for $V=V_h$, $h\downarrow0$, with the common $\Lambda=\Lambda_G$.

## 4. The local limit at points of $G$

For $x\in G$ let $\gamma(x)=f'(x)/f(x)^2$, so $|\gamma|$ is between two positive constants.

**Proposition 5.** Almost surely, for each rational $a\in(0,1)$ and every sequence $H_n\in\mathcal H_n(\tau_n)$ with $n\tau_n\to0$,
$$
\frac1T\int_{TF(G)}\rho_a(X)\,dt\ \longrightarrow\ \lambda_a(G)=\int_G|\gamma|^{1/3}\,\omega\bigl(a|\gamma|^{1/3}\bigr)f\,dx,\qquad \lim_{a\to0}\lambda_a(G)=\kappa I_G(f).
$$

*Proof.* The second limit is Q5, as $|\gamma|^{1/3}f=(f|f'|)^{1/3}$. For the first, the sample path is fixed from step 2 on, and only a point $x_0$ is random, with law $P(\cdot\,|\,G)$. Put $t_0=TF(x_0)$, $Z^\circ(s)=Z(t_0+s)-Z(t_0)$, $u^\circ(s)=\bar u(t_0+s)-Z(t_0)$, $K^\circ=\{\text{knots}\}-t_0$ (in $t$).

*Step 1 (paths).* For almost every sample path, under the law of $x_0$ alone,
$$
(\gamma(x_0),Z^\circ)\Rightarrow(\gamma,W),\qquad W\text{ two-sided Brownian motion, independent of }\gamma. \tag{4.1}
$$
Let $\varphi_1$ be a bounded continuous function of $\gamma$ and $\varphi_2$ one of the path on $[-R,R]$. $\int_G\varphi_1(\gamma)\varphi_2(Z^\circ)f\,dx$ is a sum of $O(T)$ pieces of size $O(1/T)$, one per unit $t$-interval. Each piece depends on increments within distance $R+1$, so $O(R)$ colours give independent pieces.
By Hoeffding the deviation from the Poisson mean exceeds $\eta$ with probability at most $C_Re^{-c_R\eta^2T}$. The mean converges by the functional limit theorem for the compensated Poisson process and dominated convergence. A countable family of test functions determines weak convergence. $\gamma$ need only be measurable.

*Step 2 (density).* $x-x_0=s/(Tf(x_0))+O(T^{-2})$ at $t=t_0+s$, so by (2.1), uniformly in $x_0\in G$ and $|s|\le R$,
$$
f(x)=f(x_0)\{1+\gamma(x_0)s/T+o(1/T)\}. \tag{4.2}
$$
This needs differentiability **at $x_0$ only**, uniformly over $G$. For large $n$ the window lies in $[a_i,b_i]$, so $\bar u=u$ there.

*Step 3 (tightness).* By Fubini and Lemma 2 the mean over $x_0$ of $\int_{t_0-R}^{t_0+R}(\bar u')^2$ is at most $2R\Lambda/P(G)$. If $[t_0+R,t_0+2R]$ has no knot, $u'=T(H/f-1)$ with one height $H$. By (4.2) either the energy there tends to infinity or $u'=c-\gamma s+o(1)$ uniformly, with energy at least $\gamma^2R^3/12-o(1)$.
So by Markov this happens with probability at most $C_GR^{-2}+o(1)$. The same holds on the left. At a knot $|\bar u-Z|\le\varepsilon$. Hence $u^\circ$ is tight locally uniformly and in weak $H^1_{loc}$, and $K^\circ$ in the (compact) space of closed sets.

*Step 4 (limits).* Take a subsequence along which $(x_0,\gamma(x_0),Z^\circ,u^\circ,K^\circ)$ converges in law, and represent it with almost sure convergence. The first component is tight because $G$ is compact. The law of $(x_0,\gamma(x_0))$ does not depend on $n$, so the limit has the form $(x_0,\gamma,W,u_\infty,K)$ with $\gamma=\gamma(x_0)$.
The represented places $x_0^{(n)}$ vary with $n$. (4.2) and the inequality below hold for each of them, with errors uniform on $G$. $f(x_0^{(n)})$ need not converge, but it lies in $[f_0,1/f_0]$, and the inequality is divided by it.

* $K$ is unbounded in both directions: $\Pr(K\cap[R,2R]=\emptyset)\le C_GR^{-2}$ for every $R$. $u_\infty=W$ on $K$.
* On a compact part of a gap of $K$ there is no knot for large $n$, so $u_\infty'$ is a constant minus $\gamma s$.
* *Optimality.* Let $p<q$ in $K$ and let $\pi$ be a finite partition of $[p,q]$. Take knots $p_n\to p$, $q_n\to q$ and replace the knots between them by the inner points of $\pi$. This changes nothing outside $[p_n,q_n]$. So for every $x_0$ and $n$
$$
nL_{[p_n,q_n]}(H_n)\le n\sum_{\text{new bins }B}\Bigl\{\int_B(f-\bar f_B)^2+\frac{\Delta(B)^2}{|B|}\Bigr\}+n\tau_n .
$$
  Divide by $f(x_0)$, that is by $f(x_0^{(n)})$. By (4.2) the left side becomes $(1+o(1))\int_{p_n}^{q_n}(u')^2ds$, and the right side tends to $\sum_\pi[(\Delta W)^2/h+\gamma^2h^3/12]$. So the energies are bounded, and by weak lower semicontinuity $\int_p^q(u_\infty')^2\le V_\gamma(\pi)$.
* *$K$ is null.* Almost surely Brownian motion agrees with **no** absolutely continuous function on a set of positive measure. Indeed the mean fraction of $s\in(0,\theta)$ with $|W(t+s)-W(t)|\le Ms$ is $O(M\sqrt\theta)$. Along $\theta=4^{-i}$ this is summable, so for almost every $t$ the fraction tends to zero for all integers $M$.
  At a density point of the set of agreement where the function is differentiable it would tend to one.

So $(K,u_\infty)$ is a ground state of $W$ for $\gamma$, in the sense of mean-constant.md, section 4.

*Step 5 (identification).* Scaling $W\mapsto\pm|\gamma|^{1/3}W(|\gamma|^{-2/3}\cdot)$, with the sign of $\gamma$, reduces to $\gamma=1$. The exceptional null set of Theorem 3 there pulls back to a null set for $(\gamma,W)$ by Fubini, since $\gamma,W$ are independent. Couple $u_\infty$ and the ground state of Q5 conditionally
independently given $(\gamma,W)$. Both are ground states of the same path, so they agree. Hence $W(0)-u_\infty(0)$ has given $\gamma$ the law of $\pm|\gamma|^{-1/3}X(0)$, for every subsequence. As $\rho_a$ is bounded, continuous and symmetric,
$$
\frac1T\int_{TF(G)}\rho_a(X)dt=P(G)\,\mathbb E_{x_0}\rho_a(-u^\circ(0))\to\int_G\mathbb E\rho_a(|\gamma|^{-1/3}X(0))f\,dx=\lambda_a(G). \qquad\square
$$

The null sets do not depend on the sequence $H_n$. So the convergence is uniform over $\mathcal H_n(\tau_n)$: for each $n$ choose $H_n$ within $1/n$ of the extreme value. The path is fixed, so no measurability is needed.

**Corollary 6.** Almost surely $\displaystyle\sup_{H\in\mathcal H_n(\tau_n)}\bigl|T^{-2}S_G(\bar u)-\kappa I_G(f)\bigr|\to0$.

*Proof.* Let $\delta_h=P(V_h\setminus G)$. $S_G=S_{V_h}-S_{V_h\setminus G}$. By Lemma 4 and $\rho_a\le C/a$,
$$
\limsup_n\sup_H\Bigl|\frac{S_G}{T^2}-\frac1T\int_{TF(G)}\rho_a(X)dt\Bigr|\le C_G\bigl(a^{1/14}+\Omega(\delta_h/P(G))+\delta_h/a\bigr).
$$
($\Omega$ may be taken increasing.) The left side does not depend on $h$. Let $h\to0$ for fixed $a$, use Proposition 5, then let $a\to0$. $\square$

## 5. The rest of the line, almost surely

**Lemma 7.** Assume (T). For every fixed interval $R$, almost surely (the null set depends on $R$, and only countably many $R$ are used)
$$
\limsup_n\ n^{-2/3}\lim_{\tau\downarrow0}\sup_{H\in\mathcal H_n(\tau)}m_R(H)\le C_*I_R(f),
$$
where $m_R$ counts occupied bins with first observation in $R$ and $C_*$ is absolute. Also, for each $q$, $\Pr(m^+>C_{f,q}n^{2/3})\le C_{f,q}n^{-q}$.

*Proof.* Replace $S_k$ by $S_k\cap R$. Fix $k_0,r$ and divide $S_1,\dots,S_{k_0}$ into $r$ equal parts each. The new list still satisfies (T). Call it $(S_k)$ again, with $q_k,V_k,w_k$.
If $nw_k\ge1$ use (1.1) on $S_k$. If $nw_k<1$ bound the bins by $N(S_k)$. For a fixed sample only finitely many $S_k$ contain observations, so all comparisons hold for small $\tau$. Let $Y$ be the sum of all these envelopes.

*Mean.* $nq_k\le nw_k$. So after division by $n^{2/3}$ the root terms and the small pieces contribute at most
$$
C\sum_kw_k^{2/3}(nw_k)^{-1/6}\mathbf 1_{nw_k\ge1}+\sum_kw_k^{2/3}(nw_k)^{1/3}\mathbf 1_{nw_k<1}\longrightarrow0
$$
by dominated convergence. Hence $\limsup_nn^{-2/3}\mathbb EY\le C\sum_k(|S_k|q_kV_k)^{1/3}$.

*Fluctuation.* All envelopes are independent in the Poisson model. Those with $\lambda_J>4$ satisfy $\|Y_J\|_p\le C_p\sqrt{\lambda_J}$ and $\sum\lambda_J\le n$. So their centered sum has $p$-th moment at most $C_pn^{p/2}$ (Rosenthal). The others add up to one Poisson variable of mean at most $n$.
Hence $\Pr(|Y-\mathbb EY|>\eta n^{2/3})\le C_{p,\eta}n^{-p/6}$ in the Poisson model, and at most $C_{p,\eta}n^{1/2-p/6}$ for the sample. This is summable for $p\ge16$. **The centering is the Poisson mean, so tails need no extra moment.**

*Refinement.* Almost surely the upper limit is at most $C\sum_k(|S_k|q_kV_k)^{1/3}$ for all $k_0,r$. The pieces from $k>k_0$ contribute at most $C\sum_{k>k_0}w_k^{2/3}$. For fixed $k\le k_0$ the $r$ parts give $\int_{S_k}(\bar f_rg_r)^{1/3}dx$, with $\bar f_r$ the cell averages of $f$ and $g_r$ the variation divided by the length.
As $r\to\infty$ $\bar f_r\to f$ and $g_r\to|f'|$ almost everywhere, since the singular part of the variation measure has derivative zero. $\int(\bar f_rg_r)^{1/2}\le(q_kV_k)^{1/2}$ gives uniform integrability. So the sum tends to $I_{S_k\cap R}(f)$. Let $r\to\infty$, then $k_0\to\infty$.

The last claim is the fluctuation bound with $R=\mathbb R$ and large $p$. $\square$

*Tolerance.* (1.1) needs $\tau\le\lambda_J/(n^2|J|)$ for cells with $\lambda_J>4$. Such a cell lies in an original $S_k$ with $nw_k\ge nP(S_k)>4$. So $|J|\le|S_k|\le Cn$ under (0.1), and $\lambda_J/(n^2|J|)\ge4/(Cn^3)\ge\eta_nn^{-3}$ for large $n$, with one threshold for all $R,k_0,r$. Where $nw_k<1$ the count bound holds for every $H$.

## 6. Proof of Theorem A

*One sequence of tolerances.* Fix the countable family of all $(G,h)$ used below. With $R=\mathbb R$ added for the case $I(f)=0$, it gives countably many lists $(R,k_0,r)$ for Lemma 7. Enumerate them. For a given sample of size $n$ let $\tau_n>0$ be so small that

* $\tau_n\le n^{-4}$,
* $\tau_n\le\lambda_J/(n^2|J|)$ for all cells with $\lambda_J>4$ of the first $n$ lists, a finite number of conditions,
* the set of all sequences of occupied bin sizes of fits $H\in\mathcal H_n(\tau)$ is the same for all $\tau\le\tau_n$. This is possible, since the sets are finite and decrease with $\tau$.

By the third point the suprema over $\mathcal H_n(\tau_n)$ equal their limits as $\tau\downarrow0$, in Theorem A and in Theorem B. By the second, each list is served by $\tau_n$ for all $n$ from its number on. Under (0.1) take $\tau_n=\eta_nn^{-3}$ instead.
In both cases $n^3\tau_n\to0$, and below $\eta_n$ stands for $n^3\tau_n$.

*Almost sure convergence.* If $I(f)=0$ use Lemma 7. Let $I(f)>0$ and $G$ as in section 2.

*Upper bound.* Fix $h\le h_1$. An occupied bin with first observation in $V_h$ and both ends in the same component of $V_h$ lies in some $[a_i,b_i]$, where $\bar u=u$. It contains an observation with $-\varepsilon\le X_-\le0$ (Q2). That observation lies in $V_h$. At most two bins per component are not of this kind. So
$$
m\le S_{V_h}(\bar u)+C_h+m_{\mathbb R\setminus V_h}=S_G+S_{V_h\setminus G}+C_h+m_{\mathbb R\setminus V_h}.
$$
The witness may lie in $V_h\setminus G$ even if the first observation lies in $G$. That is why the bound uses $V_h$. $\mathbb R\setminus V_h$ is a finite union of intervals. By Corollary 6, Lemma 4 and Lemma 7
$$
\limsup_n\sup_H\frac m{T^2}\le\kappa I_G(f)+C_G\,\Omega(\delta_h/P(G))+C_*I_{\mathbb R\setminus G}(f)\qquad\text{a.s.}
$$
Let $h\to0$ along a sequence.

*Lower bound.* **A bin that meets $G$ has at most one $\beta$-robust crossing, or height above $C_0=4/f_0+2$,** for large $n$. Let $x\in G$ be in the bin and $w$ its length. By Lemma 1 $w\le3h_1$. By (2.1), for every cut of the bin into two parts, the averages of $f$ on them satisfy
$$
\Bigl|(\bar f_{\rm right}-\bar f_{\rm left})-f'(x)\tfrac w2\Bigr|\le2e(3h_1)w\le\tfrac{g_0w}{50},\qquad\text{so}\quad|\bar f_{\rm right}-\bar f_{\rm left}|\ge\tfrac{g_0w}4\ \text{ with the sign of }f'(x). \tag{6.1}
$$
This holds however irregular $f$ is elsewhere in the bin. Section 2 of mean-constant.md uses nothing else about $f$: two robust crossings in a bin of height at most $C_0$ give a split with gain at least $c_G\beta^3n^{-3}$. This exceeds $\eta_nn^{-3}$ for large $n$.
Bins of height $H_0>C_0$ in $[a_i,b_i]$ have $H_0\ge2f$, so they hold $nwH_0\le4nL_{\rm bin}/H_0$ observations each, and $O_G(T)$ in total by Lemma 2.

A robust crossing at an observation in $G$ is not at a knot and lies in a bin that meets $G$. So
$$
m\ge S_G(\bar u)-S^\beta_{V_0}(\bar u)-O_G(T).
$$
By Corollary 6 and Lemma 4, $\liminf_n\inf_Hm/T^2\ge\kappa I_G(f)-C_G\beta$. Let $\beta\to0$.

Finally let $G$ run through a sequence with $I_{\mathbb R\setminus G}(f)\to0$. The constant $C_*$ is absolute, and the $C_G$ have already disappeared.

*$L^p$.* By Lemma 7 with $q>p/3$ and $m^+\le n$, $m^+/n^{2/3}$ is bounded in every $L^p$. So almost sure convergence implies convergence in $L^p$. With the tolerance $\eta_nn^{-3}$ the same envelope applies. $\blacksquare$

The positivity $\kappa>0$ gives the order: $n^{2/3}$ exactly when $f|f'|>0$ on a set of positive measure. (Where $f=0$ and $f$ is differentiable, $f'=0$.)

## 7. Proof of Theorem B

Fix $G$ and $h\le h_1$, $V=V_h$, $E=V\setminus G$. Time $y=T^2t=nF(x)$, $W=N(y)-y$, $u$ in this scale is $T\bar u$, $B=y+u$. So $B=nA$ between $a_i$ and $b_i$, $X=N-B$ there, and jumps have size one. Let $b=\lceil(\log n)^8\rceil$, $\delta=1/b$.
Cut the components of $nF(V)$ into blocks of length $b$ (the last one may be shorter).

For a component $V_i$ of $V$ let $\mathcal R_i(H)$ be the set of counts at knots in $V_i$, $y_c$ the leftmost knot in $V_i$ with count $c$, and $\mathcal S_J=\{c\in\mathcal R_i:y_c\in J\}$ for a block $J$. As in borel-law.md, sections 5 and 6:

* *Bad* blocks have $\operatorname{osc}_Ju>\delta$. By Lemma 2 there are at most $\Lambda Tb/\delta^2$. *End* blocks contain the first or last knot of $H$ in $V_i$. *Active* blocks are the other blocks with $\mathcal S_J\ne\emptyset$.
* With summable failure every block has at most $Cb$ observations and $\operatorname{osc}_JW\le C\sqrt{b\log n}$. So an active block lies in the tube of radius $r_b=C\sqrt{b\log n}$. By Lemma 4(3) their number is at most $j_n:=C_h+C_GT^2r_b/b=O(T^2(\log n)^{-7/2})$, uniformly in $H$.
* On an active block choose a level $\theta\in\delta\mathbb Z$ with $\sup_J|u-\theta|\le2\delta$, and let $R_{J,\theta}=\{c:c-\theta\in J,\ N(c-\theta)=c\}$.

**Lemma 8.** Almost surely, for large $n$, uniformly in $H\in\mathcal H_n(\tau_n)$, $\tau_n=\eta_nn^{-3}$ as in section 6,
$$
\sum_{J\text{ active}}|\mathcal S_J\triangle R_{J,\theta_J}|\le j_n(2+\Delta_n)+S_E(\bar u),\qquad \Delta_n=C(b\delta+\log n).
$$

*Proof.* Lemma 3 of borel-law.md applies except where it uses forced contact. It leaves at most two counts per block, those with an observation in $\bar V_c$, $V_c=(t_c-3\delta,t_c+3\delta)$, $t_c=c-\theta$ (at most $\Delta_n$ per block by its (6.1)), and the following *failures*:
$c\in R_{J,\theta}$, $\bar V_c\subset J$ has no observation, and $V_c$ contains no knot, although $N\equiv c$ on $V_c$, $B(t_c-3\delta)\le c-\delta$, $B(t_c+3\delta)\ge c+\delta$.

In a failure one bin $\mathcal B$ covers $V_c$. It lies between two knots in $V_i$, since $J$ is not an end block. There is $y^*\in V_c$ with $B(y^*)=c=N(y^*)$, a contact.

*(a) $\mathcal B$ does not meet $G$ for large $n$.* Suppose it does, at $x\in G$. $J$ is not bad, so $B$ rises by between $5\delta$ and $7\delta$ over $V_c$, which has length $6\delta$. So the height $H_0$ satisfies $c_G\le H_0\le C_G$. The counts at the ends of $\mathcal B$ are integers below and above $c$, so in $x$ the contact is at least $1/(nH_0)$ away from both ends.
Move from it to a point where $z=(B-c)/n=\pm\kappa'n^{-2}$, with the sign of $f'(x)$. The move has $y$-length $O_G(1/n)$, so the point stays in $V_c$ for large $n$, and no observation is passed. With $a',b'$ the two new lengths, $a',b'\ge1/(2nH_0)$. By (6.1) and the split identity the gain is at least
$$
2|z|\frac{g_0w}4-\frac{z^2w}{a'b'}\ge|z|w\Bigl(\frac{g_0}2-4\kappa'H_0^2\Bigr)\ge c_Gn^{-3}
$$
for small $\kappa'=\kappa'_G$, since $w\ge1/(nH_0)$. This exceeds $\eta_nn^{-3}$ for large $n$. Contradiction.

*(b) Contacts in one bin.* Let an occupied bin between two knots in $V_i$ have $q$ contacts in its interior, that is, places without observation where $B=N$. **Then it contains at least $q+1$ observations with $-1\le X_-\le0<X$.**
Indeed $X=N-B$ decreases strictly between observations. So $X$ is negative just after a contact and positive just before one. It is zero at the left end (before an observation there) and tends to zero from above at the right end.
The contacts cut the bin into $q+1$ intervals. On each of them $X$ starts at or below zero and is positive near the end, so some observation in it takes $X$ from $X_-\le0$ to $X>0$. ($q=0$ is the inequality $m\le S$ of Q2.)

*(c) Different failures have different contacts.* $B$ is nondecreasing on $V_i$ and strictly increasing on $\mathcal B$. So the contact $y^*$ of a failure is the only solution of $B=c$ in $V_i$ between the first and last knot. Two failures with different $c$ have different contacts.
If the same $c$ failed in two blocks, possibly with different levels $\theta$, both would have the same $y^*$, which lies in one block only.

By (a) the bins of failures lie in $V\setminus G=E$. By (b) and (c) there are at most $S_E(\bar u)$ failures. $\square$

*Conclusion.* Let $D_k^V,m^V$ count the bins with both ends in one component of $V$. Exactly as for (7.2) of borel-law.md, from its deterministic inequality (3.3), and from (6.1) and (7.1), which hold with summable failure for all blocks, levels and $k\le n$ at once,
$$
\sup_{k\le n}|D^V_k-p_km^V|\le C\Bigl\{\frac{\Lambda Tb^2}{\delta^2}+C_hb+j_n(1+\Delta_n)+\sqrt{j_n\log n\,(m^V+C_h+j_n(1+\Delta_n)+S_E(\bar u))}+S_E(\bar u)\Bigr\}.
$$
End blocks are in the term $C_hb$. By Theorem A $m^V=O(T^2)$ almost surely. With the choice of $b,\delta$ all terms except the last are $o(T^2)$: they are $T(\log n)^{32}$, $T^2(\log n)^{-5/2}$ and $T^2(\log n)^{-5/4}$. The number of other bins is $m-m^V\le m_{\mathbb R\setminus V}+C_h$. By Lemma 4(2), Lemma 7 and Theorem A
$$
\limsup_n\sup_H\sup_k\Bigl|\frac{D_k}m-p_k\Bigr|\le\frac{C\,C_G\,\Omega(\delta_h/P(G))+C\,I_{\mathbb R\setminus G}(f)}{\kappa I(f)}\qquad\text{a.s.}
$$
Let $h\to0$, then $I_{\mathbb R\setminus G}(f)\to0$. ($k>n$ is trivial.) Total variation follows by (7.3) there. $\blacksquare$

**Consecutive bins.** Under the same conditions the share of each pattern $(k_1,\dots,k_q)$ among $q$ consecutive occupied bins tends to $p_{k_1}\cdots p_{k_q}$, almost surely.

*Proof.* Replace $d_k$ by the number of occurrences of the pattern. Four things change, as in borel-law.md, section 8.2.

* *(3.3):* inserting or removing one count changes the number of occurrences by at most $2q+1$. So Lemma 8 costs $(2q+1)\{j_n(2+\Delta_n)+S_E(\bar u)\}$.
* *(7.1):* use Hoeffding within each residue class of $j$ modulo $q$, where the patterns starting at $\xi_j$ are independent. The union bound over prefixes, blocks and levels is the same.
* *Junctions* between blocks cost at most $q$ occurrences each, in total $q\,(j_n+C_h)$ plus the bad blocks as before.
* *Bins not counted in $m^V$* number at most $m_{\mathbb R\setminus V}+C_h$. Each belongs to at most $q$ occurrences. By Lemma 7 this costs $q\,(C_*I_{\mathbb R\setminus G}(f)+o(1))T^2$.

The limits $n\to\infty$, $h\to0$, $I_{\mathbb R\setminus G}(f)\to0$ are the same. $\square$

## 8. Second proof of the exceptional-set estimate, with a rate

This is independent of Q6. It was refereed by [B](../reviews/limit-referee-b.md), who rederived it. $N$ has rate $\varepsilon^{-2}$ on $[0,1]$, $Z=\varepsilon N-t/\varepsilon$, $e(u)=\int(u')^2$.

**Proposition 9.** For Borel $D\subset[0,1]$ with $|D|\le\delta$, $\varepsilon^2\le\delta\le1$,
$$
B_\varepsilon(D)=\sup_{e(u)\le1}\varepsilon\int_D\mathbf 1_{\{|Z_--u|\le\varepsilon\}}dN\le R_D\,\delta^{1/13},\qquad \mathbb ER_D^p\le C_p,
$$
with $C_p$ independent of $\varepsilon,\delta,D$. So $\Omega(\delta)=C\delta^{1/13}$ is allowed in Lemma 4(2). (Use $\max(|D_J|,\varepsilon_J^2)$ on each cell and Jensen.)

*Idea.* The expected time a Brownian path spends near a point during $D$ is a function $\psi(t,x)$ of its present place. It is $O(\sqrt\delta)$ and has slope $O(\min(1,\delta/x^2))$. Itô's formula turns the time in the tube into $\psi$, an energy term and a martingale.

*Reduction.* $D$ lies in an open $O$ with $|O|\le2\delta$, and $\mathbf 1_O$ is an increasing limit of continuous $q\in[0,1]$. A bound for each $q$ with uniform moments passes to the limit by monotone convergence and Fatou. So let $q$ be continuous, $0\le q\le1$, $\int q\le2\delta$.
If $|u(0)|>\|Z\|_\infty+3$ the tube of radius $2\varepsilon$ is empty. So let $|u(0)|\le\|Z\|_\infty+3$.

*Potential.* Let $B_4$ be the centered cubic B-spline (support $[-2,2]$, class $C^2$), $k_0=6B_4\ge\mathbf 1_{[-1,1]}$, $k=\varepsilon^{-1}k_0(\cdot/\varepsilon)$, $Z_r=\varepsilon\operatorname{Poi}(r/\varepsilon^2)-r/\varepsilon$, and
$$
G_r(x)=\mathbb Ek(x+Z_r),\qquad \psi(t,x)=\int_t^1q(s)\,G_{s-t}(x)\,ds .
$$
Then $\psi_t+\varepsilon^{-2}[\psi(t,x+\varepsilon)-\psi(t,x)-\varepsilon\psi_x]=-qk$ and $\psi(1,\cdot)=0$. With $g_1(t,x)=\varepsilon^{-1}[\psi(t,x+\varepsilon)-\psi(t,x)]$ and $X=Z-u$, adding jumps and drift gives the pathwise identity
$$
\int_0^1q\,k(X)\,dt=\psi(0,X_0)+\int g_1(t,X_-)\,dZ-\int\psi_x(t,X)u'\,dt .
$$
Since $\varepsilon\,dN=dZ+\varepsilon^{-1}dt$,
$$
\varepsilon\int q\,\mathbf 1_{\{|X_-|\le\varepsilon\}}dN\le\varepsilon\int q\,k_0(X_-/\varepsilon)\,dN=\psi(0,X_0)-\int\psi_x(t,X)u'dt+\int g(t,X_-)\,dZ,\quad g=g_1+q\,k_0(\cdot/\varepsilon). \tag{8.1}
$$

*Bounds.* Uniformly in $t$ and $q$,
$$
0\le\psi\le C\sqrt\delta,\qquad |\psi_x|+|g|\le C\min(1,\delta/x^2),\qquad |g_x|\le\frac C{\varepsilon+|x|}. \tag{8.2}
$$
Let $\mu=r/\varepsilon^2$, $\pi$ the Poisson($\mu$) weights. $B_4'=B_3(\cdot+\frac12)-B_3(\cdot-\frac12)$, so $G_r,G_r'$ and $\varepsilon^{-1}[G_r'(x+\varepsilon)-G_r'(x)]$ are at most $C\varepsilon^{-1},C\varepsilon^{-2},C\varepsilon^{-3}$ times the size of $\pi$, its first and its second differences at integers $m$ with $|m-\mu+x/\varepsilon|\le4$. Exactly,
$$
\pi(m-1)-\pi(m)=\pi(m)\frac{m-\mu}\mu,\qquad [\pi(m-2)-\pi(m-1)]-[\pi(m-1)-\pi(m)]=\pi(m)\frac{(m-\mu)^2-m}{\mu^2}.
$$
For $\mu\ge1$, $\pi(m)\le C\mu^{-1/2}(1+|m-\mu|/\sqrt\mu)^{-12}$. So for $r\ge\varepsilon^2$, with $\chi=(1+|x|/\sqrt r)^{-8}$,
$$
G_r\le Cr^{-1/2}\chi,\qquad|G_r'|\le C(|x|+\varepsilon)r^{-3/2}\chi,\qquad \varepsilon^{-1}|G_r'(x+\varepsilon)-G_r'(x)|\le Cr^{-3/2}\chi .
$$
For $r<\varepsilon^2$ the three quantities are at most $C\varepsilon^{-1},C\varepsilon^{-2},C\varepsilon^{-3}$ times $(1+|x|/\varepsilon)^{-8}$. Now integrate in $r$. The first bound of (8.2) uses $\int q\min(r^{-1/2},\varepsilon^{-1})\le C\sqrt\delta$. The second uses $\int_{\varepsilon^2}^\infty(|x|+\varepsilon)r^{-3/2}\chi\,dr\le C$ and
$\sup_r|G_r'|\le C/x^2$ for $|x|\ge\varepsilon$, together with $\delta\ge\varepsilon^2$. The third uses $\int_{\varepsilon^2}^\infty r^{-3/2}\chi\,dr\le C/(\varepsilon+|x|)$. The factor $|x|+\varepsilon$ in $G_r'$ matters: without it the second integral has a logarithm.

*First two terms of (8.1).* $\psi\le C\sqrt\delta$. By the tube lemma at widths $2^i\sqrt\delta\ge\varepsilon$, $\int\psi_x(t,X)^2dt\le C\sum_i2^{-4i}Q\,2^i\sqrt\delta$. So the energy term is at most $C(Q\sqrt\delta)^{1/2}$.

*Martingale term.* Let $v_j$ be the draft's step functions, $\|u-v_j\|_\infty\le a_j=2^{-j}$, with at most $Cw/a_j^2$ cells of each length $w\in[a_j^2/32,a_j]$. Start at $a_{j_0}\asymp\sqrt\delta$ and stop at $a_j\le\varepsilon^3$. Put $c_j=\max(a_j,\varepsilon)$. Split $g(t,Z_--v_j)-g(t,Z_--v_{j-1})$ over the shells
$|Z_--v_j|\asymp2^ic_j=:\varrho$, $i\ge0$, with the last shell reaching to infinity at $\varrho\asymp1$. On shell $i$ it is by (8.2) at most $\sigma=C2^{-i}a_j/c_j$. As in Lemma 1 of mean-constant.md:

* its squared integral is at most $C\sigma^2Q\varrho$,
* active cells lie in the tube of radius $R(1+j)(\varrho+\sqrt w)$ and number at most $k\le QR(1+j)^2(\varrho^{1/2}/a_j+a_j^{-2/3})$, by the two geometric means there,
* lists of $k$ cells with their two values have log-cardinality at most $Rk(1+j)$. For each fixed list the integrand is predictable.

Bernstein with a union bound over lists, shells and variance levels gives at most
$$
R(1+j)^C\bigl\{(\sigma^2\varrho\,(\varrho^{1/2}/a_j+a_j^{-2/3}))^{1/2}+\sigma\varepsilon(\varrho^{1/2}/a_j+a_j^{-2/3})\bigr\}\le R(1+j)^C2^{-i/4}\bigl(a_j^{1/6}+\varepsilon^{1/2}\mathbf 1_{a_j<\varepsilon}\bigr).
$$
Check, for $a_j\ge\varepsilon$: $\sigma^2\varrho=2^{-i}a_j$, and the two products are $2^{-i/2}a_j^{1/2}$ and $2^{-i}a_j^{1/3}$. For $a_j<\varepsilon$: $\sigma^2\varrho=2^{-i}a_j^2/\varepsilon$, and they are at most $a_j^{1/2}$ and $a_j^{1/3}$. Summing over $i$ and $j$ gives at most $R\delta^{1/13}$, as only $O(\log1/\varepsilon)$ levels have $a_j<\varepsilon$ and $\varepsilon\le\sqrt\delta$.
The first sum, at $v_{j_0}$, has $|g|\le C2^{-2i}$ on the shell $2^i\sqrt\delta$ and is bounded in the same way by $R\delta^{1/13}$. Replacing the last $v_j$ by $u$ costs at most $C\varepsilon^{-1}\varepsilon^3(\varepsilon N(1)+\varepsilon^{-1})\le R\varepsilon$. $\square$

*Numerical check of (8.1) and (8.2)* (throwaway program). For $\varepsilon$ from 0.2 to 0.02, $\delta$ from 0.16 to 0.01 and $D$ made of 1, 5 or 20 intervals, the three suprema in (8.2), scaled by the right sides, stay below 4.7 ($\psi$), 5.7 ($\psi_x$) and 9.8 ($g_{1,x}$). They grow slowly over this range and seem to level off.
On four random paths the two sides of the identity agree within $1.3\cdot10^{-3}$.

## 9. Attacks tried

| Question | Answer |
|---|---|
| Does the local limit need more than differentiability at the point? | No. Only (4.2), which is (2.1) at $x_0$ on a window of length $O(1/T)$. Regularity of $f$ near $x_0$ is not used. |
| Are bins through $G$ controlled if $f$ is wild nearby? | Yes. (6.1) holds for every cut of a bin with **one** point in $G$, because the two averages see only $\sup_{\rm bin}\lvert f-\text{affine}\rvert=o(w)$. The crossing itself need not lie in $G$. |
| Tube jumps on $G$ or on an interval cover? | The comparison with fixed width holds on finite unions of intervals only. The difference $V_h\setminus G$ is **not** a finite union, so the $\delta^{1/4}$ bound of mean-constant.md does not apply to it. This is where Q6 (or section 8) is essential. |
| Could the upper bound avoid Q6? | Yes, by $m\le S_{V_h}+\dots$ and $\delta_h/a\to0$. The lower bound cannot, at least not here: for $f=c+\int\mathbf 1_G$ with a fat Cantor set $G$, crossings in the gaps gain nothing. |
| Theorem B with one good point per bin? | Forced contact holds in bins that meet $G$. In the others it can fail, but each failure costs its own tube jump in $V_h\setminus G$. |
| Constants blowing up with $G$? | $C_G$ is always multiplied by something that tends to zero for fixed $G$. Only $C_*$ survives to the last limit. |
| Order of limits | $n\to\infty$. Then $h\to0$ at fixed $a$, then $a\to0$ (Corollary 6). Then $\beta\to0$ or $h\to0$, last $G$. In Lemma 3 the sum over $j$ is dominated by $2^{-j/4}$. |
| Null sets | They depend on $G,h,R$. Only countably many $G,h,a,\beta$, test functions and subdivisions occur. No null set depends on the fits. |
| Several signs of $f'$ in $G$ | Harmless. The sign is taken at the point $x$ in the bin. A short bin cannot contain two points of $G$ with opposite signs. |
| Data-dependent tolerance | Allowed. Lemmas 1 to 4 and Proposition 5 use $n\tau_n\to0$, the splits use $o(n^{-3})$, Lemma 7 its own bound. |
| $f\notin L^2$, unbounded bins | All comparisons are inside $V_0$ or inside one $S_k$, where $f$ is bounded. An unbounded bin is empty, and (2) of general-densities.md covers it in Lemma 1. |

## 10. Where (T) is used, and what stays open

(T) enters in two places. Lemma 7 needs $\sum w_k^{2/3}<\infty$, for the tails and for everything outside $G$. Sections 2 to 4 need only that $f$ has bounded variation near $G$. In particular **almost sure convergence needs no more than convergence in $L^1$**, also for heavy tails.

Two consequences of the proof:

* *Without (T).* If $f$ is locally of bounded variation on an open set carrying $I(f)\le\infty$, the lower half gives $\liminf m^-/n^{2/3}\ge\kappa I(f)$ almost surely, also when $I(f)=\infty$.
* *Upper half with a larger tolerance.* The bound $\limsup m/n^{2/3}\le\kappa I(f)$ uses $n\tau_n\to0$ and Lemma 7 only. For bounded support $\tau_n\le c_fn^{-2}$ is enough.

Open:

* The exact condition. The weaker condition $\sup_n\mathbb E\,m^+/n^{2/3}<\infty$ is not enough by [tail-criterion.md](tail-criterion.md), which also gives the exact condition for unimodal $f$. For general $f$ it is open.
* Uniform grids, and fits with only asymptotically optimal risk.
* A rate. Proposition 9 has one, Proposition 5 has none.

**Changed after the first referee reports, and reread since:** the new arguments or longer additions are the choice of one sequence $\tau_n$ (section 6), Lemma 8(b) and (c), and the proof for consecutive bins (section 7).
The rest is wording: (0.1), table and origin of (1.1) (section 1), (2.1), the bounds on $n_j$ and the last generation (section 3), the place $x_0$ in the representation (section 4), Poisson against sample probabilities (Lemma 7).
