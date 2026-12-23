# Uniformly sharp on Hölder classes, on no Lipschitz class and on no ball

**Status.** Paper proofs, except where Lean is mentioned.

* *Read twice.* Theorems 1 to 5 and section 6 were [refereed](../reviews/uniformity-referee.md). A [second reader](../reviews/uniformity-second.md) checked sections 1 and 2: Lemmas 1 to 3, Proposition B, Theorems A, 1, 2 and 2'. Both found the statements correct. All repairs are made here.
* *New since the second reading.* The full range of $\eta$ in Theorem A.2. For $L\le2$ it comes from the second report, and I checked it when I wrote it down. A third reader has checked Lemma 0, the case $L>2$ by scaling, the factor $1-\eta/\eta_{\max}(L)$ with an absolute $c_*$, and the bound for $\sup f$ on $[0,\Theta]$. **No second person has read** the remark at the end of section 3.
* *Lean.* The first half of Theorem A and Theorem 5 for compact sets are verified ([Uniform](../lean/Uniform.lean): `uniform_holder`, `uniform_compact`, `uniform_rule`). The second half is verified with an absolute constant for some $\eta>0$ that depends on $L$, not for the full range of $\eta$ ([NoUniform](../lean/NoUniform.lean): `no_uniform_lipschitz`). The Lean proof is simpler than the one below and does not check Lemmas 1 to 3. Theorem 1 is verified, also for uniform $f_0$ (`no_uniform_ball` in [BallMain](../lean/NoUniform/BallMain.lean)), by a proof that differs from the one below. The rest is not in Lean.

This settles both parts of Conjecture E in [next-plan.md](next-plan.md), with weaker hypotheses than stated there.

| Claim | Status |
|---|---|
| One rule is uniformly sharp on every class $C^{1,\alpha}(L,\eta)$, $\alpha,\eta>0$ | Proved (Theorem A.1), read twice, and in Lean. A special case of Theorem 5.3 |
| No histogram rule is uniformly sharp on $\mathrm{Lip}(L,\eta)$, as soon as the class has more than its two extreme members. The excess is at least an absolute constant if $\eta$ is at most half its largest value | Proved (Theorem A.2). Read twice for $\eta\le\frac1{16}\min(L,1)$. **The full range has no second reader for $L>2$** |
| No histogram rule is uniformly sharp on a ball in $H^1$ | Proved and refereed (Theorem 1), and in Lean. $f_0$ need not be positive |
| Lower bounds for the excess on a ball of radius $\delta$: order $\delta^2$ always, $\delta^{10/9}$ if $f_0$ is $C^2$ with a mode inside $(0,1)$, $\delta^{2/3}$ if $f_0'=0$ and $f_0>0$ on a set of positive measure | $\delta^2$, and $\delta^{2/3}$ for a flat interval: proved and refereed (Theorems 1 and 2). The rest is Theorem 2', proved and read by a second person |
| Upper bound for the excess on small balls: order $\delta^{1/3}$ | Proved and refereed (Theorem 3). The exact order is open |
| The same lower bounds for step functions with any heights | False for small $\delta$ (Theorem 3) |
| Uniform on compact sets, for the cross-validated spline | Proved and refereed (Theorem 5). No uniform version of `oracle_tendsto` is needed |
| "Uniform if and only if relatively compact" | Compactness is sufficient. It is not necessary, not even for the cross-validated spline (section 6) |
| "Uniform if $f'^2$ is uniformly integrable" | False (section 6) |

## 1. The headline

$X_1,\dots,X_n$ are independent with density $f\in H^1[0,1]$. A histogram has a finite partition of $[0,1]$ with real knots, and its heights are the empirical ones. A **rule** $\hat H$ picks the partition from the sample. It may know $n$ and the class of densities, and in section 2 also $f_0$ and $\delta$. $L_*(f)$ is the least value of $\|H-f\|_2^2$ over all histograms at the same sample. So the ratio $\mathbb E\|\hat H-f\|_2^2/\mathbb EL_*(f)$ is at least one. The uniform density has $L_*=0$. It is left out of every supremum of ratios below. A rule is **uniformly sharp** on a set $\mathcal F$ of densities if the supremum of the ratio over $\mathcal F$ tends to one.

For $L,\eta>0$ and $0<\alpha\le1$ let

* $C^{1,\alpha}(L,\eta)$ be the set of densities with $\|f\|_\infty+\|f'\|_\infty+\sup_{x\ne y}\frac{|f'(x)-f'(y)|}{|x-y|^\alpha}\le L$ and $\sup f\ge1+\eta$,
* $\mathrm{Lip}(L,\eta)$ be the set of densities with $|f(x)-f(y)|\le L|x-y|$ and $\sup f\ge1+\eta$.

For $L>0$ let
$$
\eta_{\max}(L)=\begin{cases}L/2,&L\le2,\\ \sqrt{2L}-1,&L\ge2.\end{cases}
$$

**Lemma 0 (the range of $\eta$).** *$\mathrm{Lip}(L,\eta)$ is infinite for $0<\eta<\eta_{\max}(L)$ and empty for $\eta>\eta_{\max}(L)$. For $\eta=\eta_{\max}(L)$ it consists of two densities, $T(x)=(1+\eta_{\max}-Lx)_+$ and its reflection $T(1-x)$.*

*Proof.* Let $f$ be a density with Lipschitz constant $L$ and $f(x_0)=\sup f=S$. Then $f(x)\ge(S-L|x-x_0|)_+$. Let $V(y)=\int_0^y(S-Lv)_+dv$. So $1\ge V(x_0)+V(1-x_0)$. $V$ is concave with $V(0)=0$, and strictly concave until it is constant. So the right side is at least $V(1)$, with equality only for $x_0\in\{0,1\}$. $V(1)$ is $S-\frac L2$ if $S\ge L$ and $\frac{S^2}{2L}$ if $S\le L$. Hence $V(1)\le1$ means $S\le1+\eta_{\max}(L)$. If $S=1+\eta_{\max}(L)$, then $x_0$ is an end point and $f=(S-L|x-x_0|)_+$. For smaller $\eta$ the class is infinite by the construction below. $\square$

**Theorem A.**

1. *The histogram fitted to the cross-validated spline is uniformly sharp on $C^{1,\alpha}(L,\eta)$ for all $\alpha,L,\eta>0$, $\alpha\le1$. The rule does not depend on $\alpha$, $L$ or $\eta$.*
2. *There is an absolute constant $c_*>0$ such that for all $L>0$ and $0<\eta<\eta_{\max}(L)$ there is $n_0(L,\eta)$ with*
$$
\sup_{f\in\mathrm{Lip}(L,\eta)}\frac{\mathbb E\|\hat H-f\|_2^2}{\mathbb EL_*(f)}\ \ge\ 1+c_*\Bigl(1-\frac\eta{\eta_{\max}(L)}\Bigr)\qquad\text{for all }n\ge n_0(L,\eta)\text{ and every histogram rule }\hat H.
$$

So no histogram rule is uniformly sharp on $\mathrm{Lip}(L,\eta)$ as soon as the class has more than its two extreme members. If $\eta=\eta_{\max}(L)$, the class is finite and the rule of part 1 is uniformly sharp on it by Theorem 5.3.

*The constant.* For $\eta\le\frac12\eta_{\max}(L)$ the excess is at least the absolute constant $\frac{c_*}2$, for every $L$. The bound tends to zero only as $\eta\to\eta_{\max}(L)$, where the class shrinks to the two extreme densities. It has to tend to zero there (remark at the end of section 3).

So uniformity holds with any modulus of Hölder type for $f'$ and is lost when $f'$ is only bounded. The class in part 2 is fixed. Only the bad density in it depends on $n$. By Theorem 5.4 the ratio for the rule of part 1 stays bounded on $\mathrm{Lip}(L,\eta)$.

*Proof of 1.* Let $f_k\in C^{1,\alpha}(L,\eta)$. By the Arzelà–Ascoli theorem a subsequence converges in $C^1[0,1]$ to some $f$. Then it also converges in $H^1[0,1]$. The limit is nonnegative with integral one, its norm is at most $L$, and $\sup f=\lim\sup f_k\ge1+\eta$. So $f$ is in the class, and the class is compact in $H^1$. The uniform density has supremum one, so it is not in the class, which is its own closure. Theorem 5.3 applies. $\square$

The same proof works for the densities with $\|f\|_{H^s}\le L$ and $\sup f\ge1+\eta$, for every $s>1$. This set is relatively compact in $H^1$. The supremum is continuous on $H^1$, so the closure still has $\sup f\ge1+\eta$.

*Proof of 2.* It uses Proposition B in section 2. The base is an extreme density whose top is made flatter on a piece of length $\tau$. The bumps live there.

*Scaling.* Let $\Theta=1$, $s=L$ if $L\le2$, and $\Theta=\sqrt{L/2}$, $s=2$ if $L>2$. So $\Theta\ge1$, $s\le2$ and $L=\Theta^2s$. The map $f(x)=\Theta\,g(\Theta x)$ is a bijection between the densities on $[0,1]$ and those on $[0,\Theta]$. It multiplies slopes by $\Theta^2$ and heights by $\Theta$. Scaling of the sample and the knots carries histograms with empirical heights to such histograms and multiplies $\|H-f\|_2^2$ by $\Theta$. So rules correspond to rules, and the ratio does not change. It is enough to find densities $g_\sigma$ on $[0,\Theta]$ with $|g_\sigma'|\le s$ and $\sup g_\sigma\ge(1+\eta)/\Theta$.

*The base.* Let $\lambda=\frac s{161}$ and
$$
\tau=1-\sqrt{2\eta/L}\ \text{ if }L\le2,\qquad\tau=\min\Bigl\{\frac12,\ 1-\frac{1+\eta}{\sqrt{2L}}\Bigr\}\ \text{ if }L>2 .
$$
Then $0<\tau<1$. Let $g_1$ start at $g_1(0)=h$, have slope $-\lambda$ on $[0,\tau]$ and slope $-s$ after $\tau$, until it reaches zero or the end $\Theta$, and be zero after that. Choose $h$ such that $\int_0^\Theta g_1=1$. Put $t=g_1(\tau)=h-\lambda\tau$.

* *$L\le2$.* If $g_1$ does not reach zero before $1$, the integral is one for $h=1+\frac L2(1-\tau)^2+\lambda\tau-\frac{\lambda\tau^2}2$. Then $g_1(1)=1-\frac L2+\frac{(L-\lambda)\tau^2}2\ge0$, so this is the right case. $\frac L2(1-\tau)^2=\eta$ gives $h\ge1+\eta$. Also $t=h-\lambda\tau\ge1-\frac{\lambda\tau^2}2\ge\frac12$. The support has length at most one.
* *$L>2$.* On $[0,\infty)$ the integral would be at least one, so $\tau t+\frac{\lambda\tau^2}2+\frac{t^2}4\ge1$. For $t<2-2\tau$ the left side is less than $2\tau(1-\tau)+\frac{\lambda\tau^2}2+(1-\tau)^2=1-\tau^2(1-\frac\lambda2)<1$. So $h\ge t\ge2-2\tau\ge1$, and $2-2\tau\ge\frac{2(1+\eta)}{\sqrt{2L}}=\frac{1+\eta}\Theta$. Moreover $h\le2$: otherwise $g_1(y)\ge h-2y$ would have integral more than one over $[0,1]\subset[0,\Theta]$. So the support has length at most $\tau+\frac t2\le\frac32$.

In both cases $\sup g_1=h\ge(1+\eta)/\Theta$, $g_1\ge\frac12$ on $[0,\tau]$ and $\int g_1'^2\le\frac32s^2$.

*The size of $\tau$.* Let $q=\eta/\eta_{\max}(L)$. If $L\le2$, then $\tau=1-\sqrt q\ge\frac{1-q}2$. If $L>2$, then $1-\frac{1+\eta}{\sqrt{2L}}=\frac{\eta_{\max}-\eta}{1+\eta_{\max}}\ge\frac{1-q}2$, because $\eta_{\max}\ge1$. So $\tau\ge\frac{1-q}2$ in all cases.

*The bumps.* Use Proposition B on $[0,\Theta]$ with $f_1=g_1$, slope unit $\beta=\lambda$, $\omega_0=\Omega=1$, $\mathrm{lo}=\frac12$, $\Gamma=6$, $\rho=\frac\tau4$ and $K=[\frac\tau4,\frac{3\tau}4]$. On $[0,\tau]$ $g_1$ is linear with slope $-\lambda$. So (3) holds with no remainder. Here $A_0=80$. The constants $R$, $p$, $c_1$ of the proposition are now absolute numbers, and so is $D=4R+8$. The unit of length is $\ell=\lambda^{-2/3}n^{-1/3}$. Since $|K|=\frac\tau2$, there are at least $M\ge\frac\tau{4D\ell}-1\ge\frac\tau{8D\ell}$ admissible points for large $n$.

*The family is in the class.* Call the densities of the proposition $g_\sigma$. The bumps have slopes at most $2A_0\lambda=160\lambda$, do not overlap and lie in $(0,\tau)$ for large $n$. So $|g_\sigma'|\le161\lambda=s$ on $[0,\tau]$, and $g_\sigma=g_1$ elsewhere, for every $n$ and $\sigma$. The value $g_\sigma(0)=h$ is not changed. So $\sup g_\sigma\ge(1+\eta)/\Theta$. Also $\int g_\sigma'^2\le\frac32s^2\le6=\Gamma$. After scaling back, all $f_\sigma$ are in $\mathrm{Lip}(L,\eta)$.

*The count.* By Proposition B the mean over $\sigma$ of $\mathbb E_\sigma[\|\hat H-g_\sigma\|^2-L_*(g_\sigma)]$ is at least
$$
\frac{c_1M}n\ge\frac{c_1\tau}{8D}\,\frac{\lambda^{2/3}n^{1/3}}n=c\,\tau\,s^{2/3}n^{-2/3}
$$
with an absolute $c>0$. For the oracle use equal cells of width between $\frac b2$ and $b=s^{-2/3}n^{-1/3}$ on the support of $g_1$, and one empty bin on the rest, which costs nothing. This gives
$$
\mathbb E_\sigma L_*(g_\sigma)\le b^2\int g_\sigma'^2+\frac2{nb}\le4s^{2/3}n^{-2/3}.
$$
A maximum of quotients is at least the quotient of the means. So the supremum is at least $1+\frac c4\tau\ge1+\frac c8(1-q)$, and $c_*=\frac c8$ works. $\square$

*Remark.* If $f\in\mathrm{Lip}(L,\eta)$ then $f=1$ somewhere, so $\|f-1\|_{H^1}\le\sqrt2\,L$. Take $\eta=\frac L4$ and small $L$. So on every ball around the uniform density, without its centre, the excess of every rule is at least $\frac{c_*}2$, however small the ball is. The size of $n$ from which this holds depends on the radius.

## 2. The theorems on balls

**Theorem 1.** Let $f_0\in H^1[0,1]$ be any density that is not uniform. There is $c_0=c_0(f_0)>0$ such that for all $\delta>0$ and every sequence of histogram rules
$$
\liminf_{n\to\infty}\ \sup_{\|f-f_0\|_{H^1}\le\delta}\frac{\mathbb E\|\hat H-f\|_2^2}{\mathbb EL_*(f)}\ \ge\ 1+c_0\min(\delta^2,1).
$$
The supremum can be restricted to a finite set of densities that depends on $n$, $f_0$ and $\delta$. In it all $|f'-f_0'|$ are bounded by a constant that depends on $f_0$ only. This set does not contain the uniform density for large $n$.

**Corollary.** No histogram rule is uniformly sharp on a set with an interior point in $H^1$ (relative to the densities). This includes balls around the uniform density without their centre.

The order $\delta^2$ can be improved if $f_0$ has small slopes. For $\mathrm{lo}>0$ let
$$
m(\lambda)=\bigl|\{x:\ f_0(x)\ge\mathrm{lo},\ |f_0'(x)|\le\lambda\}\bigr| .
$$

**Theorem 2'.** Let $f_0$ be as in Theorem 1 and $\mathrm{lo}>0$. There are $c,\lambda_*\in(0,1]$ depending on $f_0$ and $\mathrm{lo}$ only such that for $0<\delta\le1$ the term $c_0\min(\delta^2,1)$ in Theorem 1 can be replaced by
$$
c\,\sup_{0<\lambda\le\lambda_*}\lambda^{2/3}\min\Bigl\{m(\lambda),\ \frac{\delta^2}{\lambda^2}\Bigr\}.
$$

**Theorem 2 (consequences).**

1. If $\{f_0'=0,\ f_0>0\}$ has positive measure, the excess is at least $c\min(\delta^{2/3},1)$. This holds in particular if $f_0$ is constant and positive on some interval.
2. If $f_0(x_0)>0$ and $|f_0'(x)|\le C|x-x_0|$ for almost every $x$ near $x_0$, the excess is at least $c\min(\delta^{10/9},1)$. This holds in particular if $f_0\in C^2[0,1]$ has a mode inside $(0,1)$.

*Proof.* For $\delta>1$ use the ball of radius one. Let $\delta\le1$.

1. For small $\mathrm{lo}$ the set $\{f_0'=0,f_0\ge\mathrm{lo}\}$ has measure $\mu_0>0$, and $m(\lambda)\ge\mu_0$ for all $\lambda$. Take $\lambda=\lambda_*\delta$. The bound is at least $c\,\lambda_*^{2/3}\mu_0\,\delta^{2/3}$, because $\delta^2/\lambda^2\ge1\ge\mu_0$.
2. Let $\mathrm{lo}=\frac12f_0(x_0)$. Then $m(\lambda)\ge c'\lambda$ for $\lambda\le\lambda_*$. Take $\lambda=\lambda_*\delta^{2/3}$. Then $\delta^2/\lambda^2\ge\delta^{2/3}$ and $m(\lambda)\ge c'\lambda_*\delta^{2/3}$. The bound is of order $\delta^{4/9}\delta^{2/3}=\delta^{10/9}$. A mode of a density has $f_0(x_0)>0$, and $f_0'(x_0)=0$ if it is inside. If $f_0\in C^2$, then $f_0'$ is Lipschitz. $\square$

### Local units

The unit of length depends on the slopes in use. So let $\beta>0$ be fixed, the **slope unit**, and let $\ell$ be the length with
$$
n\beta^2\ell^3=1,\qquad\text{that is}\quad\ell=\beta^{-2/3}n^{-1/3}.
$$
Theorem 1 uses $\beta=1$. Theorems A.2 and 2' use a small slope $\beta=\lambda$. From here to the end of the proof of Proposition B all densities live on $[0,\Theta]$ with a fixed $\Theta\ge1$, and histograms have partitions of $[0,\Theta]$. Only Theorem A.2 with $L>2$ needs $\Theta>1$. Everywhere else $\Theta=1$. Measure lengths near $x$ in units $\ell$ and heights in units $\beta\ell$, relative to $f(x)$. A slope $s$ becomes $s/\beta$. Since $n(\beta\ell)^2\ell=1$, $n\int(H-f)^2dx$ becomes $\int(H-f)^2du$. This **local loss** has unit $1/n$.

For a density $f$ with distribution function $F$ and a point $x$ put
$$
Z(u)=\frac{(P_n-F)[x,x+u\ell)}{\beta\ell^2},
$$
with a minus sign and $[x+u\ell,x)$ for $u<0$. $Z$ has jumps of size $\frac1{n\beta\ell^2}=\beta\ell$. An interval with mass $q$ has an increment of variance $\frac{q(1-q)}{n\beta^2\ell^4}=\frac{q(1-q)}\ell$. This is about $f(x)$ times the local length. On a bin $I$ of local length $a$ the local loss is
$$
\underbrace{\min_c\int_I(f-c)^2}_{\text{bias}}+\underbrace{\frac{(\Delta_IZ)^2}{a}}_{\text{charge}}. \tag{1}
$$

A density on $[0,\Theta]$ with $\int f'^2\le\Gamma$ has $\sup f\le1+2\sqrt\Gamma$. Indeed it is at most one somewhere. With $S=\sup f\ge1$ and $\int f^2\le S$ this gives $S^2\le1+2\int f|f'|\le1+2\sqrt{S\Gamma}\le\sqrt S\,(1+2\sqrt\Gamma)$. *In both lemmas and in Proposition B only $n_0$ depends on $\beta$ and $\Theta$.*

**Lemma 1 (local paths).** Let $\Gamma,\mathrm{lo},R,\varepsilon>0$ and let $h$ be a continuous path on $[-R,R]$ with $h(0)=0$. There are $p>0$, which does not depend on $\beta$, and $n_0$ such that
$$P\bigl(\sup_{|u|\le R}|Z(u)-h(u)|\le\varepsilon\bigr)\ge p$$
for all $n\ge n_0$, all densities $f$ with $\int f'^2\le\Gamma$ and all $x$ with $f(x)\ge\mathrm{lo}$ and $[x-R\ell,x+R\ell]\subset[0,\Theta]$. The same holds for one-sided ranges. If $h$ is absolutely continuous with $\int h'^2<\infty$, one can take $p=\frac12\exp(-\int h'^2/(2\mathrm{lo}))\,\exp(-C_{\Gamma,\varepsilon}R)$ for $R\ge1$.

*Proof.* Let $h$ be absolutely continuous with $\int h'^2<\infty$. Let $W$ be a two-sided Brownian motion, $S=1+2\sqrt\Gamma$ and
$$
p=\tfrac12\exp\Bigl(-\frac{\int h'^2}{2\,\mathrm{lo}}\Bigr)\,P\bigl(\sup_{|u|\le R}\sqrt S\,|W(u)|<\varepsilon\bigr).
$$
The small ball probability is at least $\exp(-C_{\Gamma,\varepsilon}R)$ for $R\ge1$. Suppose that there are $n_k\to\infty$, $f_k$, $x_k$ as in the lemma for which the probability is below this $p$. Pass to a subsequence with $f_k(x_k)\to c\in[\mathrm{lo},S]$. On the window $|f_k-f_k(x_k)|\le\sqrt{\Gamma R\ell}\to0$.

*Finite dimensions.* Let $I_1,\dots,I_r$ be disjoint intervals of the window, on either side of $x_k$, with masses $q_i$. The covariances of the increments of $Z$ are $(q_i\mathbf 1_{i=j}-q_iq_j)/\ell\to c|I_i|\mathbf 1_{i=j}$. The increments are sums of independent centred terms of size at most $C\beta\ell\to0$. So Lindeberg's theorem for triangular arrays gives the increments of $\sqrt c\,W$ in the limit.

*Tightness.* Let $N_1,N_2$ be the counts in two disjoint intervals of masses $q_1,q_2$. Expanding the product over the observations gives
$$
\mathbb E(N_1-nq_1)^2(N_2-nq_2)^2\le3nq_1q_2+3n^2q_1q_2\le6n^2q_1q_2 .
$$
Here $q_i\le S\ell|I_i|$, and $\Delta_iZ=(N_i-nq_i)/(n\beta\ell^2)$ with $n^2\beta^4\ell^6=1$. So $\mathbb E(\Delta_1Z)^2(\Delta_2Z)^2\le6S^2|I_1||I_2|\le6S^2|I_1\cup I_2|^2$ for neighbouring intervals. This is Billingsley's criterion for the process $Z(u)-Z(-R)$ on $[-R,R]$, with right limits at its jumps, which do not change the supremum.

*The limit.* So $Z\to\sqrt cW$ weakly in the Skorokhod space. The limit is continuous. Hence
$$
\liminf_kP(\sup|Z-h|\le\varepsilon)\ge P(\sup|\sqrt cW-h|<\varepsilon)\ge\exp\Bigl(-\frac{\int h'^2}{2c}\Bigr)P(\sup\sqrt c|W|<\varepsilon)\ge2p .
$$
The second step is the Cameron–Martin formula and the symmetry of $W$, that is $\cosh\ge1$. This is a contradiction. For a general continuous $h$ take a smooth $\tilde h$ with $\tilde h(0)=0$ and $\|h-\tilde h\|_\infty\le\frac\varepsilon2$, and use the lemma for $\tilde h$ and $\frac\varepsilon2$. $\square$

**Lemma 2 (growth).** Let $\sup f\le S$. There are $c,C>0$ depending on $S$ only such that for every $A\ge1$ there is $n_0=n_0(A,S,\beta)$ with, for $n\ge n_0$ and every $x$,
$$P\bigl(|Z(u)|>A(1+|u|)^{3/4}\text{ for some }u\text{ with }x+u\ell\in[0,\Theta]\bigr)\le Ce^{-cA^2}.$$

*Proof.* Let $u>0$. The other side is the same.

*Comparison with a Poisson process.* Let first $u\le\frac1{4S\ell}$. The mass $q$ of this window is at most $\frac14$. The law of the points in the window has a density with respect to a Poisson process with intensity $nf$. It depends on the number $k$ of points only and is
$$
\frac{P(\mathrm{Poi}(n(1-q))=n-k)}{P(\mathrm{Poi}(n)=n)}\le\frac{(2en(1-q))^{-1/2}}{(2\pi n)^{-1/2}e^{-1/(12n)}}\le1.09\sqrt{\frac{\pi}{e(1-q)}}<2 .
$$
So it is enough to bound the probability for the Poisson process, also denoted by $Z$.

*Blocks.* Let $B_0=[0,1]$ and $B_i=[2^{i-1},2^i]$ for $i\ge1$, up to $\frac1{4S\ell}$. Put $t_i=\frac A42^{3i/4}$. On $B_i$, $2t_i\le A(1+u)^{3/4}$. The increments of $Z$ are independent, with variance at most $S$ per unit of length. By Chebyshev $P(|Z(2^i)-Z(u)|>t_i)\le S2^i/t_i^2\le16S/A^2$ for $u\le2^i$. If $A^2\ge32S$, this is at most $\frac12$, and Ottaviani's inequality gives $P(\sup_{u\le2^i}|Z|>2t_i)\le2P(|Z(2^i)|>t_i)$. For $A^2<32S$ the lemma is trivial if $C\ge e^{32cS}$.

*Bernstein's inequality.* It gives
$$
P(|Z(2^i)|>t_i)\le2\exp\Bigl(-\frac{t_i^2}{2S2^i+\frac23t_i\beta\ell}\Bigr).
$$
Since $2^i\le\frac1{2S\ell}$, $t_i\beta\ell\le C_SA\beta\ell^{1/4}\le1$ for $n\ge n_0(A,S,\beta)$. So the exponent is at least $\frac{A^2}{32(S+1)}2^{i/2}$. The sum over $i\ge0$ is at most $Ce^{-cA^2}$ for $A\ge1$.

*Far range.* If the event occurs at some $u>\frac1{4S\ell}$, then $\sup|F_n-F|\ge\frac12\beta\ell^2A(4S\ell)^{-3/4}$. The Dvoretzky–Kiefer–Wolfowitz inequality bounds the probability by $2\exp(-cA^2n\beta^2\ell^{5/2})=2\exp(-cA^2\ell^{-1/2})$. $\square$

### The idea

Give a bump two signs $\pm\varphi$. The oracle's local losses for the two signs are $v_+$ and $v_-$. For **every** function $H$,
$$\|H-f_+\|+\|H-f_-\|\ge\|f_+-f_-\|=2\|\varphi\|. \tag{2}$$
So whenever $\sqrt{v_+}+\sqrt{v_-}<2\|\varphi\|$, no $H$ is as good as the oracle for both signs. It is not necessary to study the best partitions. It is enough to find an event of positive probability on which the oracle does well for both signs. Such an event is that the noise is close to the bump $+\varphi$ itself. Let $P\varphi$ be the bin averages of $\varphi$ and let $f_0$ be flat. Then the histogram is $P\varphi$, and
$$
\|P\varphi-\varphi\|^2=\|\varphi\|^2-\|P\varphi\|^2,\qquad \|P\varphi+\varphi\|^2=\|\varphi\|^2+3\|P\varphi\|^2 .
$$
The first is small if the bins follow $\varphi$. The second is $\|\varphi\|^2$ if one bin covers the bump. The sum of the two roots is then less than $2\|\varphi\|$.

This holds for every estimator on this event. Only the next step needs histograms. A bad histogram can be improved near one bump by a change of its knots, and elsewhere it is never better than the oracle. An estimator with free heights can win elsewhere (Theorem 3).

### Proposition B (hidden signs)

*The bump.* Let $0<\omega_0\le\Omega$ and $A_0=80\Omega$. Put
$$
\varphi(u)=A_0(1-|2u-1|)_+-A_0(1-|2u-3|)_+ .
$$
It lives on $[0,2]$, $\int\varphi=0$, $\|\varphi\|_2^2=\frac23A_0^2$, $|\varphi'|\le2A_0$, $\int\varphi'^2=8A_0^2$. Its primitive $\Phi(u)=\int_{-\infty}^u\varphi$ satisfies $0\le\Phi\le A_0/2$ and vanishes outside $[0,2]$.

*The base.* Let $f_1\in H^1[0,\Theta]$ be a density, $\beta>0$, $\rho>0$, and let $K\subset[\rho,\Theta-\rho]$ be a set such that for $x\in K$
$$
f_1(x)\ge\mathrm{lo},\quad\omega_0\le\frac{|f_1'(x)|}\beta\le\Omega,\quad |f_1(y)-f_1(x)-f_1'(x)(y-x)|\le\frac{\omega_0\beta}{32}|y-x|\ \text{ if }|y-x|\le\rho. \tag{3}
$$

*The densities.* Let $x_1<\dots<x_M$ be points of $K$ with distances at least $D\ell$. For $\sigma\in\{-1,1\}^M$ let
$$
f_\sigma(x)=f_1(x)+\beta\ell\sum_{j\le M}\sigma_j\varphi_j(x),\qquad\varphi_j(x)=\varphi((x-x_j)/\ell).
$$
The bumps are disjoint if $D\ge2$, and
$$
\int(f_\sigma'-f_1')^2=8A_0^2\beta^2\ell M,\qquad\|f_\sigma-f_1\|_2^2=\tfrac23A_0^2\beta^2\ell^3M. \tag{4}
$$

**Proposition B.** *Let $\mathrm{lo},\Gamma>0$ and $0<\omega_0\le\Omega$. There are $R\ge1$ and $c_1>0$ that depend on these four numbers only, with the following property. Let $f_1,\beta,\rho,K$ satisfy (3), let $D\ge4R+8$, and let $x_1,\dots,x_M$ be as above with $\int f_\sigma'^2\le\Gamma$ for all $\sigma$. Then for all $n\ge n_0$, where $n_0$ depends on the four numbers, $\beta$, $\rho$ and $\Theta$ only, all $f_\sigma$ are densities, and every histogram rule has*
$$
2^{-M}\sum_\sigma\mathbb E_\sigma\bigl[\|\hat H-f_\sigma\|^2-L_*(f_\sigma)\bigr]\ \ge\ \frac{c_1M}n .
$$
*Here $\mathbb E_\sigma$ is the expectation under $f_\sigma$.*

The rest of this section up to (6) and the likelihood ratio is the proof. $f_1$ is the mean of all $f_\sigma$, so $\int f_1'^2\le\Gamma$. Hence for large $n$, $f_1\ge\frac34\mathrm{lo}$ on all bumps and $f_\sigma\ge\frac12\mathrm{lo}$ there. Elsewhere $f_\sigma=f_1$. So $f_\sigma$ is a density. Zeros of $f_1$ outside the bumps do no harm.

*The event.* Let $Z_j$ be the process $Z$ at $x_j$, centred with the distribution function $F_1$ of $f_1$. Let $\varepsilon=A_0/160$ and let $G_j$ be the event

* (a) $|Z_j(u)-\Phi(u)|\le\varepsilon$ for $-R-1\le u\le R+3$,
* (b) $|Z_j(u)|\le A(1+|u|)^{3/4}$ for all $u$ with $x_j+u\ell\in[0,\Theta]$.

It depends on the sample only, not on $\sigma$. The number $A$ is chosen below together with $R$.

### Lemma 3 (one sample, any partition)

*$R$ and $A=A(R)$ can be chosen, depending on $\mathrm{lo},\Gamma,\omega_0,\Omega$ only, such that the following holds for large $n$. Fix a sample, a partition $\mathcal P$ with histogram $H$ and a $\sigma$. Call $\mathcal P$ **bad for the sign $s$ at $j$** if the local loss satisfies*
$$
\Bigl(n\int_{x_j}^{x_j+2\ell}(H-f_1-s\beta\ell\varphi_j)^2dx\Bigr)^{1/2}\ge N_s+\tfrac1{20}A_0,\qquad
N_\pm=\bigl(\nu_\pm+\tfrac1{20}\bigr)A_0,\quad\nu_+=\sqrt{\tfrac4{15}},\ \nu_-=\sqrt{\tfrac23}.
$$

1. *At every $j$, $\mathcal P$ is bad for at least one of the two signs.*
2. *Let $J$ be the set of $j$ such that $G_j$ holds and $\mathcal P$ is bad for $\sigma_j$ at $j$. Then $n\|H-f_\sigma\|^2-nL_*(f_\sigma)\ge\frac1{20}A_0^2\,|J|$.*

*Proof of 1.* Otherwise (2) gives $2\nu_-A_0=2\|\varphi\|<N_++N_-+\frac1{10}A_0$. Here $\nu_+=0.5164$ and $\nu_-=0.8165$. The left side is more than $1.63A_0$ and the right side is less than $1.54A_0$. This is a contradiction. $\square$

*Proof of 2.* Let $m=\frac14$. For $j\in J$, in local coordinates at $x_j$:

* $a_j$ is the largest knot of $\mathcal P$ in $[-m,0]$. If there is none, $a_j=-\frac m2$. Call it then a *cut*.
* $b_j$ is the smallest knot of $\mathcal P$ in $[2,2+m]$. If there is none, $b_j=2+\frac m2$, also called a cut.

Let $U_j=[a_j,b_j]$. The new partition $\mathcal P^*$ keeps the knots of $\mathcal P$ outside the interiors of the $U_j$ and adds all $a_j,b_j$. If $\sigma_j=+1$ it adds the knot $1$ of window $j$. If $\sigma_j=-1$ it adds no knot inside $U_j$. Some long bins are cut further below. $L_*(f_\sigma)$ is at most the loss of $\mathcal P^*$. I compare the losses on the pieces.

*(i) On $U_j$.* The old local loss is at least the one over $[0,2]$, so it is at least $(N_s+\frac{A_0}{20})^2$ with $s=\sigma_j$. The new one is at most $N_s^2$. To see this write $f_1=f_1(x_j)+\beta\ell\,(\omega u+r(u))$ with the local slope $\omega=f_1'(x_j)/\beta$, $\omega_0\le|\omega|\le\Omega$, and $|r(u)|\le\frac{\omega_0}{32}|u|$. On a new bin $I$ the local height is $\overline{(\omega u+r)}_I+(\Delta_I\Phi+e_I)/|I|$ with $|e_I|\le2\varepsilon$, because $Z_j$ is centred with $F_1$. So $H^*-f_\sigma$ is a sum of three functions.

* The part of $f_1$. The norm of $\omega u+r$ minus its bin means is at most $|\omega|\sqrt{2.5^3/12}+\frac{|\omega|}{32}\cdot2.25\sqrt{2.5}\le1.26\Omega\le2\Omega=\frac{A_0}{40}$.
* The part of the noise error, with norm at most $2\varepsilon\sqrt2\le4\varepsilon=\frac{A_0}{40}$, since the new bins have length at least one.
* The bump. For $s=1$ this is $P\varphi-\varphi$ with bins $[a_j,1]$ and $[1,b_j]$ of length at most $1+m$. Its squared norm is $\frac23A_0^2-\|P\varphi\|^2$ and $\|P\varphi\|^2\ge2\cdot\frac{A_0^2}4/(1+m)=\frac25A_0^2$. This leaves $\frac4{15}A_0^2$. For $s=-1$ there is one bin and $P\varphi=0$, so the norm is $\|\varphi\|=\nu_-A_0$.

So the gain on $U_j$ is at least $\frac{A_0}{10}N_s\ge0.056A_0^2$.

*(ii) Unchanged bins.* A piece outside the $U_j$ with both ends in $\mathcal P$ is a bin of $\mathcal P$. Nothing changes, because $H$ and $H^*$ both have the empirical height there. This is the only step that uses empirical heights in $H$. With free heights $H$ could be better than $H^*$ on such a bin, which is how the estimators of Theorem 3.2 escape.

*(iii) Pieces with a cut.* Every other piece $I$ lies inside one bin of $\mathcal P$, so $H$ is constant on $I$. The old loss on $I$ is at least the bias of $I$. At least one end of $I$ is a cut. Assign $I$ to the window $j$ of one such end. Each window gets at most two pieces. Let $a$ be the length of $I$. There is no knot in the margin, so $a\ge\frac m2=\frac18$.

*Short pieces, $a\le R$.* Keep $I$ as one bin. The other end is a knot of $\mathcal P$, since different windows $U_i,U_j$ have distance more than $R$. Both ends are in the range of (a) and outside $(0,2)$. No other bump meets this range, as $D\ge4R+8$. So $|\Delta_IZ|\le2\varepsilon$, also for the process centred with $f_\sigma$. The new loss exceeds the old one by at most $4\varepsilon^2/\frac18=32\varepsilon^2=\frac{A_0^2}{800}$.

*Long pieces, $a>R$.* I show that $I$ can be cut such that its loss does not increase. The local length of $[0,\Theta]$ is $\frac\Theta\ell$. If $a\le\frac\rho{2\ell}$ let $a'=a$. Otherwise let $a'=\frac\rho{4\ell}$, which is more than $R$ for large $n$. Let $Q\subset I$ be the part of length $a'$ next to the cut at $j$. All points of $Q$ have distance at most $(a'+3)\ell\le\rho$ from $x_j$, so (3) holds on $Q$. Cut $I$ in the middle of $Q$ and, if $a'<a$, at the far end of $Q$. The bias decreases at least by the amount for $Q$, which is $\frac{a'}4(M_1-M_2)^2$, where $M_1,M_2$ are the means of $f_\sigma$ over the two halves of $Q$, in local heights. The linear part of $f_1$ contributes $|\omega|\frac{a'}2\ge\omega_0\frac{a'}2$ to $|M_1-M_2|$. The remainder contributes at most $\frac{\omega_0}{16}(a'+3)\le\frac{\omega_0a'}8$. The bumps have integral zero, and an end of an interval cuts at most one of them. So their integral over a half of $Q$ is at most $A_0$, and they contribute at most $4A_0/a'$. If $R\ge3$ and $R^2\ge32A_0/\omega_0$, then $|M_1-M_2|\ge\frac{\omega_0a'}4$ and
$$\text{decrease of the bias}\ \ge\ \frac{\omega_0^2a'^3}{64}.$$
The charges are with respect to $f_\sigma$. By (b) the increment of the centred process between two points at distance at most $v+3$ from $x_j$ is at most $2A(4+v)^{3/4}+A_0$. If $a'=a$, there are two bins of length $\frac a2$, with total charge at most $C(A+A_0)^2a^{1/2}$. If $a'<a$, there are three bins of length at least $\frac\rho{8\ell}$, with total charge at most $C(A+A_0)^2(\Theta/\ell)^{3/2}\cdot\frac\ell\rho$. The second is less than $\frac{\omega_0^2}{64}\bigl(\frac\rho{4\ell}\bigr)^3$ for large $n$. The first is at most $\omega_0^2a^3/64$ for all $a\ge R$ if
$$
C(A+A_0)^2\le\omega_0^2R^{5/2}/64. \tag{5}
$$

*Sum.* The gain is at least $(0.056-\frac2{800})A_0^2\,|J|\ge\frac1{20}A_0^2\,|J|$. $\square$

*Choice of $R$ and $A$.* Under $f_\sigma$ the process centred with $F_1$ is $Z^\sigma+\Phi_\sigma$, where $Z^\sigma$ is centred correctly. In the range of (a) $\Phi_\sigma=\sigma_j\Phi$, and $|\Phi_\sigma|\le A_0$ everywhere. Apply Lemma 1 to $f_\sigma$ and the path $h=(1-\sigma_j)\Phi$. Here $f_\sigma(x_j)=f_1(x_j)\ge\mathrm{lo}$ and $\int h'^2\le\frac83A_0^2$, which does not depend on $R$. So (a) has probability at least $2p$ with $p=c_3e^{-C_3R}$ for large $n$. The constants depend on $\mathrm{lo},\Gamma,\Omega$ only. By Lemma 2, applied to $Z^\sigma$ with $S=1+2\sqrt\Gamma$, (b) fails with probability at most $Ce^{-c(A-A_0)^2}$. This needs $A-A_0\ge1$. Let $A^2=C_4R$ with $C_4\ge4\max(1,A_0^2)$. Then $A\ge2$ and $A\ge2A_0$ for $R\ge1$. So $A-A_0\ge\frac A2\ge1$, and the bound is at most $Ce^{-cA^2/4}$. This is at most $p$ for all $R\ge1$ if $C_4$ is large. The number $C_4$ does not depend on $R$. Then the left side of (5) is $O(R)$ and (5) holds for large $R$. Fix such an $R$. So
$$
P_\sigma(G_j)\ge p>0\quad\text{for all }\sigma,\ j\text{ and all large }n, \tag{6}
$$
where $p$ depends on $\mathrm{lo},\Gamma,\omega_0,\Omega$ only.

### End of the proof of Proposition B

Let $\mathcal P$ be the partition of the rule. It is a function of the sample. By Lemma 3 the mean in the proposition is at least
$$
\frac{A_0^2}{20n}\sum_j2^{-M}\sum_\sigma P_\sigma(G_j,\ \mathcal P\text{ is bad for }\sigma_j\text{ at }j).
$$
Badness at $j$ for a given sign does not depend on the other signs. Fix $j$ and the other signs. Let $P_\pm$ be the two laws. Since one of the two signs is bad at every sample, the mean over $\sigma_j$ is at least $\frac12\int_{G_j}\min(dP_+,dP_-)$. The two densities $f_\pm$ differ on one bump only, and are at least $\frac12\mathrm{lo}$ there. Let $Y=dP_-/dP_+$. Then
$$
\mathbb E_+Y^2=\Bigl(1+\int\frac{(f_--f_+)^2}{f_+}\Bigr)^n\le\exp\Bigl(\frac{4\cdot\frac23A_0^2}{\mathrm{lo}/2}\Bigr)=:e^{\theta},
$$
because $n\cdot4\beta^2\ell^2\cdot\ell\|\varphi\|_2^2=\frac83A_0^2$. With $k=2e^\theta/p\ge1$, $\mathbb E_+[Y;\,Y>k]\le e^\theta/k=\frac p2$. So by (6) $\mathbb E_+[Y\mathbf 1_{G_j};\,Y\le k]\ge\frac p2$, and $\min(1,Y)\ge Y/k$ if $Y\le k$. Hence
$$\int_{G_j}\min(dP_+,dP_-)\ge\frac p{2k}=\frac{p^2}{4e^\theta}.$$
So the proposition holds with $c_1=\frac{A_0^2p^2}{160\,e^\theta}$. $\square$

A rule with outside randomness changes nothing. The mean in the proposition is linear, so one can condition on the randomness there.

### Proof of Theorem 1

For $\delta>1$ use the ball of radius one. Let $\delta\le1$ and use Proposition B with $f_1=f_0$ and $\beta=1$, so $\ell=n^{-1/3}$.

*The set $K$.* $f_0$ is not constant, so $\{f_0'\ne0\}$ has positive measure, and $f_0>0$ at almost every point of it. So there are $\mathrm{lo},\omega_0,\Omega>0$ such that $\{\omega_0\le|f_0'|\le\Omega,\ f_0\ge\mathrm{lo}\}$ has positive measure. The sets where (3) holds with $\rho=\frac1k$ increase to this set up to measure zero. So there are $\rho>0$ and a compact $K\subset(\rho,1-\rho)$ of positive measure with (3).

*The points.* Let $\Gamma=2\int f_0'^2+2$, and let $R$ be the number in Proposition B. Put
$$D=\max(4R+8,\,16A_0^2/\delta^2).$$
There are $M\ge|K|/(2D\ell)-1$ points of $K$ with distances at least $D\ell$. (Cut $[0,1]$ into intervals of length $D\ell$. At least $|K|/(D\ell)$ of them meet $K$. Take a point in every second one of these.) Also $M\le\frac1{D\ell}+1$.

*The ball.* By (4) $\int(f_\sigma'-f_0')^2\le8A_0^2(\frac1D+\ell)\le\frac{\delta^2}2+O(\ell)$ and $\|f_\sigma-f_0\|_2^2=O(\ell^2)$. So $\|f_\sigma-f_0\|_{H^1}\le\delta$ for large $n$, and $\int f_\sigma'^2\le\Gamma$. The constants $R$, $c_1$ depend on $f_0$ only and not on $\delta$.

*The quotient.* By the grid of width about $n^{-1/3}$
$$
\mathbb E_\sigma L_*(f_\sigma)\le n^{-2/3}\Bigl(\int f_\sigma'^2+2\Bigr)\le(\Gamma+2)n^{-2/3}.
$$
The right side depends on $\int f_0'^2$ only. A maximum of quotients is at least the quotient of the means. So the supremum of the ratio is at least $1+\frac{c_1M}{(\Gamma+2)n^{1/3}}$. For large $n$, $M\ge\frac{|K|}{4D}n^{1/3}$, and $\frac1D\ge c\min(\delta^2,1)$. The change of the oracle's own risk by the bumps is contained in this comparison, since $L_*(f_\sigma)$ belongs to the same $f_\sigma$. $\square$

### Proof of Theorem 2'

Let $\delta\le1$, $\lambda_*=\min(\frac{\mathrm{lo}}4,1)$ and $0<\lambda\le\lambda_*$. First $f_0$ is changed such that it has slopes of order $\lambda$ on a set $K$ of the right size. Then the signs are hidden at the scale of these slopes.

*The set $E$.* $f_0$ is uniformly continuous. So only finitely many components of $\{f_0>\frac{\mathrm{lo}}2\}$ meet $\{f_0\ge\mathrm{lo}\}$, say $N_0$. One of them, $I$, contains a set $E\subset\{f_0\ge\mathrm{lo},\ |f_0'|\le\lambda\}$ with
$$
|E|=\mu:=\min\Bigl\{\frac{m(\lambda)}{N_0},\ \frac{\delta^2}{32\lambda^2}\Bigr\}.
$$
If $\mu=0$ there is nothing to prove.

*The tilt.* Split $E$ at its median into $E_1$ (left) and $E_2$ (right). Let $g_i$ be the function with $g_i(0)=0$ and derivative $2\lambda$ on the left half of $E_i$, $-2\lambda$ on its right half and zero elsewhere, where the halves have equal measure. Then $0\le g_i\le\lambda|E_i|$, $g_i$ vanishes outside the convex hull of $E_i$ and $\int g_i>0$. One of $g_1-tg_2$ and $g_2-tg_1$ has integral zero for some $0<t\le1$. Call it $\psi$, and let $E_i$ be the part with coefficient one. Put $f_1=f_0+\psi$.

* $\psi$ vanishes outside $I$ and $|\psi|\le\lambda\le\frac{\mathrm{lo}}4$. So $f_1\ge\frac{\mathrm{lo}}4$ on $I$, and $f_1$ is a density.
* $\|\psi\|_{H^1}^2\le2\int\psi'^2\le8\lambda^2\mu\le\frac{\delta^2}4$.
* Almost everywhere on $E_i$, $\psi'=\pm2\lambda$. So $\lambda\le|f_1'|\le3\lambda$.

*The bumps.* Use Proposition B with $\beta=\lambda$, $\omega_0=1$, $\Omega=3$, $\frac{\mathrm{lo}}4$ in place of $\mathrm{lo}$ and $\Gamma=2\int f_0'^2+2$. So $A_0=240$, and $R$, $c_1$ depend on $f_0$ and $\mathrm{lo}$ only, not on $\lambda$ and $\delta$. As in the proof of Theorem 1 there are $\rho>0$ and a compact $K\subset E_i$ with (3) and $|K|\ge\frac\mu4$. The number $\rho$ depends on $\lambda$, $\delta$ and $f_0$. It enters only through $n_0$, and the limit inferior is taken with $\lambda$ and $\delta$ fixed. Let $D=\max(4R+8,A_0^2)$, a constant. For large $n$, $|K|/(2D\ell)-1\ge\mu/(16D\ell)$. Take exactly $M=\lfloor\mu/(16D\ell)\rfloor$ points.

*The ball.* By (4) $\int(f_\sigma'-f_1')^2=8A_0^2\lambda^2\ell M\le\frac{A_0^2\lambda^2\mu}{2D}\le\frac{\lambda^2\mu}2\le\frac{\delta^2}{64}$, and $\|f_\sigma-f_1\|_2\to0$. So $\|f_\sigma-f_0\|_{H^1}\le\frac\delta2+\frac\delta8+o(1)<\delta$ for large $n$. Also $\int f_\sigma'^2\le\Gamma$.

*The count.* For large $n$ the mean in Proposition B is at least
$$
\frac{c_1M}n\ge\frac{c_1\mu}{32D\,\ell\,n}=\frac{c_1}{32D}\,\mu\,\lambda^{2/3}n^{-2/3},
$$
and $\mathbb E_\sigma L_*(f_\sigma)\le(\Gamma+2)n^{-2/3}$. So the excess is at least $c\,\lambda^{2/3}\mu$, and $\mu\ge\frac1{32N_0}\min\{m(\lambda),\delta^2/\lambda^2\}$. The constant does not depend on $\lambda$. Take the supremum over $\lambda\le\lambda_*$. $\square$

*Limits of the method.* Proposition B needs bumps that are steep compared with $f_1$. On a set where $|f_0'|$ is of order one they cost a fixed amount of $\int f'^2$ per unit of length. So this method gives no more than $\delta^2$ if $|f_0'|$ is bounded below.

## 3. What a rule can do on small balls

**Theorem 3.** Let $f_0\in H^1[0,1]$ be a density that is not uniform. There are $C,\delta_0>0$ such that for $\delta\le\delta_0$:

1. There are histogram rules with $\displaystyle\limsup_n\sup_{\|f-f_0\|_{H^1}\le\delta}\frac{\mathbb E\|\hat H-f\|^2}{\mathbb EL_*(f)}\le1+C\delta^{1/3}$.
2. There are estimators $\hat s$ that are step functions with free heights and $\displaystyle\limsup_n\sup_{\|f-f_0\|_{H^1}\le\delta}\frac{\mathbb E\|\hat s-f\|^2}{\mathbb EL_*(f)}\le C\delta^{2/3}$.

So the constant in Theorem 1 must tend to zero with $\delta$. The statement is about histograms with empirical heights. It fails for step functions with any heights, already at a ratio below one. These rules use $f_0$ and $\delta$. Theorem 1 allows this too. Throughout this and the next sections $d=n^{-1/3}$.

*Proof.* Let $Q_b$ be the mean over the cells of a grid of width about $b=\delta^{-2/3}d$. Let $\hat g=f_0+Q_b(\text{empirical})-Q_bf_0$. Then $\hat g-f=(I-Q_b)(f_0-f)+Q_b(P_n-f)$. The first part has norm at most $b\,\|f_0'-f'\|_2\le b\delta$, and the second is the noise of at most $\frac1b+1$ cell means. So for large $n$
$$\mathbb E\|\hat g-f\|^2\le b^2\delta^2+\frac2{nb}\le3\,\delta^{2/3}n^{-2/3}.$$
On the ball $\int f'^2\le2\int f_0'^2+2\delta^2$ and $\sup f\ge\sup f_0-\sqrt2\,\delta$. So by Theorem 4 below $\mathbb EL_*(f)\ge cn^{-2/3}$ on the whole ball if $\delta_0$ is small. For 2 replace $f_0$ in $\hat g$ by its means over $n$ equal cells. The change is $O(1/n)$ in norm. The heights are free and can be negative. For 1 fit the histogram to $\hat g$ and use (8) below. The fit has empirical heights, because the infimum in its definition runs over such histograms only. The ratio is at most $(1+C\delta^{1/3})^2$. $\square$

**Remark (the factor in Theorem A.2 has to vanish).** *Let $L$ be fixed. For $\eta<\eta_{\max}(L)$ there are histogram rules whose limiting excess over $\mathrm{Lip}(L,\eta)$ tends to zero as $\eta\to\eta_{\max}(L)$.*

*Proof.* Let $T_\pm$ be the two extreme densities, $A_\pm$ their supports, and
$$
v=v(\eta)=\sup_{f\in\mathrm{Lip}(L,\eta)}\min_\pm\bigl(\|f-T_\pm\|_\infty+\|f'-T_\pm'\|_{L^2(A_\pm)}\bigr).
$$
Then $v\to0$. Indeed let $\eta_k\to\eta_{\max}$ and $f_k\in\mathrm{Lip}(L,\eta_k)$. A subsequence converges uniformly, and by Lemma 0 the limit is $T_+$ or $T_-$. The derivatives converge weakly in $L^2$, and $|f_k'|\le L=|T_\pm'|$ on $A_\pm$. So they converge strongly on $A_\pm$.

For small $v$ the sample mean finds the right sign with probability at least $1-Ce^{-cn}$. Given the sign let $\hat g=T_\pm+Q(P_n-T_\pm)$, where $Q$ takes means over cells of width about $v^{-2/3}d$ on $A_\pm$ and about $v^{1/3}d$ outside. As in Theorem 3 the error on $A_\pm$ is at most $3v^{2/3}d^2$. Outside, $T_\pm=0$, $f$ has mass at most $v$, and the error is at most $L^2v^{2/3}d^2+\frac{2v}{n\,v^{1/3}d}$. So the pilot risk is at most $C_Lv^{2/3}n^{-2/3}$. A wrong sign contributes at most a power of $n$ times $e^{-cn}$. Now use (8) and Theorem 4. $\square$

## 4. A uniform lower bound for the oracle

**Theorem 4.** For all $\Gamma,\eta>0$ there are $c>0$ and $n_0$ such that $\mathbb EL_*(f)\ge cn^{-2/3}$ for all $n\ge n_0$ and all densities $f\in H^1[0,1]$ with $\int f'^2\le\Gamma$ and $\sup f\ge1+\eta$.

*Proof.* There is a point with $f\le1$. So there is an interval $[y,z]$, or $[z,y]$, with $f(y)=1$, $f(z)=\sup f$ and $f\ge1$ between them. Its length is at least $\eta^2/\Gamma$. The order of $y$ and $z$ does not matter below. Take the grid cells $I_i$ of width $d$ inside it, with $\mu_i$ the mean of $f$ over $I_i$ and $\Delta_i=\mu_{i+1}-\mu_i$. The first and the last cell mean differ from $f(y)=1$ and $f(z)\ge1+\eta$ by at most $\sqrt{2\Gamma d}$ each, because these cells lie within $2d$ of $y$ and $z$. So $\sum|\Delta_i|\ge\eta-2\sqrt{2\Gamma d}\ge\frac\eta2$ for $n\ge n_0(\Gamma,\eta)$. Also $|\Delta_i|^2\le2d\int_{J_i}f'^2$ with $J_i=I_i\cup I_{i+1}$, so $\sum\Delta_i^2\le4\Gamma d$. Call $i$ *large* if $|\Delta_i|\ge\frac{\eta d}4$. There are at most $\frac1d$ cells, so the others contribute at most $\frac\eta4$ to $\sum|\Delta_i|$. By Cauchy–Schwarz there are at least $q/d$ large indices, $q=\eta^2/(64\Gamma)$.

Keep every fourth large index. Join neighbours to disjoint pairs $(i,i')$, $i<i'$. There are at least $\frac q{8d}-2$ pairs. The span of a pair is the least interval that contains $J_i\cup J_{i'}$. The spans are disjoint and lie in $[0,1]$. So at most $\frac1{Wd}$ of them are longer than $Wd$. Let $W=\frac{32}q$. Then at least $\frac q{8d}-2-\frac q{32d}\ge\frac q{16d}$ pairs with span at most $Wd$ remain for large $n$. Keep only these. The gap between $J_i$ and $J_{i'}$ is at least $2d$, since $i'\ge i+4$.

Consider such a pair and any partition with histogram $H$.

* If no knot is inside $J_i$, then $H$ is constant there and $n\int_{J_i}(H-f)^2\ge n\frac d2\Delta_i^2\ge\frac{\eta^2}{32}$. The same holds for $J_{i'}$.
* Otherwise there are knots $s\in J_i$ and $t\in J_{i'}$. The integral of $H-f$ from $s$ to $t$ is $(P_n-F)[s,t)$. By Cauchy–Schwarz $n\int_s^t(H-f)^2\ge(Z(t)-Z(s))^2/W$, in local units with $\beta=1$ and $\ell=d$.

Let the event be that $Z$ varies by at most one on $J_i$ and on $J_{i'}$ and increases by at least three over the gap. To bound its probability let $x$ be the left end of $J_i$. All cells have the width $d$. So in local units $J_i=[0,2]$ and $J_{i'}=[k,k+2]$ with an integer $4\le k\le W$. Let $h_k$ be $0$ on $[0,2]$, linear on $[2,k]$ and $4$ on $[k,k+2]$. If $|Z-h_k|\le\frac12$ on $[0,k+2]$, the event holds. The window lies in $[y,z]$, where $f\ge1$. So Lemma 1 with $\mathrm{lo}=1$, $\varepsilon=\frac12$ and a one-sided range applies. The smallest of the finitely many $p$ is a number $p(\Gamma,W)>0$, and it does not depend on $f$ or on the pair. On the event $Z(t)-Z(s)\ge1$. So the loss on this pair is at least $\min(\frac{\eta^2}{32},\frac1W)\frac1n$, for all partitions at once. The spans are disjoint, so the losses of the pairs add. Take expectations. $\square$

There is no assumption on zeros, and the constants depend on $\Gamma$ and $\eta$ only.

## 5. Uniform sharpness

A **fit** to a pilot $\hat g$ is a histogram with $\|\hat H-\hat g\|^2\le\inf_H\|H-\hat g\|^2+\tau_n$. Here $n^{2/3}\tau_n\to0$. For every histogram $H$ at the same sample
$$\|\hat H-f\|\le\|\hat H-\hat g\|+\|\hat g-f\|\le\|H-\hat g\|+\sqrt{\tau_n}+\|\hat g-f\|\le\|H-f\|+2\|\hat g-f\|+\sqrt{\tau_n}.$$
The infimum over $H$ gives
$$
\|\hat H-f\|\le\sqrt{L_*(f)}+2\|\hat g-f\|+\sqrt{\tau_n}. \tag{7}
$$
Minkowski's inequality for root mean squares gives
$$
\Bigl(\frac{\mathbb E\|\hat H-f\|^2}{\mathbb EL_*(f)}\Bigr)^{1/2}\le1+\frac{2(\mathbb E\|\hat g-f\|^2)^{1/2}+\sqrt{\tau_n}}{(\mathbb EL_*(f))^{1/2}}. \tag{8}
$$
So a uniform theorem needs a uniform pilot risk and a uniform *order* for the oracle. The sharp constant is not needed.

Let $S_b$ be the continuous linear splines on the grid of width $b$. Let $\mathcal F$ be a set of densities in $H^1[0,1]$ with

* (F) $\sup_{\mathcal F}\int f'^2<\infty$ and $\inf_{\mathcal F}\sup_xf(x)>1$,
* (A) $\displaystyle\sup_{f\in\mathcal F}\frac{\mathrm{dist}_{L^2}(f,S_b)}b\longrightarrow0$ as $b\to0$ along $b=2^{-i}$.

**Theorem 5.**

1. Under (F), if some estimator has $\sup_{\mathcal F}n^{2/3}\mathbb E\|\hat g-f\|^2\to0$, then for its fit the ratio $\mathbb E\|\hat H-f\|^2/\mathbb EL_*(f)$ tends to one uniformly over $\mathcal F$.
2. Under (F) and (A) this holds for the cross-validated spline `cvSpline`.
3. If $\mathcal K\subset H^1[0,1]$ is a compact set of densities without the uniform one, then (F) and (A) hold. So the fit to the cross-validated spline is uniformly sharp on $\mathcal K$. Also $n^{2/3}\mathbb E\|\hat H-f\|^2$ is uniformly equivalent to $n^{2/3}\mathbb EL_*(f)$.
4. Under (F) alone the ratio for the cross-validated spline is bounded over $\mathcal F$ for large $n$.

*Proof.* 1 is (8) with Theorem 4.

2. The selection lemma ([general pilots, section 4](general-pilots.md#4-choosing-the-pilot-from-the-same-sample), `cv_risk`) gives $\mathbb E\|\hat g-f\|^2\le4\min_bM_b(f)+C\frac{\log n}n$, where $M_b(f)\le\mathrm{dist}(f,S_b)^2+\frac4{nb}$. The constant $C$ depends on $f$ through $\sup f$ and $\|f\|_2$ only. Both are bounded by (F). Take $b$ dyadic in $[Bd,2Bd]$, $B\ge1$. It is in the menu, since the candidates have $2^i\le n^{1/3}$ cells. Then $n^{2/3}\min_bM_b\le4B^2\sup_{\mathcal F}(\mathrm{dist}(f,S_b)/b)^2+\frac4B$. Let $n\to\infty$ and then $B\to\infty$.

3. $f\mapsto\int f'^2$ and $f\mapsto\sup f$ are continuous on $H^1$. A density with $\sup f\le1$ is uniform. This gives (F). For (A) compare $f$ with its interpolant at the nodes. Its slope is the cell mean $Q_bf'$. By Poincaré's inequality on the cells $\mathrm{dist}(f,S_b)\le b\|f'-Q_bf'\|_2$. The maps $I-Q_b$ are contractions of $L^2$ that tend to zero at every point. So they tend to zero uniformly on the compact set $\{f':f\in\mathcal K\}$.

4. $\mathrm{dist}(f,S_b)\le b\|f'\|_2$. With $b\approx d$ the pilot has risk at most $C(\Gamma)n^{-2/3}$. Use (8) and Theorem 4. $\square$

So on a ball that stays away from the uniform density, and on $\mathrm{Lip}(L,\eta)$ with $\eta<\eta_{\max}(L)$, the ratio of this rule is bounded and does not tend to one. This also answers question (b) of Task 1 in [handoff-parallel.md](handoff-parallel.md) for the order.

**Corollary (continuous convergence).** If $f_n\to f$ in $H^1$ and $f$ is not uniform, then the ratio at $(n,f_n)$ tends to one. The set $\{f_n\}\cup\{f\}$ is compact, up to finitely many terms.

*Which steps of the Lean proofs use a fixed $f$.* None matter for Theorem 5, because `oracle_tendsto` is not used. A uniform version of `oracle_tendsto` itself is a different statement. Its proof uses differentiability of $f$ at almost every point (Lemma 12 of [sharp-risk-lean.md](sharp-risk-lean.md)). For $f_n\to f$ one would replace this by $\frac1H\int_Q|f_n'-f'(x)|^2\to0$ in measure, which follows from convergence in $L^2$, and by Pratt's lemma. I expect it to hold but have not checked the details.

## 6. Is there a characterization?

**Compactness is not necessary for the spline.** Let $\zeta>0$ be small and
$$
f_k(x)=\tfrac12+x+\frac\zeta{\sqrt k}\sum_{i=k+1}^{2k}2^{-i}\sin(2\pi2^ix).
$$
The derivatives minus one are orthogonal sums of norm $\sqrt2\,\pi\zeta$ and tend weakly to zero. So $\{f_k\}$ is not relatively compact in $H^1$. (F) holds. For $b=2^{-l}$ the distance of $2^{-i}\sin(2\pi2^ix)$ from $S_b$ is at most $C2^{i-2l}$ if $i\le l$ and at most $2^{-i}$ if $i>l$. The sum over $i$ is at most $C2^{-l}$. So $\mathrm{dist}(f_k,S_b)\le C\zeta k^{-1/2}b$ for **all** $b$. For the finitely many small $k$ the ratio $\mathrm{dist}/b$ tends to zero for each. So (A) holds, and by Theorem 5 the rule is uniformly sharp on $\{f_k\}$. The reason is that a density may lose energy to small scales, as long as no single scale gets a fixed share.

**(A) is the right condition for the pilot.** *Under (F), (A) holds if and only if* $\sup_{\mathcal F}n^{2/3}\mathbb E\|\hat g-f\|^2\to0$ *for the cross-validated spline.* One direction is in the proof of Theorem 5. For the other let $b_k\to0$ be dyadic and $f_k\in\mathcal F$ with $\mathrm{dist}(f_k,S_{b_k})\ge\kappa b_k$. Take $n=b_k^{-3}$. Then $b_k=n^{-1/3}$ is the width of the finest candidate in the menu. The spaces are nested, so all candidates lie in $S_{b_k}$ and have $M_b(f_k)\ge\kappa^2b_k^2=\kappa^2n^{-2/3}$. The realized losses satisfy $\mathbb E(L_b-M_b)^2\le CM_b/n$ with one $C$ under (F). By Chebyshev's inequality $P(L_b<\frac12M_b)\le\frac{4C}{nM_b}\le C\kappa^{-2}n^{-1/3}$. There are $O(\log n)$ candidates. So with probability tending to one all realized losses are at least $\frac12\kappa^2n^{-2/3}$, and so is the selected one. $\square$

I have not proved that the *histogram* then fails to be uniformly sharp. A pilot error of order $n^{-1/3}$ could be harmless for the choice of the partition.

**(A) is not necessary for other rules.** Let $g_k(x)=\frac12+x+\zeta k^{-1}\sin(2\pi kx)$ for $k=2^i$, and let $g_\infty=\frac12+x$. On a cell of width $\frac1k$ the squared distance of the sine from linear functions is $\frac1k(\frac12-\frac3{\pi^2})>0$. So (A) fails. But a rule can test. Let $\hat g$ minimize $\|g\|^2-2P_ng$ over $g_\infty$ and the $g_k$ with $k\le n^{0.4}$. By Bernstein's inequality $\mathbb E\|\hat g-f\|^2\le C(\min_g\|g-f\|^2+\frac{\log n}n)$ over this list. For $k>n^{0.4}$, $\|g_k-g_\infty\|^2\le Cn^{-0.8}$. So the pilot risk is $o(n^{-2/3})$ uniformly, and Theorem 5.1 gives a uniformly sharp rule. The set is not relatively compact. So "uniformly sharp for some rule if and only if relatively compact" is false.

**Uniformly integrable $f'^2$ is not sufficient.** On $\mathrm{Lip}(L,\eta)$ even $|f'|\le L$, and every rule fails if $\eta<\eta_{\max}(L)$ (Theorem A). Another example is the union over $n$ of the finite sets in Theorem 1, with $\delta$ fixed. There $|f_\sigma'-f_0'|\le2A_0$.

**The natural conjecture** is that under (F) some rule is uniformly sharp on $\mathcal F$ if and only if some estimator has $\sup_{\mathcal F}n^{2/3}\mathbb E\|\hat g-f\|^2\to0$. Theorem 5.1 is one direction. The other direction is open.

## 7. Check: attempts to refute the proof

*Theorems A and 2'.* These points were checked once more when they were written down here.

* *Closure of the class in Theorem A.1.* The supremum is continuous under uniform convergence, so limits keep $\sup f\ge1+\eta$. Without $\eta$ the uniform density is in the closure and (F) fails.
* *Does the class in Theorem A.2 depend on $n$?* No. The largest slope of $g_\sigma$ is $161\lambda=s$ for every $n$, because height and width of the bumps shrink together. $R$, $D$, $p$ and $c_1$ are absolute numbers. Only $n_0$ depends on $L$ and $\eta$, through $\ell$, $\tau$ and $\Theta$.
* *Why the excess does not tend to zero with $L$.* The number of bumps is of order $\tau s^{2/3}n^{1/3}$, and the oracle's risk is at most of order $s^{2/3}n^{-2/3}$. The oracle's risk must be bounded with cells of width $s^{-2/3}n^{-1/3}$. Cells of width $n^{-1/3}$ give only $Cn^{-2/3}$, and then the constant would be of order $L^{2/3}$ for small $L$.
* *Why it does not tend to zero for large $L$.* The class with $L>2$ is, after scaling, a class with slopes at most two on a longer interval. The densities near the extreme one have a support of length at most $\frac32$ there. The rest of the interval costs the oracle nothing.
* *The base density.* $h\ge(1+\eta)/\Theta$, $g_1(\tau)\ge\frac12$, $\tau\ge\frac12(1-q)$, $h\le2$, the length of the support and $L=161\,\Theta^2\lambda$ were tested for 20000 random pairs with $0.01\le L\le200$ and $0<\eta<\eta_{\max}(L)$. All hold.
* *Does the tilt in Theorem 2' leave the density positive?* It vanishes outside one component of $\{f_0>\frac{\mathrm{lo}}2\}$ and has size at most $\frac{\mathrm{lo}}4$.
* *Is $\rho$ uniform in $\lambda$?* No, and it need not be. $\lambda$ and $\delta$ are fixed while $n\to\infty$.
* *Consistency with Theorem 3.* For $\delta\le1$ all lower bounds are below the order $\delta^{1/3}$. For $\eta$ near $\eta_{\max}(L)$ the class of Theorem A lies close to two densities, and its bound tends to zero, as it must (section 3).

*Lemma 3 and Theorem 1.*

* *The numbers in Lemma 3.* They only need $2\nu_->\nu_++\nu_-$ with room for the errors, that is $\nu_->\nu_+$. The room is $0.3A_0$, and the proof uses $0.2A_0$. The first version used $A_0=40\Omega$ and left a margin of $0.0001A_0$.
* *Very short bins.* The charge of a bin is not bounded if its length tends to zero. New bins have length at least $\frac18$. Old bins that are changed enter only through (2) and through the bias, never through their charges.
* *Partitions with short bins that imitate $-\varphi$.* The event allows a noise error $\varepsilon$, so such a partition may have small loss for the sign $-$. This does not matter. (2) holds for all functions.
* *Long bins.* The first version had spikes in $f$ next to each bump to force knots there. The charge of a long bin is then controlled only up to a factor $\log\log D$, and $c$ becomes $\delta^2/\log\log(1/\delta)$. The slope of $f_1$ repairs this. A long bin is cut in the middle and loses bias of order $a^3$ against a charge of order $a^{1/2}$.
* *Circular constants.* $R$ must be large given $A$, and $A$ must be large given $p(R)$. Moment bounds in Lemma 2 would fail here, because $p$ is exponentially small in $R$. With the exponential bound $A^2\sim R$, and (5) needs $A^2\ll R^{5/2}$.
* *Several bumps in one bin.* All windows in $J$ are changed at the same time. Every piece is assigned once, and badness is a property of the old $H$ on $[0,2]$. So there is no order of the changes and no double count.
* *Dependence between windows.* It is not used. Only expectations are added.
* *Does the rule learn the signs from other data?* The bound on $\int\min(dP_+,dP_-)$ is for the laws of the full sample.
* *Is the ratio large only because $\mathbb EL_*$ is small?* No. $\mathbb EL_*(f)$ is of order $n^{-2/3}$ on the family, by Theorem 4 and the grid.
* *Consistency with the sharp theorem.* For fixed $f$ the ratio tends to one. In Theorem 1 the density depends on $n$.

*Numbers.* A local step check with random margins and random errors of size $\varepsilon$ (40 draws for each of four settings) gave new local losses whose square roots were at most $\nu_\pm A_0+2|\omega|+4\varepsilon$ in all cases. The referee repeated this with 800 cases, extreme margins and an oscillating remainder. The largest roots were $0.520A_0$ and $0.825A_0$, and the proof needs $0.566A_0$ and $0.866A_0$.

The Gaussian model was simulated with slope one and density one, bumps $\pm\varphi$ of period $P$ side by side, and slope $\kappa$ of the bumps. The rule is the best one for this prior: the histogram fitted to the posterior mean. It is optimal because $\|H-f\|^2-\|f\|^2$ is affine in $f$. The table shows its mean loss divided by the oracle's (600 runs of length 96, standard errors at most $0.004$).

| $\kappa^2$ | $P=4$ | $P=8$ | $P=12$ | $P=16$ |
|---|---|---|---|---|
| 0.0039 | 1.004 | 1.010 | 1.014 | 1.015 |
| 0.0156 | 1.015 | 1.035 | 1.038 | 1.026 |
| 0.0625 | 1.056 | 1.096 | 1.053 | 1.010 |
| 0.125 | 1.101 | 1.121 | 1.027 | 1.001 |

For steeper bumps the largest value found was $1.40$, for $P=2$, $\kappa=2$ (250 runs of length 64). So the effect is visible and not only a small constant from the proof. The proof's constant is astronomically small. The largest entry in each row, divided by $\kappa^2$, grows from about $1$ to about $3.8$ (rounded entries) as $\kappa$ decreases. So wide flat bumps are better for small $\delta$. These data do not determine an exponent. Programs: not kept in the repository.

## 8. Quoted results and weak points

*Quoted.* Lindeberg's theorem, Billingsley's criterion for tightness, the Cameron–Martin formula and the small ball bound, Ottaviani, Bernstein and Dvoretzky–Kiefer–Wolfowitz. From the repository: the selection lemma (`cv_risk`). Its Lean statement has a constant that depends on $f$. The Lean proof gives $2+7C$ with $C=|E|+1$ and $E$ an explicit function (`KerData.errConst`) of a bound for $f$, of $\int f^2$ and of the two kernel constants. So the constant is uniform under (F).

*Weakest points.* Part (iii) of Lemma 3 with the choice of constants (5) is the place where an error is most likely. Two readers found it correct. The second one also compared the conclusion with the best partitions on a grid. The parts without a second reader are listed at the top.

*Open.*

1. The order of the best constant for small $\delta$. The upper bound is $\delta^{1/3}$ in all cases. The lower bound is $\delta^2$ in general, $\delta^{10/9}$ for $f_0\in C^2$ with a mode inside $(0,1)$, and $\delta^{2/3}$ if $f_0'=0<f_0$ on a set of positive measure. In particular, is $\delta^2$ too small if $|f_0'|$ is bounded below? The simulation in section 7 suggests this and does not prove it.
2. Whether a uniformly sharp rule on $\mathcal F$ implies a uniformly good estimator, and whether the spline's histogram fails when (A) fails.
3. The value of the largest ratio over a large ball, and over $\mathrm{Lip}(L,\eta)$. The order in which the best excess over $\mathrm{Lip}(L,\eta)$ tends to zero as $\eta\to\eta_{\max}(L)$. The lower bound is linear in $\eta_{\max}(L)-\eta$.
4. A uniform version of `oracle_tendsto`.

## 9. What a Lean version would need

Theorem 5 for compact sets and Theorem A.1 are done ([Uniform](../lean/Uniform.lean)), and so are Theorem 1 and a form of Theorem A.2 ([NoUniform](../lean/NoUniform.lean)). The rest of this section is the plan from before.

*Theorem 5 is the cheaper part.* It needs no Brownian motion if Lemma 1 is replaced by a direct bound for one event.

1. `cv_risk` with one constant for all $f$ with $\sup f\le S$. This is a change of quantifiers in `linPilot_error`, `cv_risk_table` and `cv_risk`. The constant is explicit in the proof.
2. Theorem 4. The event concerns counts in a window with a bounded number of units. `lin_block` in [Positive.lean](../lean/SharpRisk/Positive.lean) treats a similar event for one density. The new part is the choice of the pairs and the uniform lower bound of the probability.
3. (8) and the assembly. `PilotNear.attain_err` is (7).
4. For compact sets: $\sup_{\mathcal K}\|f'-Q_bf'\|\to0$. A statement along a sequence $f_n\to f$ in $H^1$ avoids compactness and is probably the best form.

*Theorem A.1* follows from Theorem 5 for compact sets and the Arzelà–Ascoli theorem.

*Proposition B*, and so Theorems A.2, 1 and 2', needs in addition Lemma 2 or a weaker growth bound, the event (a) near a given path, and the product likelihood ratio. A growth bound with exponential tails is essential for the constants above.
