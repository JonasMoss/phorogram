# The sharp theorem is uniform on compact sets and on no ball

**Status.** Paper proofs. A second agent has [refereed them](../reviews/uniformity-referee.md): the theorems are correct, and the text is being repaired. Nothing here is in Lean. This settles both parts of Conjecture E in [next-plan.md](next-plan.md), with weaker hypotheses than stated there.

| Claim | Status |
|---|---|
| 1. No histogram rule is uniformly sharp on a ball in $H^1$ | Proved (Theorem 1). $f_0$ need not be positive |
| The order of $c$ in $\delta$ | Between $\delta^2$ and $\delta^{1/3}$ for small $\delta$. If $f_0$ has a flat piece, between $\delta^{2/3}$ and $\delta^{1/3}$ (Theorems 1, 2 and 3). The exact order is open |
| The same for step functions with any heights | False for small $\delta$ (Theorem 3) |
| 2. Uniform on compact sets, for the cross-validated spline | Proved (Theorem 5). No uniform version of `oracle_tendsto` is needed |
| "Uniform if and only if relatively compact" | Compactness is sufficient. It is not necessary, not even for the cross-validated spline (section 6) |
| "Uniform if $f'^2$ is uniformly integrable" | False (section 6) |

## 1. Setting

$X_1,\dots,X_n$ are independent with density $f\in H^1[0,1]$. A histogram has a finite partition of $[0,1]$ with real knots, and its heights are the empirical ones. A **rule** $\hat H$ picks the partition from the sample. It may know $f_0$, $\delta$ and $n$. $L_*(f)$ is the least value of $\|H-f\|_2^2$ over all histograms at the same sample.

Write $d=n^{-1/3}$ and $T=n^{1/3}$. For a density $f$ with distribution function $F$ and a point $x$ put
$$
Z(u)=\frac{n}{T}\,(P_n-F)[x,x+ud),
$$
with a minus sign and $[x+ud,x)$ for $u<0$. Then $Z$ has jumps of size $1/T$ and variance about $f(x)|u|$. Measure lengths near $x$ in units $d$ and heights in units $d$, relative to $f(x)$. Since $nd^3=1$, $n\int(H-f)^2dx$ becomes $\int(H-f)^2du$. This **local loss** has unit $1/n$. On a bin $I$ of local length $a$ the loss is
$$
\underbrace{\min_c\int_I(f-c)^2}_{\text{bias}}+\underbrace{\frac{(\Delta_IZ)^2}{a}}_{\text{charge}}. \tag{1}
$$

Two classical facts are used.

**Lemma 1 (local paths).** Let $\Gamma,\mathrm{lo},R,\varepsilon>0$ and let $h$ be a continuous path on $[-R,R]$ with $h(0)=0$. There are $p>0$ and $n_0$ such that
$$P\bigl(\sup_{|u|\le R}|Z(u)-h(u)|\le\varepsilon\bigr)\ge p$$
for all $n\ge n_0$, all densities $f$ with $\int f'^2\le\Gamma$ and all $x$ with $f(x)\ge\mathrm{lo}$ and $[x-Rd,x+Rd]\subset[0,1]$. The same holds for one-sided ranges. If $h$ is absolutely continuous, one can take $p=\frac12\exp(-\int h'^2/(2\mathrm{lo}))\,\exp(-C_{\Gamma,\varepsilon}R)$ for $R\ge1$.

*Proof.* If not, there are $n_k\to\infty$, $f_k$, $x_k$ for which the probability is below the bound. Here $\mathrm{lo}\le f_k(x_k)\le1+\sqrt\Gamma$, so pass to a subsequence with $f_k(x_k)\to c$. Since $|f_k(y)-f_k(x_k)|\le\sqrt{\Gamma|y-x_k|}$, the density is $c+o(1)$ on the whole window. The multinomial central limit theorem and the moment bound $\mathbb E(\Delta_1Z)^2(\Delta_2Z)^2\le C|I_1||I_2|$ for neighbouring intervals give $Z\to\sqrt c\,W$ weakly in the Skorokhod space, with $W$ a two-sided Brownian motion. The limit is continuous, so the event with $<\varepsilon$ has $\liminf$ at least $P(\sup|\sqrt cW-h|<\varepsilon)$. This is at least $\exp(-\int h'^2/(2c))\,P(\sup|\sqrt cW|<\varepsilon)$ by the Cameron–Martin formula and symmetry, and the last factor is at least $e^{-CR}$. (For a general continuous $h$ approximate it.) $\square$

**Lemma 2 (growth).** Let $\sup f\le S$. There are $c,C>0$ depending on $S$ only such that for every $A\ge1$ there is $n_0$ with, for $n\ge n_0$ and every $x$,
$$P\bigl(|Z(u)|>A(1+|u|)^{3/4}\text{ for some }u\text{ with }x+ud\in[0,1]\bigr)\le Ce^{-cA^2}.$$

*Proof.* Let $|u|\le T/(4S)$. The mass between $x$ and $x+ud$ is at most $\frac14$. The law of the points in this window has a density at most $2$ with respect to a Poisson process with intensity $nf$. For the Poisson process use Ottaviani's inequality and Bernstein's inequality on $|u|\le2^i$ at the level $A2^{3i/4}$. The exponent is at least $cA^2 2^{3i/2}/(S2^i+A2^{3i/4}/T)\ge c'A^22^{i/2}$ for large $n$, because $A2^{3i/4}/T\le CAT^{-1/4}$. Sum over $i\ge0$. For larger $|u|$ the level in counts is at least $cAT^{7/4}=cAn^{7/12}$, and the Dvoretzky–Kiefer–Wolfowitz inequality gives probability at most $2\exp(-cA^2n^{1/6})$. $\square$

## 2. The theorem on balls

**Theorem 1.** Let $f_0\in H^1[0,1]$ be any density that is not uniform. There is $c_0=c_0(f_0)>0$ such that for all $\delta>0$ and every sequence of histogram rules
$$
\liminf_{n\to\infty}\ \sup_{\|f-f_0\|_{H^1}\le\delta}\frac{\mathbb E\|\hat H-f\|_2^2}{\mathbb EL_*(f)}\ \ge\ 1+c_0\min(\delta^2,1).
$$
The supremum can be restricted to a finite set of densities that depends on $n$, $f_0$ and $\delta$. In it all $|f'-f_0'|$ are bounded by a constant that depends on $f_0$ only.

**Corollary.** No histogram rule is uniformly sharp on a set with an interior point in $H^1$ (relative to the densities). This includes balls around the uniform density if the uniform density itself is left out of the supremum, since such a ball contains a ball around a density that is not uniform.

**Theorem 2.** Suppose in addition that $f_0$ is constant and positive on some interval. Then $c_0\min(\delta^2,1)$ can be replaced by $c_0\min(\delta^{2/3},1)$.

### The idea

Give a bump two signs $\pm\varphi$. The oracle's local losses for the two signs are $\lambda_+$ and $\lambda_-$. For **every** function $H$,
$$\|H-f_+\|+\|H-f_-\|\ge\|f_+-f_-\|=2\|\varphi\|. \tag{2}$$
So whenever $\sqrt{\lambda_+}+\sqrt{\lambda_-}<2\|\varphi\|$, no $H$ is as good as the oracle for both signs. It is not necessary to study the best partitions. It is enough to find an event of positive probability on which the oracle does well for both signs. Such an event is that the noise is close to the bump $+\varphi$ itself. Let $P\varphi$ be the bin averages of $\varphi$ and let $f_0$ be flat. Then the histogram is $P\varphi$, and
$$
\|P\varphi-\varphi\|^2=\|\varphi\|^2-\|P\varphi\|^2,\qquad \|P\varphi+\varphi\|^2=\|\varphi\|^2+3\|P\varphi\|^2 .
$$
The first is small if the bins follow $\varphi$. The second is $\|\varphi\|^2$ if one bin covers the bump. The sum of the two roots is then less than $2\|\varphi\|$.

This holds for every estimator on this event. Only the next step needs histograms. A bad histogram can be improved near one bump by a change of its knots, and elsewhere it is never better than the oracle. An estimator with free heights can win elsewhere (Theorem 3).

### Construction

*The set of points.* $f_0$ is not constant, so $\{f_0'\ne0\}$ has positive measure, and $f_0>0$ at almost every point of it. By Egorov's theorem there are $\mathrm{lo},\lambda_0,\Lambda,\rho>0$ and a compact set $K\subset(\rho,1-\rho)$ of positive measure such that for $x\in K$
$$
f_0(x)\ge\mathrm{lo},\quad\lambda_0\le|f_0'(x)|\le\Lambda,\quad |f_0(y)-f_0(x)-f_0'(x)(y-x)|\le\tau|y-x|\ \text{ if }|y-x|\le\rho, \tag{3}
$$
with $\tau=\lambda_0/32$. This is the only place where the slope of $f_0$ is used.

*The bump.* Put $A_0=80\Lambda$ and
$$
\varphi(u)=A_0(1-|2u-1|)_+-A_0(1-|2u-3|)_+ .
$$
It lives on $[0,2]$, $\int\varphi=0$, $\|\varphi\|_2^2=\frac23A_0^2$, $\int\varphi'^2=8A_0^2$. Its primitive $\Phi(u)=\int_{-\infty}^u\varphi$ satisfies $0\le\Phi\le A_0/2$ and vanishes outside $[0,2]$.

*The densities.* $R\ge1$ is a constant chosen later. It depends on $f_0$ only. Put
$$D=\max(4R+8,\,16A_0^2/\delta^2).$$
Choose $x_1<\dots<x_M$ in $K$ with distances at least $Dd$ and $M\ge|K|/(2Dd)-1$. (Cut $[0,1]$ into intervals of length $Dd$. At least $|K|/(Dd)$ of them meet $K$. Take a point in every second one.) For $\sigma\in\{-1,1\}^M$ let
$$
f_\sigma(x)=f_0(x)+d\sum_{j\le M}\sigma_j\varphi_j(x),\qquad\varphi_j(x)=\varphi((x-x_j)/d).
$$
For large $n$, $f_0\ge\frac34\mathrm{lo}$ on all bumps and $f_\sigma\ge\frac12\mathrm{lo}$ there. So $f_\sigma$ is a density. $\int(f_\sigma'-f_0')^2=8A_0^2Md\le8A_0^2/D+o(1)$ and $\|f_\sigma-f_0\|_2^2=O(d^2)$. So $\|f_\sigma-f_0\|_{H^1}\le\delta$ for large $n$.

*Reduction to a mean.* A maximum of quotients is at least the quotient of the means. So it is enough that, with $\mathbb E_\sigma$ the expectation under $f_\sigma$,
$$
2^{-M}\sum_\sigma\mathbb E_\sigma\bigl[\|\hat H-f_\sigma\|^2-L_*(f_\sigma)\bigr]\ge c\min(\delta^2,1)\,n^{-2/3}, \tag{4}
$$
because $\mathbb E_\sigma L_*(f_\sigma)\le d^2\int f_\sigma'^2+2d^2\le Cn^{-2/3}$ for $\delta\le1$ by the grid of width about $d$. For $\delta>1$ use the ball of radius one. The change of the oracle's own risk by the bumps is contained in this comparison.

*The event.* Let $Z_j$ be the process $Z$ at $x_j$, centred with $F_0$. Let $\varepsilon=A_0/160$ and let $G_j$ be the event

* (a) $|Z_j(u)-\Phi(u)|\le\varepsilon$ for $-R-1\le u\le R+3$,
* (b) $|Z_j(u)|\le A(1+|u|)^{3/4}$ for all $u$ with $x_j+ud\in[0,1]$.

It depends on the sample only, not on $\sigma$.

### Lemma 3 (one sample, any partition)

*$R$ and $A=A(R)$ can be chosen such that the following holds for large $n$. Fix a sample, a partition $\mathcal P$ with histogram $H$ and a $\sigma$. Call $\mathcal P$ **bad for the sign $s$ at $j$** if the local loss satisfies*
$$
\Bigl(n\int_{x_j}^{x_j+2d}(H-f_0-sd\varphi_j)^2dx\Bigr)^{1/2}\ge N_s+\tfrac1{20}A_0,\qquad
N_\pm=\bigl(\nu_\pm+\tfrac1{20}\bigr)A_0,\quad\nu_+=\sqrt{\tfrac4{15}},\ \nu_-=\sqrt{\tfrac23}.
$$

1. *At every $j$, $\mathcal P$ is bad for at least one of the two signs.*
2. *Let $J$ be the set of $j$ such that $G_j$ holds and $\mathcal P$ is bad for $\sigma_j$ at $j$. Then $n\|H-f_\sigma\|^2-nL_*(f_\sigma)\ge\frac1{20}A_0^2\,|J|$.*

*Proof of 1.* Otherwise (2) gives $2\nu_-A_0=2\|\varphi\|<N_++N_-+\frac1{10}A_0$. Here $\nu_+=0.5164$ and $\nu_-=0.8165$. The left side is more than $1.63A_0$ and the right side is less than $1.54A_0$. This is a contradiction. $\square$

*Proof of 2.* Let $m=\frac14$. For $j\in J$, in local coordinates at $x_j$:

* $a_j$ is the largest knot of $\mathcal P$ in $[-m,0]$. If there is none, $a_j=-\frac m2$. Call it then a *cut*.
* $b_j$ is the smallest knot of $\mathcal P$ in $[2,2+m]$. If there is none, $b_j=2+\frac m2$, also called a cut.

Let $U_j=[a_j,b_j]$. The new partition $\mathcal P^*$ keeps the knots of $\mathcal P$ outside the interiors of the $U_j$ and adds all $a_j,b_j$. If $\sigma_j=+1$ it adds the knot $1$ of window $j$. If $\sigma_j=-1$ it adds no knot inside $U_j$. Some long bins are cut further below. $L_*(f_\sigma)$ is at most the loss of $\mathcal P^*$. I compare the losses on the pieces.

*(i) On $U_j$.* The old local loss is at least the one over $[0,2]$, so it is at least $(N_s+\frac{A_0}{20})^2$ with $s=\sigma_j$. The new one is at most $N_s^2$. To see this write $f_0=f_0(x_j)+d\,(\lambda u+r(u))$ with $|\lambda|\le\Lambda$ and $|r(u)|\le\tau|u|$. On a new bin $I$ the local height is $\overline{(\lambda u+r)}_I+(\Delta_I\Phi+e_I)/|I|$ with $|e_I|\le2\varepsilon$. So $H^*-f_\sigma$ is a sum of three functions.

* The part of $f_0$. The norm of $\lambda u+r$ minus its bin means is at most $|\lambda|\sqrt{2.5^3/12}+\frac{|\lambda|}{32}\cdot2.25\sqrt{2.5}\le2\Lambda=\frac{A_0}{40}$.
* The part of the noise error, with norm at most $2\varepsilon\sqrt2\le4\varepsilon=\frac{A_0}{40}$, since the new bins have length at least one.
* The bump. For $s=1$ this is $P\varphi-\varphi$ with bins $[a_j,1]$ and $[1,b_j]$ of length at most $1+m$. Its squared norm is $\frac23A_0^2-\|P\varphi\|^2$ and $\|P\varphi\|^2\ge2\cdot\frac{A_0^2}4/(1+m)=\frac25A_0^2$. This leaves $\frac4{15}A_0^2$. For $s=-1$ there is one bin and $P\varphi=0$, so the norm is $\|\varphi\|=\nu_-A_0$.

So the gain on $U_j$ is at least $\frac{A_0}{10}N_s\ge0.056A_0^2$.

*(ii) Unchanged bins.* A piece outside the $U_j$ with both ends in $\mathcal P$ is a bin of $\mathcal P$. Nothing changes.

*(iii) Pieces with a cut.* Every other piece $I$ lies inside one bin of $\mathcal P$, so $H$ is constant on $I$. The old loss on $I$ is at least the bias of $I$. At least one end of $I$ is a cut. Assign $I$ to the window $j$ of one such end. Each window gets at most two pieces. Let $a$ be the length of $I$. There is no knot in the margin, so $a\ge\frac m2=\frac18$.

*Short pieces, $a\le R$.* Keep $I$ as one bin. Both ends are in the range of (a) and outside $[0,2]$. No other bump meets this range, as $D\ge4R+8$. So $|\Delta_IZ|\le2\varepsilon$ and the new loss exceeds the old one by at most $4\varepsilon^2/\frac18=32\varepsilon^2=\frac{A_0^2}{800}$.

*Long pieces, $a>R$.* I show that $I$ can be cut such that its loss does not increase. If $a\le\frac{\rho T}2$ let $a'=a$. Otherwise let $a'=\frac{\rho T}4$. Let $Q\subset I$ be the part of length $a'$ next to the cut at $j$. Cut $I$ in the middle of $Q$ and, if $a'<a$, at the far end of $Q$. The bias decreases at least by the amount for $Q$, which is $\frac{a'}4(M_1-M_2)^2$, where $M_1,M_2$ are the means of $f_\sigma$ over the two halves of $Q$, in local heights. The linear part of $f_0$ contributes $|\lambda|\frac{a'}2\ge\lambda_0\frac{a'}2$ to $|M_1-M_2|$. The remainder contributes at most $2\tau(a'+3)\le4\tau a'=\frac{\lambda_0a'}8$. The bumps have integral zero, and an end of an interval cuts at most one of them. So their integral over a half of $Q$ is at most $A_0$, and they contribute at most $4A_0/a'$. If $R\ge3$ and $R^2\ge32A_0/\lambda_0$, then $|M_1-M_2|\ge\frac{\lambda_0a'}4$ and
$$\text{decrease of the bias}\ \ge\ \frac{\lambda_0^2a'^3}{64}.$$
The charges are with respect to $f_\sigma$. By (b) the increment of the centred process between two points at distance at most $v+3$ from $x_j$ is at most $2A(4+v)^{3/4}+A_0$. If $a'=a$, there are two bins of length $\frac a2$, with total charge at most $C(A+A_0)^2a^{1/2}$. If $a'<a$, there are three bins of length at least $\frac{\rho T}8$, with total charge at most $C(A+A_0)^2T^{3/2}/(\rho T)$. The second is less than $\lambda_0^2(\rho T/4)^3/64$ for large $n$. The first is at most $\lambda_0^2a^3/64$ for all $a\ge R$ if
$$
C(A+A_0)^2\le\lambda_0^2R^{5/2}/64. \tag{5}
$$

*Sum.* The gain is at least $(0.056-\frac2{800})A_0^2\,|J|\ge\frac1{20}A_0^2\,|J|$. $\square$

*Choice of $R$ and $A$.* Under $f_\sigma$ the process centred with $F_0$ is $Z^\sigma+\Phi_\sigma$, where $Z^\sigma$ is centred correctly. In the range of (a) $\Phi_\sigma=\sigma_j\Phi$, and $|\Phi_\sigma|\le A_0$ everywhere. By Lemma 1, applied to $f_\sigma$ and the path $(1-\sigma_j)\Phi$, (a) has probability at least $2p$ with $p=c_1e^{-C_1R}$ for large $n$. The constants depend on $f_0$ only, since $\int f_\sigma'^2\le2\int f_0'^2+2$. By Lemma 2, (b) fails with probability at most $Ce^{-c(A-A_0)^2}$. This is at most $p$ if $A^2=C_2R$ with $C_2$ large and $R\ge1$. Then the left side of (5) is $O(R)$ and (5) holds for large $R$. Fix such an $R$. So
$$
P_\sigma(G_j)\ge p>0\quad\text{for all }\sigma,\ j\text{ and all large }n, \tag{6}
$$
where $p$ depends on $f_0$ only and not on $\delta$.

### End of the proof of Theorem 1

Let $\mathcal P$ be the partition of the rule. It is a function of the sample. By Lemma 3 the left side of (4) is at least
$$
\frac{A_0^2}{20n}\sum_j2^{-M}\sum_\sigma P_\sigma(G_j,\ \mathcal P\text{ is bad for }\sigma_j\text{ at }j).
$$
Fix $j$ and the other signs. Let $P_\pm$ be the two laws. Since one of the two signs is bad at every sample, the mean over $\sigma_j$ is at least $\frac12\int_{G_j}\min(dP_+,dP_-)$. Let $\ell=dP_-/dP_+$. Then
$$
\mathbb E_+\ell^2=\Bigl(1+\int\frac{(f_--f_+)^2}{f_+}\Bigr)^n\le\exp\Bigl(\frac{4\cdot\frac23A_0^2}{\mathrm{lo}/2}\Bigr)=:e^{\theta}.
$$
With $k=2e^\theta/p\ge1$, $\mathbb E_+[\ell;\,\ell>k]\le e^\theta/k=\frac p2$. So by (6) $\mathbb E_+[\ell\mathbf 1_{G_j};\,\ell\le k]\ge\frac p2$, and $\min(1,\ell)\ge\ell/k$ if $\ell\le k$. Hence
$$\int_{G_j}\min(dP_+,dP_-)\ge\frac p{2k}=\frac{p^2}{4e^\theta}.$$
The left side of (4) is at least $\frac{A_0^2}{20n}\cdot M\cdot\frac{p^2}{8e^\theta}$. For large $n$, $M\ge|K|T/(4D)$ and $1/D\ge c\min(\delta^2,1)$. This is (4). $\square$

A rule with outside randomness changes nothing, since one can condition on it.

### Proof of Theorem 2

Let $f_0=c_0$ on the interval $I$. Let $\psi$ be continuous, zero outside $I$, with slopes $\lambda,-\lambda,-\lambda,\lambda$ on the four quarters of $I$. Then $\int\psi=0$. Replace $f_0$ by $f_1=f_0+\psi$ with $\lambda=c_1\delta$ and small $c_1$. Then $\|f_1-f_0\|_{H^1}\le\delta/2$. Repeat the proof for $f_1$ with $K$ the union of the middle halves of the four quarters, and with the units
$$
\text{length }\ell=\lambda^{-2/3}d,\qquad\text{height }\lambda\ell .
$$
Then $n(\lambda\ell)^2\ell=1$. So the noise has the same normalization, and the slope of $f_1$ is one in local units. In (3) one has $\lambda_0=\Lambda=1$ and no remainder. So $A_0=80$ and $R,p$ depend on $c_0$ and $\sup f_0$ only. The number of units $1/\ell$ still tends to infinity with $n$. The bumps have slopes at most $2A_0\lambda$. So $\int(f_\sigma'-f_1')^2\le8A_0^2\lambda^2|I|/D$, and this is at most $\delta^2/8$ for a **constant** $D$ if $c_1$ is small. The number of bumps is at least $c|I|/(D\ell)$. Each costs the rule $c/n$. So the excess is at least $cn^{-1}\lambda^{2/3}T=c'\delta^{2/3}n^{-2/3}$. $\square$

## 3. What a rule can do on small balls

**Theorem 3.** Let $f_0\in H^1[0,1]$ be a density that is not uniform. There are $C,\delta_0>0$ such that for $\delta\le\delta_0$:

1. There are histogram rules with $\displaystyle\limsup_n\sup_{\|f-f_0\|_{H^1}\le\delta}\frac{\mathbb E\|\hat H-f\|^2}{\mathbb EL_*(f)}\le1+C\delta^{1/3}$.
2. There are estimators $\hat s$ that are step functions with free heights and $\displaystyle\limsup_n\sup_{\|f-f_0\|_{H^1}\le\delta}\frac{\mathbb E\|\hat s-f\|^2}{\mathbb EL_*(f)}\le C\delta^{2/3}$.

So the constant in Theorem 1 must tend to zero with $\delta$. The statement is about histograms with empirical heights. It fails for step functions with any heights, already at a ratio below one. These rules use $f_0$ and $\delta$. Theorem 1 allows this too.

*Proof.* Let $Q_b$ be the mean over the cells of a grid of width about $b=\delta^{-2/3}d$. Let $\hat g=f_0+Q_b(\text{empirical})-Q_bf_0$. Its error is $(I-Q_b)(f_0-f)$ plus the noise of the cell means. So
$$\mathbb E\|\hat g-f\|^2\le b^2\delta^2+\frac2{nb}\le3\,\delta^{2/3}n^{-2/3}.$$
By Theorem 4 below $\mathbb EL_*(f)\ge cn^{-2/3}$ on the whole ball if $\delta_0$ is small. For 2 replace $f_0$ in $\hat g$ by its means over $n$ equal cells. The change is $O(1/n)$ in norm. For 1 fit the histogram to $\hat g$ and use (8) below. The ratio is at most $(1+C\delta^{1/3})^2$. $\square$

## 4. A uniform lower bound for the oracle

**Theorem 4.** For all $\Gamma,\eta>0$ there are $c>0$ and $n_0$ such that $\mathbb EL_*(f)\ge cn^{-2/3}$ for all $n\ge n_0$ and all densities $f\in H^1[0,1]$ with $\int f'^2\le\Gamma$ and $\sup f\ge1+\eta$.

*Proof.* There is a point with $f\le1$. So there is an interval $[y,z]$, or $[z,y]$, with $f(y)=1$, $f(z)=\sup f$ and $f\ge1$ between them. Its length is at least $\eta^2/\Gamma$. Take the grid cells $I_i$ of width $d$ inside it, with $\mu_i$ the mean of $f$ over $I_i$ and $\Delta_i=\mu_{i+1}-\mu_i$. For large $n$, $\sum|\Delta_i|\ge\frac\eta2$. Also $|\Delta_i|^2\le2d\int_{J_i}f'^2$ with $J_i=I_i\cup I_{i+1}$, so $\sum\Delta_i^2\le4\Gamma d$. Call $i$ *large* if $|\Delta_i|\ge\frac{\eta d}4$. The others contribute at most $\frac\eta4$ to $\sum|\Delta_i|$. By Cauchy–Schwarz there are at least $q/d$ large indices, $q=\eta^2/(64\Gamma)$.

Keep every fourth large index. Join neighbours to disjoint pairs $(i,i')$. For large $n$ at least $q/(16d)$ pairs have $J_i\cup J_{i'}$ in an interval of length $Wd$, with $W$ a constant that depends on $q$ only. The gap between $J_i$ and $J_{i'}$ is at least $2d$.

Consider such a pair and any partition with histogram $H$.

* If no knot is inside $J_i$, then $H$ is constant there and $n\int_{J_i}(H-f)^2\ge n\frac d2\Delta_i^2\ge\frac{\eta^2}{32}$. The same holds for $J_{i'}$.
* Otherwise there are knots $s\in J_i$ and $t\in J_{i'}$. The integral of $H-f$ from $s$ to $t$ is $(P_n-F)[s,t)$. By Cauchy–Schwarz $n\int_s^t(H-f)^2\ge(Z(t)-Z(s))^2/W$, in local units.

Let the event be that $Z$ varies by at most one on $J_i$ and on $J_{i'}$ and increases by at least three over the gap. By Lemma 1 with $\mathrm{lo}=1$ its probability is at least $p(\Gamma,W)>0$. (There are finitely many positions up to a small shift.) On it $Z(t)-Z(s)\ge1$. So the loss on this pair is at least $\min(\frac{\eta^2}{32},\frac1W)\frac1n$, for all partitions at once. Add the pairs and take expectations. $\square$

There is no assumption on zeros, and the constants depend on $\Gamma$ and $\eta$ only.

## 5. Uniform sharpness

A **fit** to a pilot $\hat g$ is a histogram with $\|\hat H-\hat g\|^2\le\inf_H\|H-\hat g\|^2+\tau_n$. Here $n^{2/3}\tau_n\to0$. The triangle inequality gives, at every sample,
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

2. The selection lemma ([general pilots, section 4](general-pilots.md#4-choosing-the-pilot-from-the-same-sample), `cv_risk`) gives $\mathbb E\|\hat g-f\|^2\le4\min_bM_b(f)+C\frac{\log n}n$, where $M_b(f)\le\mathrm{dist}(f,S_b)^2+\frac4{nb}$. The constant $C$ depends on $f$ through $\sup f$ and $\|f\|_2$ only. Both are bounded by (F). Take $b$ dyadic in $[Bd,2Bd]$. Then $n^{2/3}\min_bM_b\le4B^2\sup_{\mathcal F}(\mathrm{dist}(f,S_b)/b)^2+\frac4B$. Let $n\to\infty$ and then $B\to\infty$.

3. $f\mapsto\int f'^2$ and $f\mapsto\sup f$ are continuous on $H^1$. A density with $\sup f\le1$ is uniform. This gives (F). For (A) compare $f$ with its interpolant at the nodes. Its slope is the cell mean $Q_bf'$. By Poincaré's inequality on the cells $\mathrm{dist}(f,S_b)\le b\|f'-Q_bf'\|_2$. The maps $I-Q_b$ are contractions of $L^2$ that tend to zero at every point. So they tend to zero uniformly on the compact set $\{f':f\in\mathcal K\}$.

4. $\mathrm{dist}(f,S_b)\le b\|f'\|_2$. With $b\approx d$ the pilot has risk at most $C(\Gamma)n^{-2/3}$. Use (8) and Theorem 4. $\square$

So on a ball that stays away from the uniform density the ratio is bounded and does not tend to one. This also answers question (b) of Task 1 in [handoff-parallel.md](handoff-parallel.md) for the order.

**Corollary (continuous convergence).** If $f_n\to f$ in $H^1$ and $f$ is not uniform, then the ratio at $(n,f_n)$ tends to one. The set $\{f_n\}\cup\{f\}$ is compact, up to finitely many terms.

*Which steps of the Lean proofs use a fixed $f$.* None matter for Theorem 5, because `oracle_tendsto` is not used. A uniform version of `oracle_tendsto` itself is a different statement. Its proof uses differentiability of $f$ at almost every point (Lemma 12 of [sharp-risk-lean.md](sharp-risk-lean.md)). For $f_n\to f$ one would replace this by $\frac1H\int_Q|f_n'-f'(x)|^2\to0$ in measure, which follows from convergence in $L^2$, and by Pratt's lemma. I expect it to hold but have not checked the details.

## 6. Is there a characterization?

**Compactness is not necessary for the spline.** Let $\zeta>0$ be small and
$$
f_k(x)=\tfrac12+x+\frac\zeta{\sqrt k}\sum_{i=k+1}^{2k}2^{-i}\sin(2\pi2^ix).
$$
The derivatives minus one are orthogonal sums of norm $\sqrt2\,\pi\zeta$ and tend weakly to zero. So $\{f_k\}$ is not relatively compact in $H^1$. (F) holds. For $b=2^{-l}$ the distance of $2^{-i}\sin(2\pi2^ix)$ from $S_b$ is at most $C2^{i-2l}$ if $i\le l$ and at most $2^{-i}$ if $i>l$. The sum over $i$ is at most $C2^{-l}$. So $\mathrm{dist}(f_k,S_b)\le C\zeta k^{-1/2}b$ for **all** $b$. For the finitely many small $k$ the ratio $\mathrm{dist}/b$ tends to zero for each. So (A) holds, and by Theorem 5 the rule is uniformly sharp on $\{f_k\}$. The reason is that a density may lose energy to small scales, as long as no single scale gets a fixed share.

**(A) is the right condition for the pilot.** *Under (F), (A) holds if and only if* $\sup_{\mathcal F}n^{2/3}\mathbb E\|\hat g-f\|^2\to0$ *for the cross-validated spline.* One direction is in the proof of Theorem 5. For the other let $b_k\to0$ be dyadic and $f_k\in\mathcal F$ with $\mathrm{dist}(f_k,S_{b_k})\ge\kappa b_k$. The spaces are nested, so the same bound holds for all coarser grids. The variance of the projection on $S_b$ is at least $(\frac1{8b}-\sup f)/n$. For $n\approx b_k^{-3}$ this gives $M_b(f_k)\ge cn^{-2/3}$ for all dyadic $b$. The realized losses satisfy $\mathbb E(L_b-M_b)^2\le CM_b/n$. So all $O(\log n)$ of them are at least $\frac12M_b$ with probability tending to one, and the selected one is too. $\square$

I have not proved that the *histogram* then fails to be uniformly sharp. A pilot error of order $n^{-1/3}$ could be harmless for the choice of the partition.

**(A) is not necessary for other rules.** Let $g_k(x)=\frac12+x+\zeta k^{-1}\sin(2\pi kx)$ for $k=2^i$, and let $g_\infty=\frac12+x$. On a cell of width $\frac1k$ the squared distance of the sine from linear functions is $\frac1k(\frac12-\frac3{\pi^2})>0$. So (A) fails. But a rule can test. Let $\hat g$ minimize $\|g\|^2-2P_ng$ over $g_\infty$ and the $g_k$ with $k\le n^{0.4}$. By Bernstein's inequality $\mathbb E\|\hat g-f\|^2\le C(\min_g\|g-f\|^2+\frac{\log n}n)$ over this list. For $k>n^{0.4}$, $\|g_k-g_\infty\|^2\le Cn^{-0.8}$. So the pilot risk is $o(n^{-2/3})$ uniformly, and Theorem 5.1 gives a uniformly sharp rule. The set is not relatively compact. So "uniformly sharp for some rule if and only if relatively compact" is false.

**Uniformly integrable $f'^2$ is not sufficient.** The densities in the proof of Theorem 1 have $|f_\sigma'-f_0'|\le2A_0$. Take the union over $n$ of these finite sets, with $\delta$ fixed. Then $f'^2$ is uniformly integrable, and every rule fails.

**The natural conjecture** is that under (F) some rule is uniformly sharp on $\mathcal F$ if and only if some estimator has $\sup_{\mathcal F}n^{2/3}\mathbb E\|\hat g-f\|^2\to0$. Theorem 5.1 is one direction. The other direction is open.

## 7. Check: attempts to refute the proof

* *The numbers in Lemma 3.* They only need $2\nu_->\nu_++\nu_-$ with room for the errors, that is $\nu_->\nu_+$. The room is $0.3A_0$, and the proof uses $0.2A_0$. The first version used $A_0=40\Lambda$ and left a margin of $0.0001A_0$.
* *Very short bins.* The charge of a bin is not bounded if its length tends to zero. New bins have length at least $\frac18$. Old bins enter only through (2) and through the bias, never through their charges.
* *Partitions with short bins that imitate $-\varphi$.* The event allows a noise error $\varepsilon$, so such a partition may have small loss for the sign $-$. This does not matter. (2) holds for all functions.
* *Long bins.* The first version had spikes in $f$ next to each bump to force knots there. The charge of a long bin is then controlled only up to a factor $\log\log D$, and $c$ becomes $\delta^2/\log\log(1/\delta)$. The slope of $f_0$ repairs this. A long bin is cut in the middle and loses bias of order $a^3$ against a charge of order $a^{1/2}$.
* *Circular constants.* $R$ must be large given $A$, and $A$ must be large given $p(R)$. Moment bounds in Lemma 2 would fail here, because $p$ is exponentially small in $R$. With the exponential bound $A^2\sim R$, and (5) needs $A^2\ll R^{5/2}$.
* *Several bumps in one bin.* All windows in $J$ are changed at the same time. Every piece is assigned once, and badness is a property of the old $H$ on $[0,2]$. So there is no order of the changes and no double count.
* *Dependence between windows.* It is not used. Only expectations are added.
* *Does the rule learn the signs from other data?* The bound on $\int\min(dP_+,dP_-)$ is for the laws of the full sample.
* *Is the ratio large only because $\mathbb EL_*$ is small?* No. $\mathbb EL_*(f)$ is of order $n^{-2/3}$ on the family, by Theorem 4 and the grid.
* *Consistency with the sharp theorem.* For fixed $f$ the ratio tends to one. In Theorem 1 the density depends on $n$.

*Numbers.* A local step check with random margins and random errors of size $\varepsilon$ (40 draws for each of four settings) gave new local losses whose square roots were at most $\nu_\pm A_0+2|\lambda|+4\varepsilon$ in all cases.

The Gaussian model was simulated with slope one and density one, bumps $\pm\varphi$ of period $P$ side by side, and slope $\kappa$ of the bumps. The rule is the best one for this prior: the histogram fitted to the posterior mean. It is optimal because $\|H-f\|^2-\|f\|^2$ is affine in $f$. The table shows its mean loss divided by the oracle's (600 runs of length 96, standard errors at most $0.004$).

| $\kappa^2$ | $P=4$ | $P=8$ | $P=12$ | $P=16$ |
|---|---|---|---|---|
| 0.0039 | 1.004 | 1.010 | 1.014 | 1.015 |
| 0.0156 | 1.015 | 1.035 | 1.038 | 1.026 |
| 0.0625 | 1.056 | 1.096 | 1.053 | 1.010 |
| 0.125 | 1.101 | 1.121 | 1.027 | 1.001 |

For steeper bumps the largest value found was $1.40$, for $P=2$, $\kappa=2$ (250 runs of length 64). So the effect is visible and not only a small constant from the proof. The proof's constant is astronomically small. The largest entry in each row, divided by $\kappa^2$, grows from about $1$ to about $3.7$ as $\kappa$ decreases. So wide flat bumps are better for small $\delta$. These data do not determine an exponent. Programs: not kept in the repository.

## 8. Quoted results and weak points

*Quoted.* The invariance principle for multinomial counts, the Cameron–Martin formula and the small ball bound, Ottaviani, Bernstein and Dvoretzky–Kiefer–Wolfowitz. From the repository: the selection lemma (`cv_risk`). Its Lean statement has a constant that depends on $f$. The Lean proof gives $2+7C$ with $C=|E|+1$ and $E$ an explicit function (`KerData.errConst`) of a bound for $f$, of $\int f^2$ and of the two kernel constants. So the constant is uniform under (F).

*Weakest points.* Part (iii) of Lemma 3 with the choice of constants (5) is the place where an error is most likely. Lemmas 1 and 2 are standard but only sketched, with uniformity in $f$ and $x$.

*Open.*

1. The order of the best constant for small $\delta$: between $\delta^2$ and $\delta^{1/3}$, and between $\delta^{2/3}$ and $\delta^{1/3}$ if $f_0$ has a flat piece.
2. Whether a uniformly sharp rule on $\mathcal F$ implies a uniformly good estimator, and whether the spline's histogram fails when (A) fails.
3. The value of the largest ratio over a large ball.
4. A uniform version of `oracle_tendsto`.

## 9. What a Lean version would need

*Part 2 is the cheaper one.* It needs no Brownian motion if Lemma 1 is replaced by a direct bound for one event.

1. `cv_risk` with one constant for all $f$ with $\sup f\le S$. This is a change of quantifiers in `linPilot_error`, `cv_risk_table` and `cv_risk`. The constant is explicit in the proof.
2. Theorem 4. The event concerns counts in a window with a bounded number of units. `lin_block` in [Positive.lean](../lean/SharpRisk/Positive.lean) treats a similar event for one density. The new part is the choice of the pairs and the uniform lower bound of the probability.
3. (8) and the assembly. `PilotNear.attain_err` is (7).
4. For compact sets: $\sup_{\mathcal K}\|f'-Q_bf'\|\to0$. A statement along a sequence $f_n\to f$ in $H^1$ avoids compactness and is probably the best form.

*Part 1* needs in addition Lemma 2 or a weaker growth bound, the event (a) near a given path, and the product likelihood ratio. A growth bound with exponential tails is essential for the constants above.
