# Kernel pilots for densities with jumps

*By an AI agent. Written proof, given the results of [limit-law.md](limit-law.md) = [LL] quoted below. Lean proves the order of the loss by a shorter argument (section 9), not the constants. [Refereed](../reviews/pilot-jumps-referee.md) by a second agent: correct after small repairs. The repairs are made here, and the referee has not reread them. The value of $c_1$ is from simulation.*

The oracle's loss does not see jumps to first order, only slopes: an edge at each jump costs order $\frac1n$. A histogram that is fitted to a kernel estimate sees jumps first and slopes later.

## 1. Result

**Setting.** $f$ is a density on $[0,1]$ with points $0<\theta_1<\dots<\theta_k<1$ such that $f\in H^1$ on each of the $k+1$ closed pieces. $\Delta_j=f(\theta_j+)-f(\theta_j-)$ and $S=\sum_j\Delta_j^2$. $g=g_b$ is the Gaussian kernel estimate with bandwidth $b$, reflected at $0$ and $1$. $H_g$ is a histogram of the same sample, with free edges in $[0,1]$, that minimizes $\int(H-g)^2$. An observation at an edge may be counted in either bin. Then a minimizer exists, and there is a measurable choice (report, finding 3). $\varphi,\Phi$ are the standard normal density and distribution function.

> **Theorem 1.** There is a constant $c_1>0$ that depends on the kernel only, such that with
> $$c_2=\tfrac12\,\Phi^{-1}\bigl(\tfrac34\bigr)=0.3372\ldots$$
> the following holds. Let $b\to0$ and $b\ge n^{-1+\delta}$ for some $\delta>0$. If $S=0$ let also $nb^3\to0$. Then
> $$\mathbb E\|H_g-f\|^2=(1+o(1))\Bigl(\frac{c_1}{nb}+c_2\,b\,S\Bigr).$$

*Corollary.* Let $S>0$.

* For $b=\beta n^{-1/2}$: $\ \sqrt n\,\mathbb E\|H_g-f\|^2\to\dfrac{c_1}\beta+c_2\beta S$. The slopes of $f$ do not occur.
* No bandwidth in the range of the theorem does better than $(2+o(1))\sqrt{c_1c_2S/n}$. **So one jump changes the rate to $n^{-1/2}$.** The oracle has order at most $n^{-2/3}$ for the same $f$: put edges at the jumps and use $n^{1/3}$ equal bins on each piece. (If $f$ is constant on every piece, the oracle has order $\frac1n$.)

*Reading.* $\frac{c_1}{nb}$ is the price of following the noise of the pilot. $c_2bS$ is the price of **one bad bin at each jump**. The pilot turns the jump into a ramp of width $b$. The fit puts a bin across it, from $\theta_j-z_0b$ to $\theta_j+z_0b$ with $z_0=\Phi^{-1}(\frac34)$. So its edges are where the ramp has done $\frac14$ and $\frac34$ of its way. (The position of the edges is proved if $nb^2$ is bounded below. For smaller $b$ the jump term is of lower order, and the proof says nothing about them.)

*Pilots that are good enough.* If the oracle's risk has the exact order $n^{-2/3}$, then $H_g$ has the same risk to first order for every pilot with $\mathbb E\|g-f\|^2=o(n^{-2/3})$. The reason holds for every $f\in L^2$: $\|H_g-f\|\le\|H-f\|+2\|g-f\|$ for every histogram $H$, since $\|H_g-g\|\le\|H-g\|$.

## 2. The problem at one jump

Let $J(s,t)$ be the squared distance of $\Phi$ from the step function that is $0$ on $(-\infty,-s)$, $\frac t{s+t}$ on $(-s,t)$ and $1$ on $(t,\infty)$. This is the fit without noise to the smoothed unit step, with edges at $-s$ and $t$: the bin across the jump has the true mean as its height.

**Lemma 1.** $J$ has a unique minimum over $s,t\ge0$, at $s=t=z_0$. For $s_i,t_i\in[0,\infty]$ with $J(s_i,t_i)\to\min J$ we have $s_i,t_i\to z_0$.

*Proof.* Let $q(s)=\int_0^s(\Phi-\frac12)$. As $\Phi-\frac12$ is odd, $\int_{-s}^0\Phi=\frac s2-q(s)$ and $\int_0^t\Phi=\frac t2+q(t)$. Put $p=\frac t{s+t}$. Then for $s,t>0$
$$
J(s,t)-J(0,0)=p^2s-2p\Bigl(\frac s2-q(s)\Bigr)+(p^2-1)t+2(1-p)\Bigl(\frac t2+q(t)\Bigr)
=-\frac{st}{s+t}+\frac{2t\,q(s)+2s\,q(t)}{s+t}.
$$
With $k(s)=\frac12-\frac{2q(s)}s$ this is
$$
J(0,0)-J(s,t)=\frac{k(s)+k(t)}{\frac1s+\frac1t}\le\max\{s\,k(s),\,t\,k(t)\}.
$$
(A mediant is at most the larger of the two fractions.) $s\,k(s)=\frac s2-2q(s)$ is strictly concave, with derivative $\frac12-2(\Phi(s)-\frac12)$. So its only maximum is at $\Phi(s)=\frac34$. The maximum is positive. Equality in the mediant needs $s\,k(s)=t\,k(t)$, so $s=t=z_0$. If $s\to0$ or $t\to0$ then $J(0,0)-J\to0$ or less. If $s\to\infty$ with $t$ bounded, then $k(s)\to-\frac12$, $\frac1s\to0$, and the right side tends to $t(k(t)-\frac12)=-2q(t)\le0$. If both tend to infinity it is negative. This gives the last claim. $\square$

Write $w_0=\min J=J(0,0)-\frac{z_0}2+2q(z_0)$. Here $J(0,0)=(\sqrt2-1)/\sqrt\pi\approx0.2337$ and $w_0\approx0.0714$. The loss of the best step function against the unit step itself is $s\,p^2+t\,(1-p)^2=\frac{z_0}2=c_2$ at $s=t=z_0$.

*Remark.* Only this was used of $\Phi$: it is the distribution function of a symmetric law with a positive density and a finite first absolute moment. So for other such kernels the value of $c_2$ is half the upper quartile. This is about the problem of this section only. Theorem 1 is proved for the Gaussian kernel.

**Lemma 2 (windows).** For $R>1$ let $\mathcal A_R$ be the set of the following functions $a'$ on $(-R,R)$, with $0\le s\le s_1\le R$, $0\le t\le t_1\le R$ and real constants $c,c'$:

1. $c$ on $(-R,-s_1)$, $0$ on $(-s_1,-s)$, $\frac t{s+t}$ on $(-s,t)$, $1$ on $(t,t_1)$, $c'$ on $(t_1,R)$,
2. $c$ on $(-R,t)$, $1$ on $(t,t_1)$, $c'$ on $(t_1,R)$, and its mirror image,
3. a constant on $(-R,R)$.

Let $w_R=\inf_{\mathcal A_R}\int_{-R}^R(a'-\Phi)^2$. Then $w_R\to w_0$. If $a'_R\in\mathcal A_R$ has integral at most $w_R+\epsilon_R$, $\epsilon_R\to0$, then for large $R$ it is of kind 1, $s,t\to z_0$, and $\int_{-R}^R(a_R'-\mathbf 1_{(0,\infty)})^2\to c_2$.

*Proof.* $w_R\le w_0$: take $s=t=z_0$, $s_1=t_1=R$. For the lower bound consider $a'_R$ with bounded integral.

*An end part.* Its cost is $\int_{-R}^{-s_1}(c-\Phi)^2$, and with $c=0$ it would be $\int_{-R}^{-s_1}\Phi^2$. The cost is smaller by at most
$$\delta_R:=\sup\int_{-R}^{-s_1}\{\Phi^2-(c-\Phi)^2\}.$$
If $s_1>R/2$ this is at most $\int_{-\infty}^{-R/2}\Phi^2$. If $s_1\le R/2$ then boundedness on $(-R,-R/2)$ gives $|c|\le CR^{-1/2}$, and the difference is $2c\int\Phi-c^2(R-s_1)\le CR^{-1/2}$. So $\delta_R\to0$.

*Kind 1.* The integral is at least $J(s,t)-2\delta_R-2\int_R^\infty(1-\Phi)^2$. *Kind 2.* As before $|c|\le CR^{-1/2}$. So the lower limit is at least $\inf_t\{\int_{-\infty}^t\Phi^2+\int_t^\infty(1-\Phi)^2\}=J(0,0)>w_0$. *Kind 3.* The integral is at least $\frac R{10}$ for large $R$. This and Lemma 1 give $w_R\to w_0$, kind 1 and $s,t\to z_0$. Then both end parts together save nothing in the limit: $c^2(R-s_1)-2c\int_{-R}^{-s_1}\Phi\to0$, and the second term tends to $0$ as well (if $s_1>R/2$ use $2|c|\int_{-\infty}^{-s_1}\Phi\le c\,^2(R-s_1)/2+2\int_{-\infty}^{-R/2}\Phi^2$). So $c^2(R-s_1)\to0$, the same on the right, and the distance from the unit step tends to $\frac{z_0}2=c_2$. $\square$

## 3. The problem without a jump

**The Brownian problem** ([LL], section 2, with $\mu=0$). $W$ is a two-sided Brownian motion and $\xi=(\varphi*W)'$, a stationary Gaussian process with $\mathbb E\xi^2=\frac1{2\sqrt\pi}$. For a finite partition $P$ of $[p,q]$ let $V(P)=\int_p^q(\Pi_PW'-\xi)^2$, where $\Pi_PW'$ is $\Delta W/h$ on each bin. Almost surely there is exactly one ground state curve $u$ on $\mathbb R$ [LL, Theorem 3 and Proposition 8]. It has knots $K$, unbounded in both directions, and $\int_p^q(u'-\xi)^2\le V(P)$ for $p<q$ in $K$ and all $P$. $u'-\xi$ is stationary. Put
$$
v=\mathbb E\int_0^1(u'-\xi)^2,\qquad c_1=\mathbb E\int_0^1u'^2,\qquad V_L=\inf_PV(P)\text{ on }[0,L].
$$
$\mathbb EV_{L+L'}\le\mathbb EV_L+\mathbb EV_{L'}$, so $v'=\lim\mathbb EV_L/L$ exists.

**Lemma 3.** $v'\le v$.

*Proof.* Only $u$ is unique, not its knot set. Take $K=\{W=u\}$. This is closed and a function of $(W,u)$, so it is stationary. It has the ground state property too: let $p<q$ be in $\{W=u\}$, and let $a\le p$, $b'\ge q$ be the nearest points of the old knot set. If $p$ is not an old knot, then $u$ is affine on $[a,p]$ and equals $W$ at both ends. So the bin $[a,p]$ has slope $u'$. The same holds for $[q,b']$. Add these two bins to a partition $P$ of $[p,q]$ and compare on $[a,b']$. Their costs cancel.

Let $v<\infty$. Let $p$ be the first knot in $[1,\infty)$ and $q$ the last in $(-\infty,L-1]$. If $p\le\eta L$ and $q\ge(1-\eta)L$, take the knots of $u$ in $[p,q]$, or a finite set of them with nearly the same cost [LL, section 2, Facts], and cut $[0,p]$ and $[q,L]$ into bins of lengths in $[1,2)$. This costs at most $\int_0^L(u'-\xi)^2+\epsilon+\sum$, where the sum over the outer bins is at most a sum of $2\eta L+2$ stationary variables $\sup(\Delta W/h-\xi)^2$ with bounded moments. Otherwise use bins of length about $1$ on $[0,L]$. Their cost divided by $L$ is bounded in $L^2$. The probability of this case tends to $0$ as $L\to\infty$, since $K$ is stationary and unbounded. Divide by $L$, let $L\to\infty$, then $\eta\to0$. $\square$

**The sample.** Let $f(x)=\varrho>0$, $x\ne\theta_j$, $f$ continuous at $x$ and let $x$ be a Lebesgue point of $f'^2$. Put $y=x+br$ and
$$
W_n(r)=\sqrt{\frac n{b\varrho}}\,\bigl\{(F_n-F)(x+br)-(F_n-F)(x)\bigr\}.
$$
If $nb^3\to0$ then $W_n\to W$ in law, locally uniformly, and
$$
\sqrt{\frac{nb}\varrho}\,(g-f)(x+b\,\cdot)\to\xi,\qquad\sqrt{\frac{nb}\varrho}\,(H-f)(x+b\,\cdot)=\Pi W_n'+o(1) \tag{3.1}
$$
jointly, where the errors are additive, and the error comes from $|f(y)-f(x)|\le Cb^{1/2}(\int_{|z-x|\le Rb}f'^2)^{1/2}\le C_xb$ on bounded sets of $r$, and $\sqrt{nb}\,b\to0$. So
$$
nb\int(H-g)^2dy\ \text{ over a set in the variable }y=x+br\ \text{ is }\ b\varrho\int(u_n'-\xi_n)^2dr, \tag{3.2}
$$
with $u_n'=\sqrt{nb/\varrho}\,(H-f)(x+b\,\cdot)=\Pi W_n'+o(1)$ and $\xi_n=\sqrt{nb/\varrho}\,(g-f)(x+b\,\cdot)$. This is an identity.

**Lemma 4 (local limit).** Let $nb^2$ be bounded. (If $S=0$ it is enough that $nb^3\to0$.) Let $G\subset[0,1]$ be a compact set of positive measure, at positive distance from the $\theta_j$, $0$ and $1$, that satisfies the conditions of [LL, (3.2)]. Let $x$ be uniform on $G$ and independent of the sample, and let $u_n$ be the curve with $u_n'=\sqrt{nb/\varrho}\,(H_g-f)(x+b\,\cdot)$, equal to $W_n$ at the knots. Then $(x,W_n,\xi_n,u_n)$ converges in law to $(x,W,\xi,u)$, locally uniformly, with $u_n'\to u'$ weakly in $L^2_{loc}$. $x$ and $W$ are independent and $u$ is the ground state curve of $W$.

*Proof.* This is [LL, Proposition 7] for $K=0$, after the change of units $t=\varrho r$ there (see (4.1) there). There $f\in H^1[0,1]$. I list where this is used.

* *Energy* [LL, Lemma 5]. Only $\mathbb E\,n\|H_g-g\|^2\le C/b$ is needed here, since $x$ and the sample are random together. It is Lemma 5 below, as $nb^2$ is bounded.
* *Means.* In [LL] $x$ has the law $P(\cdot|G)$ and the path of the sample is fixed. Here $x$ is uniform on $G$ and random together with the sample. The two laws of $x$ have bounded continuous densities against each other on $G$, and all limits there are joint with $x$. The averages (H) are replaced by expectations. [LL, (3.3)] becomes a bound for the mean and is used through Fubini and Markov.
* *Near $x$.* $G$ has positive distance from the jumps, and the kernel is Gaussian. So the jumps change $k_b*f$ near $G$ by $O(e^{-c/b^2})$.
* *Gaps between knots* [LL, Lemma 6]. A bin $[l,r)$ that covers $[x+R\tfrac b\varrho,x+2R\tfrac b\varrho]$ may end near a jump. This matters only in the bias part of the two remaining pieces. Take $h_1$ there smaller than half the distance from $G$ to the jumps. If $S=0$ then $f\in H^1[0,1]$ and the original bound applies. Let $S>0$, so $b\le Cn^{-1/2}$. If $|l-x|\le h_1$, the original bound writes $f(y)-f(y-z)$ as an integral of $f'$. For $|z|$ larger than half the distance to the jumps use $|f|\le C$ instead. This adds at most $Cn\,e^{-c/b^2}/(Rb)\to0$ to the loss. If $|l-x|>h_1$, the remaining piece $[l,l')$ has length at least $h_1/2$. Its bias part is
$$\frac{n\bigl(\int_l^{l'}(k_b*f-f)\bigr)^2}{|l'-l|}\le\frac{2n(Cb)^2}{h_1}\le C_G ,$$
because $|\int_l^{l'}(k_b*f-f)|\le\int\varphi_b(z)|z|\,dz\cdot2\sup f$. This is bounded independently of $R$, as in the original proof.
* *The rest* (steps 1 to 5 of Proposition 7) concerns windows around $x$ only. $\square$

**Lemma 5 (energy).** $\mathbb E\|H_g-g\|^2+\mathbb E\|g-f\|^2\le C_f\bigl(\frac1{nb}+bS+b^2\bigr)$.

*Proof.* $\int\operatorname{Var}g\le\frac C{nb}$. The function $f$, extended evenly by reflection, is a function with jumps plus a function with derivative in $L^2$. So $\|k_b*f-f\|^2\le C(bS+b^2\|f'\|^2)$. For $H_g$ compare with $\lceil\frac1b\rceil$ equal bins. Their noise has mean at most $\sum_J\frac{nP(J)}{n^2|J|}\le\frac2{nb}$, and their bias is at most $C(bS+b^2\|f'\|^2)$. $\square$

## 4. Upper bound for the value

**Lemma 6.** If $nb^3\to0$, $\ \mathbb E\|H_g-g\|^2\le\frac{v'+o(1)}{nb}+(w_0+o(1))\,b\,S$. In general $\mathbb E\|H_g-g\|^2\le\frac C{nb}+(w_0+o(1))\,bS+Cb^2$.

*Proof.* Compare with this partition. At each jump take the edges $\theta_j\pm z_0b$ and $\theta_j\pm Rb$. Cut the rest into *cells* of length $Lb$ (at most $2k+2$ of them have lengths between $Lb$ and $2Lb$). All ends of cells are edges, and in each cell choose the best of finitely many partitions, those of a fixed list $P_1,\dots,P_N$ of finite partitions of $[0,L]$, scaled. $P_1$ consists of bins of length $1$, $L$ an integer.

*At a jump.* On $|y-\theta_j|\le Rb$ the mean of $g$ is $f(\theta_j-)+\Delta_j\Phi(\frac{y-\theta_j}b)+o(1)$, and the mean heights of the three bins are $f(\theta_j-)$, the average of the two values, and $f(\theta_j+)$, up to $o(1)$. So the bias part is at most $b\Delta_j^2w_0+o(b)$ for fixed $R$. The noise of $g$ on this set and of the three bins adds at most $\frac{C_R}n$ in the mean, which is $o(\frac1{nb})$. A cross term between bias and noise has mean zero.

*In the cells.* Let $x$ be uniform on $[0,1]$ and look at $nb\,\mathbb E$ of the cost of its cell, divided by its length. For almost every $x$ with $f(x)>0$ the upper limit is at most $f(x)\,\mathbb E\min_iV(P_i)/L$, by (3.1) and (3.2). (The position of $x$ in its cell does not matter: the limit is stationary, and the convergence is uniform over the positions by compactness.) Call the quantity $D_n(x)$. The costs are at most those of $P_1$, for which bias and noise are uncorrelated. So $0\le D_n\le a_n+\beta_n$, where $a_n$ is $C$ times local averages of $f$, and $\beta_n$ is $nb$ times the local bias of $P_1$. $a_n\to Cf$ in $L^1$, and almost everywhere along a subsequence. Fatou's lemma for $a_n-(D_n-\beta_n)\ge0$ gives
$$
\limsup\int D_n\le\int\limsup(D_n-\beta_n)+\limsup\int\beta_n\le\int\limsup D_n+\limsup\int\beta_n .
$$
Where $f(x)=0$ we have $D_n-\beta_n\le a_n\to0$. The bias adds in total $\int\beta_n\le nb\cdot C(b^2+bSe^{-cR^2})$. The at most $2k+2$ longer cells get bins with lengths in $[b,2b)$, which cost $O(\frac Ln)$ in noise. So the sum of all cells, times $nb$, is at most $\mathbb E\min_iV(P_i)/L+o(1)+C\,nb^2Se^{-cR^2}$. Let $n\to\infty$, then $N\to\infty$ along a list that is dense, then $L\to\infty$ and $R\to\infty$.

*In general* use $P_1$ with $L=1$ in all cells and Lemma 5 for their bias, again with the factor $e^{-cR^2}$ for the part of the jumps. $\square$

## 5. Lower bound at a jump

**Lemma 7.** Let $nb\to\infty$, $b\to0$, and let $Y_j=\frac1b\int_{|y-\theta_j|\le Rb}(H_g-g)^2$. Then $\liminf\mathbb EY_j\ge\Delta_j^2w_R$. More precisely, from every subsequence one can choose a further one on which, almost surely for a suitable coupling, the following holds. Along every subsequence on which $Y_j$ is bounded, $a_n'=H_g(\theta_j+b\,\cdot)$ has weak limits $a'$ in $L^2(-R,R)$, each of the form $f(\theta_j-)+\Delta_j\,\tilde a'$ with $\tilde a'$ as in Lemma 2.

*Proof.* Let $F^\circ(r)=f(\theta_j-)r$ for $r<0$ and $f(\theta_j+)r$ for $r>0$. Put $A(y)=\int_0^yH_g$ and $a_n(r)=\frac1b\{A(\theta_j+br)-F(\theta_j)\}$. At a knot $A$ is $F_n$, up to $\frac1n$. On $|r|\le R$, $\frac1b|(F_n-F)(\theta_j+br)-(F_n-F)(\theta_j)|$ has a supremum of order $(nb)^{-1/2}$. And $\frac1b|(F_n-F)(\theta_j)|=O_P(n^{-1/2}b^{-1})$, which need not be small if $nb^2$ is bounded. So subtract $F_n(\theta_j)$ in place of $F(\theta_j)$. Then $a_n=F^\circ+o(1)$ at the knots, uniformly, in probability, and $g(\theta_j+b\,\cdot)\to f(\theta_j-)+\Delta_j\Phi$ in $L^2(-R,R)$ in probability. Take a subsequence on which both hold almost surely.

Let $\liminf Y_j<\infty$. Along a subsequence $a_n'$ is bounded in $L^2(-R,R)$ and converges weakly, and the closed knot sets in $[-R,R]$ converge to a closed set $K$. If $K=\varnothing$ then $a'$ is constant, kind 3. Otherwise $a_n\to a$ uniformly, $a=F^\circ$ on $K$, and $a$ is affine off $K$. Between the first and the last point of $K\cap[-R,0]$ we have $a'=f(\theta_j-)$ almost everywhere: on $K$ because $a-F^\circ$ vanishes there, in the gaps because $F^\circ$ is linear. The same holds on $[0,R]$. A gap $(-s,t)$ around $0$ with both ends in $K$ has the slope $(f(\theta_j-)s+f(\theta_j+)t)/(s+t)$. (If $0\in K$, $s=t=0$.) On the parts beyond the first and the last point of $K$ the slope is constant. So $a'$ is of one of the three kinds. By weak lower semicontinuity $\liminf Y_j\ge\int(a'-f(\theta_j-)-\Delta_j\Phi)^2\ge\Delta_j^2w_R$. Fatou's lemma gives the claim for the mean. $\square$

## 6. Proof of Theorem 1

By subsequences let $nb^2\to\lambda\in[0,\infty]$. Zones $\{|y-\theta_j|\le Rb\}$ are disjoint for large $n$.

### 6.1 $\lambda<\infty$, or $S=0$

Then $nb^3\to0$. (If $S=0$, terms with $\lambda S$ are $0$ below, also for $\lambda=\infty$.) All integrals are multiplied by $nb$. By Lemma 6
$$
\limsup nb\,\mathbb E\|H_g-g\|^2\le v'+\lambda w_0S. \tag{6.1}
$$

*Below, away from jumps.* Let $G$ and $x$ be as in Lemma 4, and
$$
Y_n=f(x)\int_0^1(u_n'-\xi_n)^2dr,\qquad Y=f(x)\int_0^1(u'-\xi)^2dr .
$$
By (3.2) and Fubini $|G|\,\mathbb EY_n=nb\,\mathbb E\int m_G\,(H_g-g)^2$ with $m_G(y)=\int_0^1\mathbf 1_G(y-br)dr\in[0,1]$. $m_G$ vanishes in the zones, and $m_G\to\mathbf 1_G$ in $L^1$. By Lemma 4, for a coupling with almost sure convergence, $\xi_n\to\xi$ uniformly and $u_n'\to u'$ weakly on $(0,1)$. So $\liminf Y_n\ge Y$, and by Fatou
$$
\liminf nb\,\mathbb E\int m_G(H_g-g)^2\ge|G|\,\mathbb EY=v\int_Gf. \tag{6.2}
$$

*$v=v'$ and it is finite.* Take $f=1$ in (6.1) and (6.2) and let $|G|\to1$. This gives $v\le v'<\infty$. Lemma 3 is the other inequality.

*Matching.* Let $G,G'$ be disjoint compact sets as in Lemma 4 with $P(G)+P(G')\ge1-\epsilon$. (6.1), (6.2) for $G'$ and Lemma 7 for the zones give
$$
\limsup|G|\,\mathbb EY_n\le v+\lambda w_0S-v\,(1-\epsilon-P(G))-\lambda w_RS .
$$
Let $\epsilon\to0$, $R\to\infty$: $\limsup|G|\,\mathbb EY_n\le vP(G)=|G|\,\mathbb EY$. With $\liminf Y_n\ge Y$ this gives $Y_n\to Y$ in $L^1$. In the same way, for the zones,
$$
\limsup\lambda\,\mathbb EY_j\le\lambda\Delta_j^2w_R+\lambda S(w_0-w_R), \tag{6.3}
$$
and the value of everything outside the zones and the weight $m_G$ satisfies
$$
\limsup nb\,\mathbb E\int_{\text{rest}}(1-m_G)(H_g-g)^2\le v(1-P(G))+\lambda S(w_0-w_R). \tag{6.4}
$$

*The loss on $G$.* $Y_n\to Y$ and weak convergence give $u_n'\to u'$ in $L^2(0,1)$, in probability. $Y_n$ is uniformly integrable, and so is $\int_0^1\xi_n^2$, whose second moment is bounded. So $\int_0^1u_n'^2$ is uniformly integrable, and
$$
nb\,\mathbb E\int m_G(H_g-f)^2=|G|\,\mathbb E\,f(x)\!\int_0^1\!u_n'^2\ \longrightarrow\ c_1P(G). \tag{6.5}
$$

*The loss in the rest.* It is at most twice the left side of (6.4) plus $2nb\,\mathbb E\int_{\rm rest}(1-m_G)(g-f)^2$. The noise of $g$ gives at most $C\int(1-m_G)\,(k_b^{(2)}*f)\to C(1-P(G))$, where $k_b^{(2)}$ is a kernel of width $b$ and bounded mass. The bias gives at most $C\,nb\,(b^2+bSe^{-cR^2})\to C\lambda Se^{-cR^2}$. All this tends to $0$ as $P(G)\to1$ and $R\to\infty$.

*The loss in the zones.* If $\lambda S=0$ then for fixed $R$, by (6.1), (6.2) and $v=v'$, the value in the zones tends to $0$, and $nb\,\mathbb E\int_{\rm zones}(g-f)^2\le C\,nb(\frac{C_R}n+C_RbS)\to0$. So the loss tends to $0$.
Let $\lambda S>0$. By Lemma 7 $Y_j\ge\Delta_j^2w_R-o(1)$ in probability, and by (6.3) $\mathbb EY_j\le\Delta_j^2w_R+\epsilon_R$ in the limit, $\epsilon_R\to0$. So $Y_j\le\Delta_j^2w_R+\sqrt{\epsilon_R}$ except with probability at most $\sqrt{\epsilon_R}+o(1)$, and the exceptional event carries at most $C\sqrt{\epsilon_R}+o(1)$ of the mean of $Y_j$. Off this event the weak limits $a'$ in Lemma 7 have a cost at most $\Delta_j^2w_R+\sqrt{\epsilon_R}$, and $\limsup\|a_n'-a'\|^2\le\sqrt{\epsilon_R}$, since the cost of $a_n'$ is the cost of $a'$ plus $\|a_n'-a'\|^2$ up to $o(1)$. By Lemma 2 the distance of $a_n'$ from the step $f(\theta_j\pm)$ is then $\Delta_j^2c_2$ up to an error $\eta_R$ that does not depend on the path and tends to $0$ as $R\to\infty$. (Otherwise choose bad functions for a sequence $R\to\infty$, against Lemma 2.) So off the event the loss $\frac1b\int_{\rm zone}(H_g-f)^2$ differs from $\Delta_j^2c_2$ by at most $\eta_R+o(1)$ almost surely. There it is at most $2Y_j+\frac2b\int_{\rm zone}(g-f)^2$, which is bounded up to a term that tends to $0$ in $L^1$. So this holds for the means too. On the exceptional event the loss is at most $2Y_j+2\cdot\frac1b\int_{\rm zone}(g-f)^2$. The mean of the last term over the event is at most $C\sqrt{\epsilon_R}+o(1)$, since $\int(\Phi-\mathbf 1_{(0,\infty)})^2<\infty$ and the noise is $O(\frac{C_R}{nb})$. So
$$
\lim_{R\to\infty}\limsup_n\Bigl|\tfrac1b\,\mathbb E\int_{\rm zone}(H_g-f)^2-\Delta_j^2c_2\Bigr|=0. \tag{6.6}
$$
Add (6.5), the rest and (6.6): $nb\,\mathbb E\|H_g-f\|^2\to c_1+\lambda c_2S$.

### 6.2 $\lambda=\infty$ and $S>0$

Now $\frac1{nb}=o(b)$ and $b^2=o(b)$. Divide by $b$. By Lemma 6 $\limsup\frac1b\mathbb E\|H_g-g\|^2\le w_0S$. By Lemma 7 the zones have at least $w_RS$. So (6.3) holds without the factor $\lambda$, and the value outside the zones is at most $(w_0-w_R)S+o(1)$. There $\frac1b\mathbb E\int(g-f)^2\le CSe^{-cR^2}+o(1)$. So the loss outside the zones is negligible, and (6.6) follows as before. $\blacksquare$

### 6.3 $c_1$ is positive and finite

$c_1\le2v+2\mathbb E\xi^2<\infty$. If $c_1=0$ then $u'=0$ and $v=\mathbb E\xi^2$. But bins of a long length $h$ have the cost
$$
\frac1h\mathbb E\int_0^h\Bigl(\frac{W(h)-W(0)}h-\xi\Bigr)^2=\mathbb E\xi^2+\frac1h-\frac2{h^2}\,\mathbb E\,(W(h)-W(0))\,(\varphi*W(h)-\varphi*W(0)),
$$
and the last mean is $h-O(1)$. So the cost is $\mathbb E\xi^2-\frac1h+O(h^{-2})<\mathbb E\xi^2$ for large $h$, and $v=v'$ is smaller than $\mathbb E\xi^2$. $\square$

*The corollary.* The first item is the theorem. For the second use $\frac{c_1}{nb}+c_2bS\ge2\sqrt{c_1c_2S/n}$ along any sequence $b=b_n$.

## 7. Numbers

*Simulation* ([program](../sim/pilotjump/pilot_jump.cpp)). $f=\frac32$ on $[0,\frac12)$ and $\frac12$ on $[\frac12,1]$, so $S=1$. Dynamic programming with knots at observations and bins of length at most $\max(6b,3n^{-1/3})$. (Other caps change the loss by less than $0.1\%$.) The loss $\mathbb E\|H_g-f\|^2$ for this $f$, minus the loss for the uniform density with the same $n$ and $b$, divided by $b$:

| $n$ | $b$ | $nb$ | Excess divided by $b$ (SE) | $c_2$ |
|---:|---:|---:|---:|---:|
| 1600 | 0.05 | 80 | 0.276 (0.003) | 0.337 |
| 6400 | 0.05 | 320 | 0.304 (0.004) | 0.337 |
| 25600 | 0.02 | 512 | 0.307 (0.003) | 0.337 |
| 25600 | 0.05 | 1280 | 0.318 (0.003) | 0.337 |

The last two rows are the referee's runs. My own run for $nb=512$ gave 0.291 (0.012). The difference from $c_2$ is $0.55$ to $0.7$ times $(nb)^{-1/2}$. The theorem has no rate. A term of this order is plausible, since the edges of the bad bin follow the noise. So at practical $n$ the formula is somewhat too large.

*The constant $c_1$.* For the uniform density $nb\,\mathbb E\|H_g-f\|^2$ is $0.281$ $(0.007)$ for $nb=80$ and $0.288$ $(0.016)$ for $nb=320$. So $c_1\approx0.29$. For comparison, the pilot itself has $\frac1{2\sqrt\pi}\approx0.282$.

*Choice of the bandwidth.* The pilot's own risk is $\frac1{2\sqrt\pi\,nb}+J(0,0)\,bS$ to first order. This formula is known: it is the case of a Gaussian kernel in [van Eeden (1985)](https://doi.org/10.1007/bf02481114), Theorem 3.1, p. 466, and in [Cline and Hart (1991)](https://doi.org/10.1080/02331889108802286), Theorem 1 with $m=0$, p. 71. They assume a bounded derivative between the jumps and little more. Its best bandwidth is $\beta n^{-1/2}$ with $\beta\approx1.099/\sqrt S$. The histogram then has risk about $0.634\sqrt{S/n}$. With its own best $\beta\approx0.93/\sqrt S$ it has about $0.625\sqrt{S/n}$. The pilot has $0.513\sqrt{S/n}$. So the choice by the pilot's risk costs little. A bandwidth chosen by cross-validation from the same sample is not covered by the proof.

## 8. What is open

* A pilot that finds the jumps. If $\mathbb E\|g-f\|^2=o(n^{-2/3})$ for densities with jumps that are not constant on every piece, section 1 gives the oracle's risk. A piecewise linear fit with free breaks is a candidate.
* The bandwidth chosen from the sample, and convergence in probability in place of the mean.
* The constants $c_1,c_2$ and the position of the edges in Lean.
* A rate. The noise should give a relative error of order $(nb)^{-1/2}$. The slopes add one of order $b$ if $S>0$.
* Infinite intervals, and pieces with $f'\notin L^2$, such as $\sqrt x$ at $0$.

## 9. The order of the loss, in Lean

**Lean** ([`jump_order`](../lean/PilotJump/Main.lean)). Let $S>0$ and $K\ge0$. There are $b_0,c,C>0$ that depend on $f$ and $K$, such that for all $n\ge1$, all $0<b\le b_0$ and every fit $\widehat H$ to $g$ with tolerance at most $K/n$ and measurable loss
$$
c\Bigl(\frac1{nb}+b\Bigr)\le\mathbb E\|\widehat H-f\|^2\le C\Bigl(\frac1{nb}+b\Bigr).
$$

* [`jump_floor`](../lean/PilotJump/Main.lean): so the loss is at least $c'n^{-1/2}$ for every such $b$.
* [`half_rule`](../lean/PilotJump/Main.lean): for the density of section 7 there are measurable rules with tolerance $\frac1n$ that meet all conditions.

**Differences from Theorem 1.** The bounds hold for every $n$, and $b\ge n^{-1+\delta}$ is not needed. The constants are not explicit, and the dependence on $S$ is not stated. Bins are half-open, so an observation at an edge belongs to the bin on its right. Lean does not cover $c_1$, $c_2$, the position of the edges or the case $S=0$.

**Proof.** It needs no limit in a window and says nothing about where the cuts are.

1. *Fixed bins* ([`Nice.risk_drop`](../lean/PilotJump/Drop.lean)). Let $H_P$ be the histogram with fixed bins $P$ and let $\Pi f$ be its mean. For $f\le M$
$$
\mathbb E\|H_P-g\|^2-\mathbb E\|g-f\|^2\le\int\bigl\{(\Pi f-k_b*f)^2-(k_b*f-f)^2\bigr\}+\frac1n\Bigl(\sum_{I\in P}\frac{4Mb-P(I)}{|I|}+M^2\Bigr).
$$
The covariance of $H_P$ and $g$ gives the terms with $P(I)$. The mass that the kernel moves out of a bin is at most $2b$, which gives $4Mb$.
2. *Long bins* ([`Nice.case_noise`](../lean/PilotJump/Cases.lean)). Take bins of lengths between $16Mb$ and $32Mb$ with a cut at every jump. The first term is $o(b)$ and the sum is at most $-\frac1{64Mb}$.
3. *A bin across a jump* ([`Nice.gap_jump`](../lean/PilotJump/Jump.lean), [`Nice.case_jump`](../lean/PilotJump/Cases.lean)). Take the bin $(\theta_j-b,\theta_j+b)$, cuts at the other jumps and bins of lengths between $b$ and $2b$ elsewhere. The first term is at most $-\frac{\Delta_j^2}{20}b$ for small $b$, because $\mathbb P(|Z|\le s)\le0.8s$. The sum is at most $\frac{4M}b$.
4. *Together* ([`Nice.order`](../lean/PilotJump/Order.lean)). The fit is at least as close to $g$ as a weighted mean of the two. So $\mathbb E\|\widehat H-g\|^2\le\mathbb E\|g-f\|^2-\gamma$ with $\gamma\ge c\,(\frac1{nb}+b)$.
5. *Back to $f$* ([`loss_low`](../lean/PilotJump/Order.lean)). Let $R=\mathbb E\|g-f\|^2\le C(\frac1{nb}+b)$. The triangle inequality in $L^2$ gives $\mathbb E\|\widehat H-f\|^2\ge\gamma^2/(6R)$. The upper bound is $\mathbb E\|\widehat H-f\|^2\le2\,\mathbb E\|\widehat H-g\|^2+2R\le4R$.
