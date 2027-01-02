# The sharp tail exponent for $f\in H^\sigma$ is $\frac1{4\sigma}$; for $H^{3/2}$ it is $\frac16$, endpoint included

Status: paper proof by an AI. One further AI reading found no error, but it has not been refereed separately, and no human has read it. Lean verifies both theorems for $\sigma=1$ and $\sigma=\frac32$ with the order of $\Gamma_n$ in place of the limit constants, by shorter arguments, see [regular-second-order-lean.md](regular-second-order-lean.md).

Setting, notation ($\Omega$, $L,M,D,h_0,m_0,\Gamma_n,\gamma_n$, (S), (T$_\theta$)) and steps Q1–Q10 are those of [regular-second-order-line.md](regular-second-order-line.md). $\Omega$ is $[0,\infty)$ or $\mathbb R$. For $\sigma\ge1$ put
$$\theta_\sigma=\frac1{4\sigma},\qquad \alpha=\frac1{1+2\sigma}.$$
So $\theta_1=\frac14$, $\theta_{3/2}=\frac16$. Three identities are used throughout:
$$\tfrac\alpha2=\theta_\sigma(1-\alpha),\qquad \alpha-(1-2\alpha)\theta_\sigma=\theta_\sigma,\qquad (1-\alpha)+2\theta_\sigma(1-\alpha)=1.\tag{0}$$

## Statements

**Theorem A (sufficiency).** Let $\sigma\ge1$, $f\in H^\sigma(\Omega)$ a density with (T$_{\theta_\sigma}$). Then $\limsup\Gamma_n/\gamma_n\le2/\sqrt3$. If also (S) holds, in particular if $\sigma\ge\frac32$, then $\Gamma_n/\gamma_n\to1$ and $(\inf M-\inf L)/\gamma_n\to1$ in probability, with origin fixed or free.

**Corollary.** (i) $f\in H^{3/2}$ and (T$_{1/6}$) suffice. (ii) (S) and (T$_\theta$) for some $\theta>\frac16$ suffice. (iii) $f\in H^1$ and (T$_{1/4}$) suffice for $2/\sqrt3$.

*(ii):* (S) gives $f\in H^{\sigma}$ for every $\sigma<\frac32$, since $\int_0^1\omega(\delta)^2\delta^{-1-2(\sigma-1)}d\delta<\infty$. Take $\sigma<\frac32$ with $\frac1{4\sigma}\le\theta$ and use Theorem A.

**Theorem B (necessity).** For $\sigma\ge1$ and $0\le\theta<\theta_\sigma$ there is a density $f\in H^\sigma(\Omega)\cap C^\infty$ with (T$_\theta$) and $\Gamma_n\ge n^{-5/6+c}$ for all large $n$, $c=c(\theta,\sigma)>0$.

Theorem A uses Q1, Q2, Q4–Q7 for the bins in a fixed $[-R,R]$ and the localization of $h$. It replaces Q3. The only thing to prove is the following.

**Proposition 1.** Let $f$ be as in Theorem A and $0<c_1<c_2$. For a grid $G$ let $\mathrm{out}_R(G)$ be the bins whose left endpoint is $\ge R$ or $<-R$ ($R\in\mathbb N$). There are events $E_n$ with $P(E_n^c)\le n^{-10}$ and random variables $V_n\ge0$, $\mathbb EV_n=o(\sqrt{m_0}/n)$, such that on $E_n$, for all grids with $c_1n^{-1/3}\le h\le c_2n^{-1/3}$ and any origin,
$$-D_{\mathrm{out}_R(G)}(G)\le C\Big(\int_{|x|\ge R}f^2\Big)^{1/2}\frac{\sqrt{m_0\log n}}n+\epsilon_n\gamma_n+V_n,\qquad \epsilon_n\to0\text{ deterministic}.$$

**Proposition 1 ⟹ Theorem A.** In Q6 this replaces the second bullet. In expectation: off the exceptional events, of probability $n^{-10}$ here and $n^{-C}$ in Q4 and Q6, use $\inf M-\inf L\le\inf M$ since $L\ge0$. On the good event add $\mathbb EV_n=o(\gamma_n)$. In probability: use Markov's inequality for $V_n$. Then let $n\to\infty$, $R\to\infty$, $\epsilon\to0$ as in Q6. The lower bound Q7 needs no tail condition. $\square$

## Proof of Proposition 1

$C$ denotes constants depending on $f,\sigma,c_1,c_2$. Write $\lambda_j=np_j$, $N_j$ for the counts. Exactly,
$$-D_B(G)=\frac1{n^2h}\sum_{j\in B}\big[\lambda_j(1-p_j)-(N_j-\lambda_j)^2\big].\tag{1}$$
A noise unit is $\sqrt{m_0}/n\asymp n^{-5/6}$, and $\frac1{n^2h}\asymp n^{-5/3}$.

### Step 1. Pieces

For $i\in\mathbb Z$ let $I_i=[i,i+1)$, $\tilde I_i=[i,i+2)$. **A bin is owned by $i$ if its left endpoint lies in $I_i$**; it then lies in $\tilde I_i$. Let $\chi_i=\chi(\cdot-i)$, $0\le\chi\le1$ smooth, $\chi=1$ on $[0,2]$, support in $[-1,3]$. Put
$$P_i=\int\chi_if,\quad a_i=\|\chi_if\|_{H^\sigma(\mathbb R)},\quad x_i=\|\chi_if\|_2,\quad\varphi_i=\|\chi_if\|_\infty .$$
(On $[0,\infty)$ only $i\ge1$ matters.)

- $\sum_ia_i^2\le C\|f\|_{H^\sigma}^2$: the map $f\mapsto(\chi_if)_i$ is bounded $H^k\to\ell^2(H^k)$ for integers $k$, hence for real $\sigma$ by interpolation. (No Gagliardo seminorm is needed.)
- $x_i\le CP_i^{1-\alpha}a_i^\alpha$ and $\varphi_i\le CP_i^{1-2\alpha}a_i^{2\alpha}$. For $g=\chi_if$ and $T>0$, $\|g\|_2^2\le C(T\|g\|_1^2+T^{-2\sigma}a_i^2)$ and $\|g\|_\infty\le C(T\|g\|_1+T^{1/2-\sigma}a_i)$, by splitting the Fourier integral at $|\xi|=T$. Take $T^{1+2\sigma}=a_i^2/\|g\|_1^2$.

*Hölder.* For a set $K$ of pieces with $Q=\sum_KP_i$, $A=\sum_Ka_i^2$ and any subset of $r$ pieces,
$$\sum x_i\le Cr^{\alpha/2}Q^{1-\alpha}A^{\alpha/2},\qquad\sum\varphi_i\le Cr^{\alpha}Q^{1-2\alpha}A^{\alpha}.\tag{2}$$
(Exponents: $\frac\alpha2+(1-\alpha)+\frac\alpha2=1$ and $\alpha+(1-2\alpha)+\alpha=1$.) Let $\mathrm{top}$ be the union of the $r$ largest $x_i$ and the $r$ largest $\varphi_i$ in $K$, so $|\mathrm{top}|\le2r$, and $\mathrm{rest}$ the others. From $\|x\|_{\ell^{1/(1-\alpha/2)}(K)}\le CQ^{1-\alpha}A^{\alpha/2}$ and (2),
$$\Big(\sum_{\rm rest}x_i^2\Big)^{1/2}\le Cr^{-(1-\alpha)/2}Q^{1-\alpha}A^{\alpha/2},\qquad\max_{\rm rest}\varphi_i\le Cr^{\alpha-1}Q^{1-2\alpha}A^\alpha.\tag{3}$$

### Step 2. Two one-sided inequalities

Put $g_\lambda(N)=N-(N-\lambda)^2$ and $y_\lambda(N)=\lambda-(N-\lambda)^2$.

**Lemma 1.** For integers $N\ge0$ and $\lambda\ge0$:
(a) $g_\lambda(N)\le2\lambda\,1\{N\ge1\}$;
(b) for $N\ge1$, $g_\lambda(N)-g_\lambda(N-1)\le2\lambda$ and $y_\lambda(N)-y_\lambda(N-1)\le2\lambda$;
(c) if $N\sim\mathrm{Poi}(\lambda)$ then $\mathbb Eg=0$, $\mathbb Eg^2=2\lambda^2$, $\mathbb Ey=0$, $\mathbb E(N-\lambda)^4=3\lambda^2+\lambda$;
(d) for independent $N_j\sim\mathrm{Poi}(\lambda_j)$ and $s>0$, each of the following holds with probability at least $1-e^{-s}$:
$$\sum g_{\lambda_j}(N_j)\le C\big(\sqrt{s\textstyle\sum\lambda_j^2}+s\max\lambda_j\big),\qquad\sum y_{\lambda_j}(N_j)\le C\big(\sqrt{s\textstyle\sum\lambda_j^2}+\sqrt{s\sum\lambda_j}\big).$$

*Proof.* (b) $g_\lambda(N)-g_\lambda(N-1)=2(1+\lambda-N)$ and the $y$ increment is $1+2(\lambda-N)$. (a) $g_\lambda(0)=-\lambda^2$, $g_\lambda(1)=2\lambda-\lambda^2$. The maximum over real $N$ is $\lambda+\frac14\le2\lambda$ if $\lambda\ge\frac14$. If $\lambda<\frac14$ the increments are negative from $N=2$ on, so $N=1$ is the maximum. (c) $-g$ is the second Charlier polynomial. (d) For $g$: it is centered, bounded above by $2\lambda_j$, with variance $2\lambda_j^2$, so Bernstein's one-sided inequality applies. For $y$: $(N_j-\lambda_j)^2\ge0$ are independent with second moments in (c), and $\mathbb Ee^{-tY}\le1-t\mathbb EY+t^2\mathbb EY^2/2$. $\square$

Two consequences of (1), as $\sum\lambda_j(1-p_j)\le\sum\lambda_j$:
$$-D_B\le\frac1{n^2h}\sum_By_{\lambda_j}(N_j),\qquad -D_B\le\frac1{n^2h}\Big[\sum_B(\lambda_j-N_j)+\sum_Bg_{\lambda_j}(N_j)\Big].\tag{4}$$
**This is the point of the proof.** The second form has no $\sqrt{s\sum\lambda_j}$ term. That term came from the total count, and when $B$ is everything beyond a point, the total count does not depend on the grid (Step 5).

### Step 3. From all grids to a finite list

**Lemma 2.** *(Joint.)* Let $s\ge C_0\log n$ and let $U$ be a deterministic set of pieces in $|i|\le e^{2s}$. Off an event of probability $\le Ce^{-s}$, for **every** grid in Proposition 1 the bins owned by $U$ satisfy
$$\sum g_{\lambda_j}(N_j)\le C\Big(\sqrt{s\,n^2h\textstyle\sum_Ux_i^2}+s\,nh\max_U\varphi_i\Big)+1,$$
$$\sum y_{\lambda_j}(N_j)\le C\Big(\sqrt{s\,n^2h\textstyle\sum_Ux_i^2}+\sqrt{s\,n\sum_UP_i}+nh\max_U\varphi_i\Big)+1 .$$
*(Single.)* For one piece $U=\{i\}$, anywhere on the line, the same holds with $s=C_0\log n$ and probability $\ge1-Cn^{-C_0/2}$, with $n^{-1}$ in place of the final $1$.

*Proof.* *Cells.* Parametrize grids by $(h,a)$, edges $a+jh$, $a\in[0,h)$. Only $|j|\le Ce^{2s}n^{1/3}$ matter. Cut the parameter set by the lines $a+jh=i$, for $|i|\le e^{2s}+2$ (at most $Ce^{4s}n^{1/3}$ lines), by the lines $a=0$, $a=h$, and by a square mesh of side $\delta=e^{-20s}$. The relatively open faces of all dimensions number at most $C(e^{4s}n^{1/3}+\delta^{-1})^2\le Ce^{40s}$. **On a face $c$ the owner of every bin is constant**, and edge $j$ moves within an interval $H_j$ of length $\le C\delta e^{2s}n^{1/3}$.

*Core counts.* Let $B'_j$ be the intersection over $G\in c$ of the $j$-th bins, $N'_j$ its count, $\lambda'_j=nP(B'_j)$. The $B_j'$ are disjoint and deterministic. An observation outside the cores lies in $\bigcup_jH_j$, whose probability is $\mu_c\le C\|f\|_\infty\delta e^{4s}n^{2/3}$. As $n\le e^s$, $n\mu_c\le Ce^{-14s}$. So at least $3$ observations lie there with probability $\le(n\mu_c)^3\le Ce^{-42s}$. A union over $Ce^{40s}$ faces costs $Ce^{-2s}$. Off this event, in every cell at most two observations are outside the cores.

*Comparison.* Let $G\in c$. Then $N_j=N'_j+e_j$ with $e_j\ge0$, $\sum e_j\le2$, and $0\le\lambda_j-\lambda'_j$, $\sum(\lambda_j-\lambda_j')\le n\mu_c$. By Lemma 1(b), $g_{\lambda_j}(N_j)\le g_{\lambda_j}(N'_j)+2\lambda_je_j$. Since $\partial_\lambda g_\lambda(N)=2(N-\lambda)\le2N$, $g_{\lambda_j}(N'_j)\le g_{\lambda_j'}(N'_j)+2n(\lambda_j-\lambda'_j)$. So
$$\sum g_{\lambda_j}(N_j)\le\sum g_{\lambda'_j}(N'_j)+4\max\lambda_j+2n\cdot n\mu_c ,$$
and the same for $y$, with $3n$ in place of $2n$.

*One face.* Apply Lemma 1(d) at level $C_1s$ to the fixed sets $B'_j$ under Poissonization. Conditioning on the total being $n$ costs a factor $C\sqrt n$. The union over the faces leaves $e^{-s}$. Finally $\lambda_j\le nh\varphi_i$, and by Cauchy–Schwarz $\lambda_j^2\le n^2h\int_{B_j}f^2$, so $\sum\lambda_j^2\le2n^2h\sum_Ux_i^2$.

*Single piece.* Here the bins owned by $i$ depend only on $h$ and the first edge $i+u$, $0\le u<h$. Cut by the $\le Cn^{1/3}$ lines $u+jh=1$ and a mesh of side $\delta=n^{-C'}$. There are $\le C\delta^{-2}$ faces, $n\mu_c\le Cn^{5/3}\delta$, and three observations outside the cores in some cell have probability $\le Cn^5\delta$. Take $C'$ large. The position $i$ does not enter. $\square$

The comparison is where the argument of Q3 lost: there each piece cost $\sqrt{\lambda\log n}+\log n$ for moved observations. By monotonicity (b) it costs only $4\max\lambda_j$.

### Step 4. Shells

Fix $C_0$ large and put $s_0=C_0\log n$, $s_{k+1}=2s_k$, until a final value $S$, a power of $n$. (Truncate the last step.) Shell $0$ consists of the pieces beyond $R$ with $|i|\le e^{s_0}$. Shell $k\ge1$ has $e^{s_{k-1}}<|i|\le e^{s_k}$. The number of shells is $\le C\log n$. The far part is $|i|>e^S$. For $k\ge1$ let $Q_k,A_k$ be the sums of $P_i,a_i^2$ over shell $k$, and $Q_\infty$ the sum of $P_i$ over the far part. Write $\theta=\theta_\sigma$. By (T$_\theta$),
$$\sum_{k\ge1}s_k^\theta Q_k+S^\theta Q_\infty\le C\int_{\log|x|\ge s_0/2}(\log|x|)^\theta f\,dx=:\tau_n\to0,\qquad\sum A_k\le C.\tag{5}$$
In shell $k\ge1$ take top and rest with $r_k=\lceil s_k/\log n\rceil$. Bound each top piece by Lemma 2 (single), and rest by Lemma 2 (joint) with $s=s_k$. Shell $0$ is all rest, with $s=s_0$. If $S\le n$ (which we always arrange), fewer than $Cn\log n$ single pieces are used, so all of this holds off an event of probability $n^{-11}$ if $C_0$ is large.

**The main terms** (those with $x_i$), after multiplication by $\frac1{n^2h}$ and in units $\sqrt{m_0}/n$:

- *Shell $0$:* $C\sqrt{\log n}\,(\int_{|x|\ge R}f^2)^{1/2}$. (Here use $\sum\lambda_j^2\le n^2h\int_{|x|\ge R}f^2$ on the bins themselves, up to the bins with left end below $-R$, which reach at most $-R+h$; this adds $O(h)$ to the integral.)
- *Top pieces:* by (2), (0), (5) and Hölder over the shells with exponents $1-\alpha,\frac\alpha2,\frac\alpha2$,
$$C\sqrt{\log n}\sum_kr_k^{\alpha/2}Q_k^{1-\alpha}A_k^{\alpha/2}\le C(\log n)^{\frac12-\frac\alpha2}\sum_k(s_k^\theta Q_k)^{1-\alpha}A_k^{\alpha/2}\le C(\log n)^{\frac12-\frac\alpha2}\,\tau_n^{1-\alpha}\,C\,(\log n)^{\frac\alpha2}=o(\sqrt{\log n}).$$
- *Rest:* by (3), with $\sqrt{s_k}\,r_k^{-(1-\alpha)/2}\le s_k^{\alpha/2}(\log n)^{(1-\alpha)/2}$,
$$C\sum_k\sqrt{s_k}\,r_k^{-(1-\alpha)/2}Q_k^{1-\alpha}A_k^{\alpha/2}\le C(\log n)^{\frac{1-\alpha}2}\tau_n^{1-\alpha}(\log n)^{\frac\alpha2}=o(\sqrt{\log n}).$$

So the main terms are $\big(C(\int_{|x|\ge R}f^2)^{1/2}+o(1)\big)\sqrt{m_0\log n}/n$. The final constants $1$ and $n^{-1}$ in Lemma 2 contribute $O(n^{-5/3}\log n)$. It remains to treat the lower order terms and the far part. This is done in two ways.

### Step 5. The case $\sigma>\frac54$ (contains $H^{3/2}$)

Fix $b$ with $\frac56<b<\min(\frac{2\sigma}3,1)$ and $S=n^b$. The interval is nonempty exactly because $\sigma>\frac54$. For $\sigma=\frac32$ take $b=\frac67$. Use the second form of (4) for **all** bins beyond $R$.

*(i) The count term.* On the right, the bins with left endpoint $\ge R$ fill $[R+u,\infty)$ with $0\le u<h$, and similarly on the left. So $\sum(\lambda_j-N_j)=n(P-P_n)([R,\infty))$ minus the same for $[R,R+u)$. Off probability $n^{-11}$ this is $\le C\sqrt{n\log n}$ uniformly in $u$. In (4) it gives $Cn^{-5/3+1/2}\sqrt{\log n}=Cn^{-7/6}\sqrt{\log n}=o(\sqrt{m_0}/n)$. No union over grids is paid here.

*(ii) The $\varphi$ terms in the shells.* $\frac{nh}{n^2h}=\frac1n$, so by (2), (3) they are at most
$$\frac Cn\sum_k\Big[\log n\sum_{\rm top}\varphi_i+s_k\max_{\rm rest}\varphi_i\Big]\le\frac{C\log^2n}n\sum_ks_k^\alpha Q_k^{1-2\alpha}\le\frac{C\log^3n}nS^{\theta}=Cn^{b\theta-1}\log^3n,$$
by (0) and $Q_k\le s_k^{-\theta}$. Since $b\theta<\frac{2\sigma}3\cdot\frac1{4\sigma}=\frac16$, this is $n^{-5/6}$ times a negative power. Shell $0$ gives $O(\log n/n)$.

*(iii) Far part, top pieces.* Take $r=\lceil S/\log n\rceil$ and bound each top piece by Lemma 2 (single). By (2), (0), (5) the main terms are, in units,
$$C\sqrt{\log n}\,(S/\log n)^{\alpha/2}Q_\infty^{1-\alpha}\le C(\log n)^{\frac12-\frac\alpha2}\tau_n^{1-\alpha}=o(\sqrt{\log n}),$$
and the $\varphi$ terms are $\le Cn^{-1}\log n\,S^\alpha Q_\infty^{1-2\alpha}\le Cn^{b\theta-1}\log n$, as in (ii).

*(iv) Far part, rest.* Infinitely many pieces, arbitrarily far, no list. By Lemma 1(a), $\sum g_{\lambda_j}(N_j)\le2\sum_{j:N_j\ge1}\lambda_j\le2\sum_l\lambda_{j(X_l)}$, the last sum over observations in bins owned by rest. If the bin of $X_l$ is owned by $i$, it is contained in $\tilde I_i\cap[X_l-H,X_l+H]$, $H=c_2n^{-1/3}$. So for **every** grid
$$\frac1{n^2h}\sum g_{\lambda_j}(N_j)\le V_n:=\frac{2n}{n^2h_{\min}}\sum_{i\in\rm rest}\sum_{l=1}^n1\{X_l\in\tilde I_i\}\,P\big(\tilde I_i\cap[X_l-H,X_l+H]\big),\qquad h_{\min}=c_1n^{-1/3},$$
which does not depend on the grid. By Young's inequality and (3), (0), and $Q_\infty\le S^{-\theta}$,
$$\mathbb EV_n\le\frac{2}{h_{\min}}\sum_{\rm rest}\iint_{\tilde I_i^2,|x-y|\le H}f(x)f(y)\,dxdy\le C\sum_{\rm rest}x_i^2\le Cr^{-(1-\alpha)}Q_\infty^{2(1-\alpha)}\le C(\log n)S^{-(1-\alpha)-2\theta(1-\alpha)}=\frac{C\log n}{S}.$$
This is $n^{-b}\log n=o(n^{-5/6})$ as $b>\frac56$. $\square$

In words: beyond log-distance $S$, apart from the $S/\log n$ best pieces, a gain needs an observation in the bin, and is then at most $2\lambda_j$ whatever the grid does.

### Step 6. The case $1\le\sigma\le\frac54$

Use $S=n^{2\sigma/3}=n^{1/(6\theta)}\le n^{5/6}$ and the **first** form of (4).

- *Far part:* $-D\le\frac{P(|X|>e^S-1)}{nh}\le Cn^{-2/3}S^{-\theta}\tau_n=o(n^{-5/6})$, since squares are nonnegative.
- *Mass terms:* top pieces give $\sqrt{\log n}\sum_{\rm top}\sqrt{nP_i}\le C\sqrt{\log n}\sqrt{nr_kQ_k}\le C\sqrt{ns_kQ_k}$ ($r_k\le2s_k/\log n$), rest the same. In total they are $\le Cn^{-7/6}\sum_k\sqrt{s_kQ_k}\le Cn^{-7/6}\tau_n^{1/2}S^{(1-\theta)/2}$. Here $S^{1-\theta}=n^{2\sigma/3-1/6}\le n^{2/3}$ exactly when $\sigma\le\frac54$. So the sum is $o(n^{-5/6})$. Shell $0$ gives $O(n^{-7/6}\sqrt{\log n})$.
- *$\varphi$ terms:* there is no factor $s$ or $\log n$ now. Top gives $\frac Cn\sum_kr_k^\alpha Q_k^{1-2\alpha}\le\frac Cn(\log n)^{-\alpha}\sum_ks_k^\theta\le Cn^{-1}S^\theta(\log n)^{-\alpha}=o(n^{-5/6})$ as $S^\theta=n^{1/6}$. Rest gives $O(\log n/n)$.

Here $V_n=0$. $\square$ Proposition 1 and Theorem A are proved. The two cases meet at $\sigma=\frac54$, where both restrictions are tight.

## Proof of Theorem B (repaired and shortened version of Q9)

Let $\theta<\theta'<\theta_\sigma$, $\epsilon>0$ small, $\psi\in C_c^\infty(0,1)$ a density, and
$$f=\sum_{k\ge1}\frac{p_k}{w_k}\psi\Big(\frac{x-x_k}{w_k}\Big),\quad p_k=c\,k^{-1-\theta'},\quad w_k^{1+2\sigma}=c'p_k^2k^{1+\epsilon}\le1,\quad x_1=2,\ \frac{x_{k+1}}{x_k}=e^{\log^2(k+2)}.$$

*Membership.* $\log x_k\le Ck\log^2(k+2)$, so $\int(\log|x|)^\theta f\le C\sum k^{\theta-1-\theta'}\log^{2\theta}(k+2)<\infty$. The bumps have distances $\ge1$, so $\|f\|^2_{H^\sigma}\le C\sum_k\|{\rm bump}_k\|^2_{H^\sigma}$ (interpolate $(u_k)\mapsto\sum\chi_ku_k$ between integer orders), and this is $\le C\sum p_k^2w_k^{-1-2\sigma}\le C\sum k^{-1-\epsilon}$. Here $w_k\asymp k^{-\beta}$, $\beta=\alpha(1+2\theta'-\epsilon)$, and
$$p_kw_k^{-1/2}\asymp p_k^{1-\alpha}k^{-\alpha(1+\epsilon)/2}\asymp k^{-1+c'},\qquad c'=\tfrac\alpha2-\theta'(1-\alpha)-\tfrac{\alpha\epsilon}2>0$$
for small $\epsilon$, because $\theta'<\theta_\sigma=\frac\alpha{2(1-\alpha)}$.

*Reference grid.* Let $M(G^*)\le\inf M+n^{-2}$, $G^*$ with $\nu^*=1/h^*\asymp n^{1/3}$ and origin $a\in[0,h^*)$. The origin is kept from now on, so it may be fixed. Let $K=\lceil n^\kappa\rceil$ with $\kappa>0$ small. Only the bumps $K\le k\le2K$ are used.

*The data-driven grid.* Let $\phi_k^*=\nu^*(x_k-a)$ mod $1$. Go through $k=K,K+1,\dots$ in order and put $\nu\leftarrow\nu+t_k$, $0\le t_k\le1/(x_k-a)$, so that the phase $\nu(x_k-a)$ mod $1$ becomes: $\phi_k^*$ or $\phi_k^*+\frac12$, chosen by the data, if $k\le2K$; and $\phi_k^*$ if $k>2K$. Let $\hat\nu$ be the limit and $\hat G$ its grid.

Let $\Pi_k(\phi)$ be the partition of bump $k$ with width exactly $h^*$ and phase $\phi$. In bump $k$ the edges of $\hat G$ differ from those of the partition intended by at most $\eta_kh^*$, where $\eta_k\le C(e^{-\log^2(k+2)}+w_k/x_K)$ for $k\ge K$ and $\eta_k\le Ce^{-\log^2(K+1)}$ for $k<K$. Indeed later steps change the phase at $x_k$ by $\le Cx_k/x_{k+1}$ (for $k<K$: by $\le Cx_{K-1}/x_K$), and $|\hat\nu-\nu^*|\le C/x_K$ changes the phases inside bump $k$ relative to $x_k$ by $\le Cw_k/x_K$. **The restoration for all $k>2K$ is needed:** otherwise later bumps have phases depending on the data without control.

The probability that some observation falls within $\eta_kh^*$ of an edge of one of the two candidate partitions of its bump is at most $Cn\sum_kp_k\eta_k(1+h^*/w_k)$. This is smaller than any power of $n^{-1}$: $1/w_k$ grows polynomially, so the part with $e^{-\log^2(k+2)}$, $k\ge K=\lceil n^\kappa\rceil$, and the part $k<K$ are, and the part with $w_k/x_K$ is $\le\frac{Cn}{x_K}\sum_kp_k(w_k+h^*)\le Cn/x_K$, where $x_K\ge e^{cK}$. (The factor $w_k$ matters: $\sum p_k/w_k$ may diverge.) ("Superpolynomially small", s.p. below.) Off this event, bin counts in $\hat G$ are those of the intended partitions, and the probabilities of the bins are the same up to s.p. errors. On the event use $L(\hat G)\le Cn^{1/3}$.

*Decomposition.* A bin meets at most one bump. For a partition $\Pi$ of bump $k$ let
$$\ell_k(\phi)=\nu^*\sum_{j\in\Pi_k(\phi)}\Big[\Big(\frac{N_j}n-p_j\Big)^2-p_j^2\Big].$$
Then $L(G^*)=\|f\|^2+\sum_k\ell_k(\phi_k^*)$, and $L(\hat G)$ is the same sum with the chosen phases, up to an s.p. error off the event. (The error in the sum over $j$ is at most $C\nu^*\sum_j\frac{N_j}n|\Delta p_j|$ plus the relative change of $\nu$, so no convergence problem arises.) Choose for $K\le k\le2K$ the phase with the smaller $\ell_k$. With $\Delta_k=\ell_k(\phi^*_k+\frac12)-\ell_k(\phi_k^*)$,
$$\mathbb EL(\hat G)-M(G^*)=\sum_{k=K}^{2K}\tfrac12\big(\mathbb E\Delta_k-\mathbb E|\Delta_k|\big)+\text{s.p.}$$

*Bias.* $\mathbb E\Delta_k=-\nu^*(1+\frac1n)\big[\sum_jp_j^2\big]_{\phi_k^*}^{\phi_k^*+1/2}$. By Poisson summation $\nu\sum_jp_j(\phi)^2$ has Fourier coefficients in $\phi$ given by the transform of the smooth function $(\int_t^{t+h}{\rm bump}_k)^2h^{-2}$ at nonzero multiples of $\nu$, so $|\mathbb E\Delta_k|\le C_N(w_k\nu^*)^{-N}$ for every $N$. As $w_k\nu^*\ge n^{1/3-\kappa\beta}\ge n^{1/4}$ for small $\kappa$, this is s.p.

*Size of the noise.* $\Delta_k-\mathbb E\Delta_k=\frac{\nu^*}{n^2}(U_k+R_k)$, where $U_k=\sum_{l\ne l'}\kappa_k(X_l,X_{l'})$ and $\kappa_k$ is the canonical (doubly centered) part of $q_k(x,y)=1\{x,y\text{ in one bin of }\Pi_k(\phi^*_k+\tfrac12)\}-1\{\text{same for }\phi^*_k\}$, and $R_k$ is the diagonal. Let $v_k=\mathbb Eq_k^2$.
- $v_k=h\int{\rm bump}_k^2(1+o(1))\asymp hp_k^2/w_k$: in a bin of one partition, two points are separated by the other partition on a set of relative area $\frac12$, and there are two partitions.
- $\mathbb E\kappa_k^2=v_k(1+O(hp_k/w_k)+O(hw_k^{-1}\cdot p_k^2))=v_k(1+o(1))$, as $\mathbb E[q_k(X,y)^2]\le Chp_k/w_k$ and $p_k/w_k\le C$. So $\mathbb EU_k^2=2n(n-1)v_k(1+o(1))$.
- $\mathrm{Var}R_k\le Cnp_k(hp_k/w_k)^2\ll n^2v_k$.
- The moment inequality for canonical $U$-statistics (decoupling and Rosenthal's inequality twice) gives $\mathbb EU_k^4\le C\big[n^4v_k^2+n^3\mathbb E(\mathbb E[\kappa_k^2|X])^2+n^2\mathbb E\kappa_k^4\big]\le C\big[n^4v_k^2+n^3v_k\,hp_k/w_k+n^2v_k\big]$. Up to terms of smaller order this is $O(n^4v_k^2)$ if $np_k\ge1$ and $n^2v_k\ge1$. Both hold for small $\kappa$, since $n^2v_k\ge n^{5/3-C\kappa}$.

By Hölder $\mathbb E|Z|\ge(\mathbb EZ^2)^{3/2}(\mathbb EZ^4)^{-1/2}$, so $\mathbb E|\Delta_k|\ge c\,\frac{\nu^*}n\sqrt{v_k}\ge c\frac{\sqrt{m_0}}np_kw_k^{-1/2}$.

*Conclusion.* $\Gamma_n\ge M(G^*)-n^{-2}-\mathbb EL(\hat G)\ge c\,\frac{\sqrt{m_0}}n\sum_{k=K}^{2K}k^{-1+c'}-2n^{-2}\ge c\,n^{-5/6+\kappa c'}$. $\square$

## What was checked, and against what

[tail_sigma.py](../sim/regular/tail_sigma.py) (10 s):
- Lemma 1(a), (b), (c) for $\lambda\in[10^{-4},300]$: hold. The log Laplace transform of $g$ is at most $0.50\,t^2\mathrm{Var}$ for $2\lambda t\le1$ (Bernstein needs $0.72$).
- The comparison inequality in Lemma 2 on 20000 random cases, with many observations near edges: no violation.
- Identities (0) in exact arithmetic for five values of $\sigma$.
- The two-phase gain: standard deviation within 3% of $\sqrt{2\nu\int{\rm bump}^2}/n$, and $\mathbb E|\Delta|/{\rm sd}\approx0.74$–$0.77$, from 1000 down to 5 observations per bin.

These are checks of the lemmas, not of the theorem's asymptotics, which no simulation can reach (all endpoint gains are powers of $\log n$).

**Audit of the note's Q9.** Its claim is right for both $\sigma=1$ and $\sigma=\frac32$. Changes here: only bumps $n^\kappa\le k\le2n^\kappa$ with small $\kappa$ are used instead of $n^\alpha\le k\le\sqrt n$, which removes all delicate conditions on counts and widths; the fourth moment, the diagonal term, the bias and the $H^\sigma$ cross terms are written out; and $E L(\hat G)$ is computed by an exact decomposition.

## Not proved, and fragile points

1. **Endpoint under (S) alone**, i.e. (S) and (T$_{1/6}$) without $f\in H^{3/2}$: open. Under (S) a shell of $s$ pieces is still worth at most $Cs^{1/8}Q^{3/4}$, but $\sum_kA_k$ may grow like $\log n$, and the bound above then exceeds $\gamma_n$ by up to $(\log n)^{1/8}$. The loss may be an artefact: a single piece has only $O(1)$ free phases for given $h$, so it should be worth $Cx_i$, not $C\sqrt{\log n}\,x_i$. A chaining version of Lemma 2 (single) would then probably settle it. Not carried out.
2. **Finer than powers of $\log|x|$.** Theorems A and B settle the exponent and the integral condition at the endpoint. They do not say what is needed exactly. For instance $P(\log|X|>s)=O(s^{-1/6})$ in place of (T$_{1/6}$) is not covered.
3. **No tail condition for very smooth $f$?** For $f\in\bigcap_\sigma H^\sigma$ any $\theta>0$ suffices. Whether some condition is needed is not addressed.
4. The steps most worth a referee's time: Lemma 2 (cells, ownership, at most two observations outside the cores); Step 5(i), that the count term is free of the grid once **all** bins beyond $R$ are taken together, while only the $g$ sums are split into top and rest; and Step 5(iv).
5. Everything about bins in a fixed $[-R,R]$ and the localization of $h$ is taken from Q1, Q2, Q4–Q7 and was not rechecked. In particular KMT and the Gaussian comparison are cited there.
6. The fourth moment bound for canonical $U$-statistics is cited in standard form, not proved.
