# Ratio one for the pilot on fine grids

**Status.** Written by an AI agent and refereed by another ([report](../reviews/ratio-one-referee.md)), who found Theorems 1, 3, 4 and Corollary 2 correct. The repairs of the remarks were not reread. No human has read it, and nothing here is in Lean.
**Proved on paper:** Theorem 1 (if the slope error of the pilot is smaller than a fixed power of $T/G$, then the pilot has the oracle's cuts up to a vanishing share, so the ratio of the counts tends to one), its Corollary 2 for kernel pilots on grids $n^{1/3}\ll G\le n^{1/3+c_0}$, Theorem 3 (the reduction in a corrected form), and Theorem 4 (the limit problem has infinite cost per unit length, so $e$ in the notes is not defined).
**Not proved:** the differentiability lemma, the limit of $m_f/(n^{4/15}G^{1/5})$, and ratio one on the whole range $n^{1/3}\ll G\ll n^{3/4}$ or for every pilot with (S). The power in Theorem 1 and the $c_0$ are not computed.
**Simulated:** section 6. The numbers support differentiability.

**For kernel pilots see now [ratio-one-general.md](ratio-one-general.md)**, with explicit exponents. Theorem 1 here is still the only result with equal cuts and for general pilots.

GL = [grid-law.md](grid-law.md), GG = [grid-general.md](grid-general.md), GP = [grid-pilots.md](grid-pilots.md), FG = [fine-grid-counts.md](fine-grid-counts.md).

**Setting.** $T=n^{1/3}$, $\lambda=G/T$, $w=\lambda^{-2/5}$, $J=Tw^{-1/2}=n^{4/15}G^{1/5}$. $K_q$ is the set of interior knots of a minimizer of $\int(H-q)^2$ over histograms with knots on the grid $\{i/G\}$ and empirical bin masses. $m_q$ is its number of occupied bins, $q=f$ for the oracle and $q=g$ for the pilot, $e=g-f$. For a set $K$ of knots let $\mathcal L_q(K)=n\int(H_K-q)^2$.

## 1. Results

**Theorem 1 (same cuts).** Let $f\in C^1[0,1]$ be a density with $\inf f>0$ and $\inf|f'|>0$. There are $A,c_0>0$ that depend on $f$ with the following property. Let $\lambda=G/T\to\infty$, $\lambda\le n^{c_0}$, and $\delta_n\to0$. Then there is $\epsilon_n\to0$ such that with probability tending to one
$$\#(K_g\,\triangle\,K_f)\le\epsilon_nT$$
for **all** $g$ with $\operatorname{Var}_{[0,1]}(g-f)\le\delta_n(\lambda\log n)^{-A}$ and all minimizers of both problems at once. Since $m_f\ge cT\lambda^{1/5}$ with probability tending to one (GL, Theorem 2(a)), $m_g/m_f=1+o_P(\lambda^{-1/5})$.

How $g$ depends on the sample does not matter. For absolutely continuous $e$ the variation is $\int|e'|$.

**Corollary 2 (kernel pilots).** Let also $f'\in C^\alpha$, $\alpha>0$, and let $g$ be the reflected Gaussian kernel estimate with $b=n^{-1/5}$, or any deterministic $b$ with $b\le n^{-s}$, $nb^3\ge n^s$ for some $s>0$. There is $c_0>0$, depending on $f$, $\alpha$ and $s$, such that $m_g/m_f\to1$ in probability, with the same cuts up to $o(T)$, for every $G$ with $T\ll G\le n^{1/3+c_0}$.
*Proof.* The bias of $e'$ is at most $Cb^\alpha$ away from the ends and has integral at most $Cb$ near them. The noise has $\mathbb E\int|\xi|\le C(nb^3)^{-1/2}$. So $\operatorname{Var}(e)\le n^{-s'}$ with probability tending to one, and $(\lambda\log n)^{-A}\gg n^{-s'}$ if $\lambda\le n^{c_0}$ with $c_0A<s'$. $\square$

This answers the question of GP, section 5, on a range of grids that is a power of $n$ wider than $G\asymp T$. GP, Theorem 1(c), has some unspecified $\Lambda_n\to\infty$ in place of $n^{c_0}$. **I do not know whether $c_0\ge\frac1{12}$, which the grid $n^{5/12}$ of the paper would need.** Section 6 suggests that the true condition for equal cuts is $nb^3\gg G/T$, that is $A=\frac12$ without logarithm.

**Theorem 3 (what the reduction needs).** Let $P^q_n(\beta)=\min_K\{\mathcal L_q(K)+\beta w^3|K|\}/(Jw^3)$, let $|\beta|\le b$, let $k^q_\beta$ be the number of knots of any minimizer divided by $J$, and let $0\le k_\beta^q\le M$ there. Put $D^q(\beta)=P^q_n(\beta)-P^q_n(0)$ and $\epsilon=\sup_{|\beta|\le b}|D^f-D^g|$. Then for every sample
* *(a)* $\ |k^g_0-k^f_0|\le(k^f_{-h}-k^f_h)+\frac{2\epsilon}h$ for $0<h\le b$,
* *(b)* $\ \int_{-b+h}^{b-h}|k^g_\beta-k^f_\beta|\,d\beta\le2hM+\frac{4\epsilon b}h$, so for $h=(2\epsilon b/M)^{1/2}\le b$ it is at most $4(2\epsilon bM)^{1/2}$.

So the ratio at price zero tends to one if (i) $\epsilon\to0$ and (ii) **the oracle alone** has $\lim_{h\to0}\limsup_n\Pr(k_{-h}^f-k_h^f>\eta)=0$ for all $\eta>0$. No limit of $D^f$ is needed. By (b), (i) alone gives $k^g_\beta-k^f_\beta\to0$ in $L^1$ for a price that is random and uniform in $[-b,b]$ (in units $w^3$), if $M$ is bounded in probability, that is, if $k^q_{-b}$ is tight. For the ratio one also needs $k^f_b$ bounded below. The converse needs neither. (GL and GP bound the counts at price zero only. For small $b$ their proofs should extend. This is not written out.)

**Theorem 4 (the limit problem has infinite mean cost).** Let $H_L$ be the least cost of a chain over $0<\ell<L$ in the limit problem of section 2, starting at $z=0$, *after* subtracting $\Delta^3/12$ for every jump $\Delta$ of $\tau$. There is an absolute $c>0$ with $\Pr(H_L\ge c\,L\log L)\to1$. Without the subtraction the mean is infinite already for $L=1$.

## 2. The limit problem, and the lemma restated

$\Pi$ is a Poisson process with intensity one on $(0,\infty)\times\mathbb R$, with points $(\ell_i,z_i)$. $\tau$ is an independent subordinator with $\mathbb E e^{-s\tau_\ell}=e^{-\ell\sqrt{2s}}$. It is the inverse of the local time at $0$ of a Brownian motion, $\tau_\ell\sim\ell^2/N^2$ with $N$ normal, and its jumps are the excursion lengths. A chain is a finite sequence of points with increasing $\ell$. A step with $\Delta t=\tau_{\ell'}-\tau_\ell$, $\Delta z=z'-z$ costs $\frac{(\Delta t)^3}{12}+\frac{(\Delta z)^2}{\Delta t}+\beta$. On $[0,L]$ the chain starts at time $0$, $z=0$ and ends at time $\tau_L$ with $z$ free.

*Where it comes from.* Bias and noise of a bin of length $l$ in natural units cost $\frac{l^3}{12}+\frac{(\Delta Z)^2}l$. At scale $w$ time is measured in $w$, height in $w^2$, cost in $w^3$, and the mesh is $w^{5/2}$. The grid points with $|Z-u|\lesssim w^2$ are then a Poisson process with intensity $dL_t\otimes dz$. I checked the algebra: splitting a step into $l_1+l_2=l$ at a point whose distance from the chord is $x$ changes the cost by $\beta-\frac{l\,l_1l_2}4+\frac{l\,x^2}{l_1l_2}$, the scaled form of (1) in GL, section 2.

**The lemma in the notes** is: "the least mean cost $e(\beta)$ per unit of $\ell$ is differentiable at $0$", together with "$\{E^q(\beta)-E^q(0)\}/(Jw^3)\to e(\beta)-e(0)$ for $q=f,g$".

**Three corrections.**
1. *$e$ is $+\infty$*, by Theorem 4. Only differences can have a meaning. Let $D_L(\beta)=\mathbb E[E_L(\beta)-E_L(0)]$, where the same jumps are subtracted from both terms, and let $N_L(\beta)$ be the number of knots. The right lemma is
$$\textbf{(D)}\qquad\lim_{h\to0}\ \limsup_{L\to\infty}\ \tfrac1L\,\mathbb E\{N_L(-h)-N_L(h)\}=0 ,$$
   and for a constant $c_*$ also **(E)**: $D_L(\beta)/L$ converges for $\beta$ near $0$. (E) does not follow from subadditivity, since a difference of two subadditive quantities is not subadditive. Given (E) with limit $\bar e$, (D) is differentiability of $\bar e$ at $0$.
2. *Item 1 of GG, 5.5, is false as stated.* It says that the least cost minus the cost of the coarse problem converges after division by $Jw^3$. By [many-knots-rate.md](many-knots-rate.md) $n\,\mathbb E(L_G-L_*)\asymp T\lambda^{-1/2}=Tw^{5/4}$, while $Jw^3=T/\lambda=Tw^{5/2}$. So the mean of the quotient tends to infinity like $\lambda^{1/2}$. (FG, section 4, notes these two orders.) The version with differences in GP is not affected.
3. *Item 1 is not a statement "about minimal costs only".* The common part $Tw^{5/4}$ must cancel to relative precision $o(w^{5/4})$. Gluing of upper and lower bounds does not give this. By Theorem 3(b) equality of the differences for $f$ and $g$ is equivalent to equality of the counts in $L^1$ over the prices, as long as the counts are bounded there. So it is as deep as the question itself.

The last step of the reduction is right: with $e$ replaced by $\bar e$, $E(\beta)\le E(0)+\beta w^3m$ gives $\bar e'(0+)\le\liminf m/J\le\limsup m/J\le\bar e'(0-)$.

**Proof of Theorem 3.** $k^q_\beta$ is a supergradient of the concave function $P^q_n$, so it is nonincreasing and
$$k_\beta^f\le\frac{D^f(\beta)-D^f(\beta-h)}h\le\frac{D^g(\beta)-D^g(\beta-h)}h+\frac{2\epsilon}h\le k^g_{\beta-h}+\frac{2\epsilon}h .$$
The same with $f,g$ exchanged, and to the right. So $|k^f_\beta-k^g_\beta|\le k_{\beta-h}^f-k_{\beta+h}^f+\frac{2\epsilon}h$. This is (a). Integrating a monotone function with values in $[0,M]$ gives (b). The converse in the last remark: integrate $k^f-k^g$ over $[0,\beta]$. $\square$

## 3. Why the ideas for differentiability do not close

* **Scaling plus concavity: fails, completely.** Let the price be $\beta$, the bias $\alpha(\Delta t)^3/12$, the noise $\sigma(\Delta z)^2/\Delta t$ and the intensity $\varrho$. Time, height and cost can be rescaled. So all four parameters reduce to one, which is $\beta$ up to a positive factor. Every scaling fixes $\beta=0$. The cost at $\beta=0$ is a pure power of the other parameters, so it is differentiable *along* the line $\beta=0$. That says nothing *across* it. The exceptional set of a concave function may contain $0$, and no scaling can move it. The shear $z\mapsto z+vt$ also preserves the law (it changes the cost by $2v\Delta z+v^2\Delta t$, which adds up to a boundary term), and it also fixes $\beta$.
* **Change of measure.** Differentiating in $\varrho$, $\alpha$, $\sigma$ determines the mean total bias, noise and removal cost of the knots at $\beta=0$. None of them is the number of knots. If the points carry independent random prices with a smooth density, a price shift is a change of measure, but its score sums over all points, not only the used ones, and gives no bound uniform in $L$.
* **Uniqueness of the optimal chain.** At a jump of $\tau$ of size $\Delta$ the chain wants knots close to both ends of the gap. Within $z$-range $R$ the best one is at distance $s\approx R^{-2}$. This costs $\Delta^2s+R^2/\Delta$, so $R\approx\Delta^{3/4}$, and the cost is of order $\sqrt\Delta$. **On every scale the randomness of one gap is of the same order as the cost of moving between two chains.** So I expect two optimal chains to merge with a positive probability per factor two in scale. Then the probability not to merge up to scale $r$ is a power $r^{-c}$ (simulated in section 6). But the chain picks its place among $r^C$ places, and a union bound compares $c$ with $C$. This is where I could not prove (D). The next section uses that this loss is harmless if one may pay a power of $\lambda$.

## 4. Proof of Theorem 1

Constants $c,C$ depend on $f$. Put $t=Tx$ ("natural time"), so the mesh is $1/\lambda$ in $t$. $Z=T^2(F_n-F)$ at grid points. For a bin $I$ of natural length $l$
$$\mathcal L_f(I)=\beta(I)+\frac{(\Delta_IZ)^2}l,\qquad\beta(I)=n\int_I(f-\bar f_I)^2,\qquad cl^3\le\beta(I)\le Cl^3 .$$
Bias is superadditive: $\beta(I)\ge\beta(I_1)+\beta(I_2)$ for disjoint $I_1,I_2\subset I$. A split of $I$ into lengths $l_1,l_2$ raises the bias saving to at least $c_1^2l\,l_1l_2/4$, $c_1=\inf|f'|$, and costs $\frac{l\,x^2}{l_1l_2}$ in noise, where $x$ is the distance of $Z$ from its chord. So
$$\text{the split pays if }|x|<\tfrac12c_1l_1l_2.\tag{4.1}$$

**Parameters.** $R_1=C\log n$. $R=(\lambda\log n)^{C_2}$ with $C_2$ large. Windows $W_k$ of natural length $R$ partition $[0,1]$, and $W_k^*=W_{k-1}\cup W_k\cup W_{k+1}$. Let $\theta_0=(\lambda R)^{-A_1}$ with $A_1$ large, and $V=\operatorname{Var}(e)$. We take $c_0$ so small that $(\lambda R)^{10}\le T$ and that a cell has at least $n^c$ observations.

**Step 0 (all intervals).** With probability tending to one $|\Delta_IZ|^2\le Cl\log n$ for all grid intervals (Bernstein), and all cells are occupied.

**Step 1 (long bins).** No bin of $K_f$ is longer than $R_1$: a split at the middle has $x^2\le Cl\log n$, and (4.1) holds as $l^3\ge C\log n$. A bin of $K_g$ longer than $R_1$ has $\operatorname{Var}_I(e)\ge cl/T$. Otherwise in (1) of GP $|\Delta_e|$ and $|\delta|$ are at most $\frac18|\Delta_f|$, and the split at the middle pays. These bins are disjoint, so their total natural length is at most $CTV$, and they touch at most $CTV$ windows.

**Step 2 (change of cost).** Let $K,K'$ be two sets of knots that agree outside an interval $I_0$ of natural length at most $3R$ with ends in both, and any bins inside $I_0$. By GP (3), with $c$ a value of $e$ on $I_0$,
$$\bigl|\{\mathcal L_g(K)-\mathcal L_g(K')\}-\{\mathcal L_f(K)-\mathcal L_f(K')\}\bigr|\le2\operatorname{Var}_{I_0}(e)\,n\!\int_{I_0}|H_K-H_{K'}|\le C\lambda R^3\,T\operatorname{Var}_{I_0}(e).\tag{4.2}$$
Indeed $n\int_I|H-f|\le CTl^2+T|\Delta_IZ|$ for each bin, there are at most $4\lambda R$ bins, and $|\Delta_IZ|\le R$.

**Step 3 (forced knots).** *There are $C_1$ and, for each grid point $i$ at natural distance at least $3R_1$ from $0$ and $T$, an event $\mathcal F_i$ about the counts within distance $2R_1$ of $i$, such that $\Pr(\mathcal F_i)\ge c\lambda^{-C_1}$, and on $\mathcal F_i$ (and step 0) $i$ belongs to every $K_f$, and to every $K_g$ whose bins within distance $2R_1$ of $i$ are no longer than $R_1$, provided $T\operatorname{Var}(e)\le\theta_0$ on that neighbourhood.*

Take $i$ as origin, $Z(0)=0$. $C'$ is a large constant, $D_0$ is large after $C'$, $M_0=C'D_0$, $K=(CC')^{1/2}D_0^2$, and $\tau_1,t_1,\varepsilon$ are small, chosen last. $\rho=D_0+\tau_1$. $\mathcal F_i$ is the event that at all grid times

* (E1) $\sqrt{|t|}\le Z(t)\le2K$ for $0<|t|\le D_0$, and $Z(t)\ge K$ for $2t_1\le|t|\le D_0$,
* (E2) $-1-\varepsilon\le Z(t)\le2K$ for $D_0\le|t|\le\rho$, and $|Z(t)+1|\le\varepsilon$ for $\rho\le|t|\le M_0$,
* (E3) $|Z(t)|\le|t|$ for $M_0\le|t|\le2R_1$.

*So the origin is the tip of a sharp dip of $Z$ between two high excursions of natural length, and the land outside lies lower.*

*Probability.* On one side, at the times $t_j=2^j/\lambda\le t_1$ ask that $Z(t_j)\in[2,3]\sqrt{t_j}$ and $Z\ge\sqrt2\sqrt{t_j}$ on $[t_j,t_{j+1}]$. Given the past each step has probability at least $p>0$, since cells have at least $n^c$ observations and Donsker's theorem applies uniformly in $j$. There are $\log_2(\lambda t_1)$ steps. This is the factor $\lambda^{-C_1}$. The rest is a tube around a fixed continuous path on $[t_1,M_0]$, of positive probability, and (E3), of positive probability by Kolmogorov's inequality on dyadic pieces.

*Forcing for $f$.* Let $P$ be a minimizer, or more generally a set of knots whose cost cannot be lowered by more than $c\lambda^{-1/2}$ ($c$ small) by the changes below. Suppose $0\notin P$.

(a) *$P$ has a knot in $[-M_0,-\frac{M_0}2]$ and one in $[\frac{M_0}2,M_0]$.* If not, some bin $(y_1,y_2)$ covers one of them, say the left one, and $y_2-y_1\le R_1$. Split at $-\frac34M_0$. Then $l_1,l_2\ge\frac{M_0}4$ and $|Z(y_1)|\le M_0+l_1$, $|Z(y_2)|\le2K+M_0+l_2$. So $|x|\le2+2K+2M_0+\frac{2l_1l_2}l$, $\frac{l_1l_2}l\le\frac{2l_1l_2}{M_0}$. As $l_1l_2\ge M_0^2/16$ and $K\ll M_0^2$ for large $C'$, (4.1) holds.

Let $a$ be the last knot in $(-\infty,-\rho]$ and $b$ the first in $[\rho,\infty)$. So $|a|,b\le M_0$ and $Z(a),Z(b)=-1\pm\varepsilon$. Let $\delta$ be a small constant with $\varepsilon^2\ll\delta$. Let $Q$ be $P$ with all knots in $(a,b)$ replaced by $0$, and also by $-\rho$ if $a<-\rho-\delta$, and by $\rho$ if $b>\rho+\delta$. On $(a,b)$ the noise of $Q$ is at most $\frac{2(1+\varepsilon)^2}{D_0}+\frac{8\varepsilon^2}\delta$. Its bias is at most $\beta(a,-\rho)+\beta(\rho,b)$ plus $2B$, where $B$ is the bias of one bin of length $\rho+\delta$. (If $-\rho$ is not inserted, drop $\beta(a,-\rho)$.) Locally $f'$ is constant up to $o(1)$, so biases of equal lengths are equal up to a factor $1+o(1)$.

(b) *$P$ has a knot in $(-D_0,D_0)$, and all such knots have $|t|<2t_1$.* If there is none, a bin contains $(-D_0,D_0)$, and by superadditivity the bias of $P$ is at least $\beta(a,-\rho)+\beta(\rho,b)+8(1-o(1))B$, up to small constants. So $Q$ is cheaper by about $6B$ minus $O(1)$. If there is a knot with $Z\ge\frac K2$, the noise of $P$ on $(a,b)$ is at least $\frac{K^2}{8M_0}$, which exceeds $2B+1$ by the choice of $K$. The bias of $P$ still contains $\beta(a,-\rho)+\beta(\rho,b)$.

(c) *Let $a'$, $b'$ be the last and first knots of $P$ with $a'\le-D_0$, $b'\ge D_0$. Then $Z(a'),Z(b')\le-\frac12$.* The bias of $P$ on $(a,b)$ is at least $\beta(a,-\rho)+\beta(\rho,b)$ plus the biases of $(-D_0,-2t_1)$ and $(2t_1,D_0)$. So the bias of $Q$ exceeds that of $P$ by $o(1)$ only, as $\tau_1,t_1,\delta\to0$. As $Q$ is not cheaper, the noise of $P$ on $(a,b)$ is at most $\frac3{D_0}$. If $Z(a')>-\frac12$ then $a'\ne a$, and by Cauchy and Schwarz $a'-a\ge\frac{D_0}{13}$. The first bin $(a,q)$ of $P$ in $(a,b)$ has $q\in(-\rho,-D_0]$, so it is longer than $\frac{D_0}{14}$. The same bound gives $Z(q)\le\sqrt{3M_0/D_0}=\sqrt{3C'}$. Its midpoint lies where $|Z+1|\le\varepsilon$. So $|x|\le\sqrt{3C'}+1$, and (4.1) holds for $D_0$ large after $C'$. This is a contradiction.

(d) *The end.* Let $Q'$ be $P$ with the knots in $(a',b')$, all in $(-2t_1,2t_1)$, replaced by $0$. Let $p$ be the one with the largest $|p|=:t^*\ge\frac1\lambda$, say $p<0$. Put $s_a=-Z(a')$, $s_b=-Z(b')$, both in $[\frac12,2]$. By (E1) $Z(p)\ge\sqrt{t^*}$. So the noise of $P$ on $(a',b')$ minus that of $Q'$ is at least
$$\frac{(s_a+\sqrt{t^*})^2}{|a'|-t^*}-\frac{s_a^2}{|a'|}+\frac{s_b^2}{b'+t^*}-\frac{s_b^2}{b'}\ \ge\ \frac{\sqrt{t^*}}{M_0}-Ct^* .$$
The bias of $Q'$ is larger by at most $CM_0^2t^*$. For $t_1$ small $Q'$ is cheaper by at least $\frac{\sqrt{t^*}}{2M_0}\ge c\lambda^{-1/2}$. This contradiction proves the claim for $f$.

*Forcing for $g$.* By (4.2) all comparisons change by at most $C\lambda R^3\theta_0\ll\lambda^{-1/2}$. $\square$

A window contains $R/(CR_1)$ disjoint neighbourhoods. For $C_2>C_1+2$ the probability that some window (other than the first and the last) contains no $i$ with $\mathcal F_i$, at distance at least $3R_1$ from its ends, is at most $n^{-5}$. (Poisson model, then the sample, at the cost of a constant since a window has mass below $\frac12$.)

**Step 4 (near ties are rare).** For grid points $a<p<b$ in one $W^*_k$ let $V_{ab}^p$ and $V_{ab}^{\neg p}$ be the least $\mathcal L_f$ over the partitions of $[a,b]$ that have, or do not have, the knot $p$. *For $0<s\le1$*
$$\Pr\{|V_{ab}^p-V_{ab}^{\neg p}|\le s\}\le C(\lambda R)^2\Bigl\{(s\lambda R)^{1/2}+\frac{\lambda^{1/2}}T\Bigr\}+n^{-5}.\tag{4.3}$$
*Proof.* Condition on all counts except those of the two cells next to $p$, and on the sum $M$ of these two. Then $V^{\neg p}_{ab}$ is fixed. $V^p_{ab}$ is a function of the count $k$ of the left cell, and it is the least of at most $(4\lambda R)^2$ functions, one for each choice of the two knots next to $p$. Each is a quadratic in $k$ with leading coefficient $\frac1n\bigl(\frac1{|I_1|}+\frac1{|I_2|}\bigr)\ge\frac{2T}{3nR}=:\kappa$. The set $\{k\in\mathbb R:|\kappa'(k-k_0)^2-u|\le s\}$ with $\kappa'\ge\kappa$ consists of at most two intervals of total length at most $2(2s/\kappa)^{1/2}$. So at most $C(\lambda R)^2\{(snR/T)^{1/2}+1\}$ integers $k$ are possible. $k$ is binomial with $M$ trials and a success probability near $\frac12$. With $M\ge cn/G$ each value has probability at most $C(G/n)^{1/2}=C\lambda^{1/2}/T$. Finally $(nR/T)^{1/2}\lambda^{1/2}/T=(\lambda R)^{1/2}$. $\square$

**Step 5 (end).** Call $W_k$ *good* if it is not one of the first or last two windows, $T\operatorname{Var}(e)\le\theta_0$ on $W_k^*$, and no bin of $K_g$ longer than $R_1$ touches $W_k^*$. By step 1 there are at most $C\,TV/\theta_0+C$ windows that are not good. Each has at most $C\lambda R$ grid points.
Let $W_k$ be good. By step 3 $W_{k-1}$ and $W_{k+1}$ each contain a common knot of $K_f$ and $K_g$. Let $p\in W_k$ be in exactly one of the two sets, and let $a<p<b$ be the common knots next to $p$. They lie in $W_k^*$. Let $O_f,O_g$ be the two partitions of $[a,b]$. Each is optimal for its own cost there. So by (4.2)
$$0\le\mathcal L_f(O_g)-\mathcal L_f(O_f)\le C\lambda R^3\theta_0=:s_0 .$$
If $p\in K_g$, then $V^{\neg p}_{ab}=\mathcal L_f(O_f)\le V^p_{ab}\le\mathcal L_f(O_g)$. If $p\in K_f$, then $V^p_{ab}=\mathcal L_f(O_f)\le V_{ab}^{\neg p}\le\mathcal L_f(O_g)$. **In both cases $|V_{ab}^p-V^{\neg p}_{ab}|\le s_0$, an event about the sample alone.** So the dependence of $g$ on the sample does no harm. By (4.3) and a union over $a,p,b$ the probability that $W_k$ contains such a $p$ is at most
$$C(\lambda R)^5\{(s_0\lambda R)^{1/2}+\lambda^{1/2}T^{-1}\}\le(\lambda R)^{-2}$$
for $A_1$ large and $c_0$ small. Hence the mean number of points of $K_f\triangle K_g$ in good windows is at most $C\frac TR\cdot\lambda R\cdot(\lambda R)^{-2}\le CT/(\lambda R^2)$. The other windows hold at most $C\lambda R(TV/\theta_0+1)=CTV(\lambda R)^{A_1+1}+C\lambda R$. With $(\lambda R)^{A_1+1}\le(\lambda\log n)^A$ and $V\le\delta_n(\lambda\log n)^{-A}$ this is $o(T)$. $\square$

**The same proof for prices.** A price $\beta'$ per bin changes the comparisons by at most $4\lambda R|\beta'|$. *So with probability tending to one all minimizers of $\mathcal L_f+\beta'|K|$ with $|\beta'|\le(\lambda\log n)^{-A}$ have the same knots up to $o(T)$.* So there is no jump of the count between prices $\pm(\lambda\log n)^{-A}$. It is open for prices $\pm hw^3$ with $h\to0$ slowly.

**The same price in both problems.** *Let $b$ be fixed. Theorem 1 holds with the price $\beta w^3$ per bin in both problems, for every $|\beta|\le b$, and the bounds are uniform in $\beta$.* Step 2 does not change, since the price is the same for $f$ and $g$. In step 3 (a) adds one knot, which costs $O(w^3)$. (b) and (c) change by at most $CM_0\lambda\cdot b\lambda^{-6/5}\to0$. In (d) $Q'$ has at most $2\lambda t^*$ knots fewer than $P$ and never more, which costs at most $2bt^*\lambda^{-1/5}\ll\sqrt{t^*}/M_0$. In step 4 the price only shifts the constants of the quadratics.
So the mean of $\int_{-b}^b|k^f_\beta-k^g_\beta|d\beta$ tends to zero, up to events of vanishing probability. $D^f-D^g$ is the integral of $k^f-k^g$. **This gives (i) of Theorem 3 for the pilots of Theorem 1.**

**The weakest points.** (1) Step 3, the choice of the constants $C',D_0,\tau_1,t_1,\varepsilon,\delta$ and part (c). (2) The uniform lower bound $p$ in the probability of (E1). (3) The conditions on $f$. $\inf|f'|>0$ is used in every window. If $f\in C^1$ has zeros of $f'$ in a null set, the proof works on every closed interval without zeros, once long bins that leave it are excluded as in GP, Theorem 1. For the ratio one would also need that both fits have few knots near the zeros. For $f$ this is GL, Theorem 2(b). For $g$ it should follow from GP, 4.1, but I have not checked its constants.

## 5. Proof of Theorem 4

*Raw cost.* $\mathbb E\sum\Delta^3=\infty$ since the jumps have density $(2\pi)^{-1/2}\Delta^{-3/2}$. Every chain pays at least $\sum\Delta^3/12$.

*Reduced cost.* **Idea:** near a gap of size about $4^k$ the chain needs one of a sparse set of points, or pays $2^k$. The moves needed for different $k$ live on different scales, and their energies add. Each $k$ costs of order $L$.

Let a bin have duration $D$ and largest jump $\Delta$, $s=D-\Delta$. As $\sum_{\rm jumps}\Delta_i^3\le\Delta^2D$, its reduced bias is at least $\frac{D(D^2-\Delta^2)}{12}\ge\frac{D^2s}{12}$. A *$k$-gap* is a jump in $[4^k,4^{k+1})$. Let $\sigma\in(0,1)$ be small and $S_k=\sigma4^{-3k/2}$. A $k$-gap is *served* if it is the largest jump of its bin and the right end of the bin is a point of $\Pi$ at most $S_k$ after the gap. If the largest jump of a bin is not served (and the bin is not the last one), then $s\ge S_k$ and the bin pays at least $\sigma2^k/12$. The other jumps $\Delta_i$ of a bin have $s\ge\sum\Delta_i$, so it pays at least $\sum\Delta_i^3/12$. With $U_k$ the number of $k$-gaps not served, except possibly one, the reduced bias is at least $\frac\sigma{24}\sum_k2^kU_k$.

Let $\zeta(t)$ be the linear interpolation of the chain, $v=\zeta'$, and $v=0$ after $\tau_L$. The noise is $\int v^2$. $\mathsf E_m$ averages over dyadic intervals of length $4^m$ in $t$. By orthogonality $\int v^2\ge\sum_m\kappa_m$, $\kappa_m=\|\mathsf E_mv-\mathsf E_{m+1}v\|_2^2$.

Fix $k$ with $1\le k\le k_L:=\frac14\log_2L$. Let $\mathcal J_k$ be the set of dyadic intervals $J=[a_J,b_J)$ of length $4^{k+2}$ that contain a $k$-gap $g=[l,r)$ with $r+S_k\in J$ such that $\tau$ needs at most $\sigma^{1/4}2^{-3k/2}$ of $\ell$ after $g$ to gain more than $S_k$. By scaling and the strong Markov property, $n_k=|\mathcal J_k|\ge cL2^{-k}$ for all these $k$, with probability tending to one, and $c$ does not depend on $\sigma$ small. Choose one such $g$ in each $J$. If $g$ is served by the point $(\ell_p,z_p)$ at time $t_p$, then $\zeta$ is linear on $[l,t_p]$, and $g$ contains a dyadic interval of length $4^{k-1}$, on which $\mathsf E_{k-1}v$ is the slope of $\zeta$. So with $u_J$ the mean of $v$ on $J$ and $\rho_J=\int_J(\mathsf E_{k-1}v-u_J)^2$
$$|z_p-\zeta(a_J)-u_J(t_p-a_J)|\le C2^k\rho_J^{1/2}\le2^{3k/2}\qquad\text{if }\rho_J\le\eta_02^k .\tag{5.1}$$
$\eta_0$ is absolute, and $\sum_J\rho_J\le\kappa_{k-1}+\kappa_k+\kappa_{k+1}$.

*Union bound.* Suppose $H_L\le\eta L\log L$. Describe all $(\zeta(a_J),u_J)$, $J\in\mathcal J_k$, up to an error $2\cdot2^{3k/2}$ on $J$, by rounding the values of $(\mathsf E_m-\mathsf E_{m+1})v$ on dyadic intervals of length $4^m$, $m\ge k+2$, whose parent meets the range of $\tau$, to multiples of $c2^{3k/2}4^{-m}2^{-(m-k)}$. (The integral of $(\mathsf E_m-\mathsf E_{m+1})v$ over a parent is zero, so the position error at level $m$ comes from at most three intervals. The errors sum over $m$.) At the top, where $4^m\ge\tau_L$, one more number is rounded.
With probability tending to one at most $C(L2^{-m}+\log L)$ dyadic intervals of length $4^m$ meet the range of $\tau$ on $[0,L]$, for all $m$, since two such intervals to the right of a point take $\ell$ at least the passage time of level $4^m$. The rounded integer on an interval with energy $e_I$ is at most $C(e_I2^{-m})^{1/2}2^{5(m-k)/2}$. The number of integer vectors with $\sum2\log(1+|n_I|)\le\Lambda$ is at most $e^\Lambda C^{\#}$, $\#$ the number of entries. By concavity of the logarithm the vectors we need have
$$\Lambda_k\le CL2^{-k}\Bigl\{C+\sum_{j\ge0}2^{-j}\log\Bigl(1+\frac{\kappa_{k+2+j}}L\Bigr)\Bigr\}+(\log L)^C .$$
Summed over $k\le k_L$ the inner sums are at most $\frac2L\sum\kappa_m\le2\eta\log L$. So for $\eta$ small they are at most $1$ for at least half of the $k$. For these $k$ there are at most $e^{C_3L2^{-k}}$ vectors, and $C_3$ does not depend on $\sigma$.
Fix $\tau$ and one vector. For the chosen gaps the events "there is a point of $\Pi$ within $S_k$ after $g$ at distance at most $3\cdot2^{3k/2}$ from the rounded line" are independent, with probability at most $6\cdot2^{3k/2}\sigma^{1/4}2^{-3k/2}=6\sigma^{1/4}$. The probability that at least half of them occur is at most $2^{n_k}(6\sigma^{1/4})^{n_k/2}$. For $\sigma$ small this beats $e^{C_3L2^{-k}}$, since $n_k\ge cL2^{-k}\ge cL^{3/4}$.
So with probability tending to one, for each such $k$ at least half of the $J\in\mathcal J_k$ have $\rho_J>\eta_02^k$ or a chosen gap that is not served. Hence $2^k(U_k+1)+\eta_0^{-1}(\kappa_{k-1}+\kappa_k+\kappa_{k+1})\ge\frac c2L$. Sum over at least $k_L/2$ values of $k$: the left side is at most $CH_L+CL^{1/4}$. So $H_L\ge c'L\log L$. $\square$

*Meaning for the sample.* Gaps are cut off at natural length one, that is $\Delta\approx1/w$. So I expect a term of order $T\lambda^{-1}\log\lambda$ in the minimal cost, between $T\lambda^{-1/2}$ and the scale $T\lambda^{-1}$ of the count. It should not depend on the price to first order. This is a heuristic.

## 6. Simulations

Scripts and output in [sim/ratio_one](../sim/ratio_one). `limit.cpp` solves the limit problem by an exact dynamic program (pruned, checked against the program without pruning). Jumps are truncated at $L^2/4$, and $|z|\le L^{3/2}$. In about 6% of the samples the pruned program found no chain past a very long gap. They are left out of the count table, which may bias it slightly. Counts are taken in the middle half of $[0,L]$. All prices use the same environment.

**Does the density of knots jump at price zero?** Table: $\{N(-\beta)-N(\beta)\}/N(0)$, standard error in brackets.

| $L$ | samples | $N(0)$ per unit | $\beta=0.0125$ | $0.025$ | $0.05$ | $0.1$ | $0.2$ | $0.4$ |
|---|---|---|---|---|---|---|---|---|
| 64 | 567 of 600 | 1.382 (0.007) | 0.0195 (0.0008) | 0.0357 (0.0011) | 0.0629 (0.0016) | 0.1103 (0.0020) | 0.1856 (0.0026) | 0.3042 (0.0031) |
| 128 | 220 of 240 | 1.410 (0.009) | 0.0197 (0.0011) | 0.0346 (0.0013) | 0.0600 (0.0019) | 0.1074 (0.0025) | 0.1796 (0.0033) | 0.2869 (0.0036) |
| 256 | 94 of 100 | 1.415 (0.008) | 0.0212 (0.0012) | 0.0365 (0.0014) | 0.0635 (0.0022) | 0.1086 (0.0026) | 0.1824 (0.0031) | 0.2932 (0.0035) |
| 512 | 13 of 14 | 1.403 (0.016) | 0.0227 (0.0024) | 0.0362 (0.0033) | 0.0666 (0.0040) | 0.1105 (0.0041) | 0.1852 (0.0047) | 0.2887 (0.0084) |

A jump would show as a limit above zero as $\beta\to0$ that is reached for large $L$. **The difference is about $0.7\beta^{0.8}$ for $\beta\le0.2$ and shows no growth with $L$ beyond the errors.** This discriminates between the two cases on scales up to $L=512$ ($\Delta$ up to $6\cdot10^4$). It supports (D) and (E). A slow growth cannot be excluded: at $\beta=0.0125$ the values rise from $0.0195$ to $0.0227$, about one standard error.

**Theorem 4.** The median of the reduced cost over $L$ is $4.9$, $6.7$, $8.0$, $12.4$ at $L=64,128,256,512$ (the last from 14 samples only). It grows, by one to two units for each of the first two doublings. This agrees with $L\log L$, but does not identify the logarithm.

**Merging of optimal chains** ($L=64$, 600 samples, price $0$). Two chains start at height difference $x$ and share the knot at $L/4$, $L/2$, $3L/4$ with these frequencies. The scale $L^{3/2}$ is the one of section 3.

| $x/L^{3/2}$ | 0.0156 | 0.05 | 0.1 | 0.2 | 0.4 | 1 |
|---|---|---|---|---|---|---|
| $L/4$ | 0.87 | 0.68 | 0.49 | 0.27 | 0.10 | 0.01 |
| $L/2$ | 0.93 | 0.82 | 0.69 | 0.49 | 0.22 | 0.05 |
| $3L/4$ | 0.95 | 0.87 | 0.77 | 0.61 | 0.36 | 0.10 |

**The forced knot of step 3** (`forced.cpp`). Random paths with (E1), (E2) and a short random continuation, constants as small as $D_0=2$ to $4$, with $\sqrt{t_1}$ small against $D_0^{-3}$: the origin was a knot in 68 of 68 cases, also for a slightly perturbed cost. With $t_1$ much too large it fails (0 of 20), as the proof predicts, and at the border it holds in part (8 of 10). **The proof does not follow from this test**, whose constants are not those of the proof.

**When are the cuts the same?** With GP's program ($f=1+\frac12\cos\pi x$), the share of moved knots $\#(K_g\triangle K_f)/(m_g+m_f)$ against $\chi=(G/(T\,nb^3))^{1/2}$, new runs at $n=10^{10}$ (20 samples, 5 at $G=64T$):

| $G/T$ | $nb^3$ | $\chi$ | moved | ratio |
|---|---|---|---|---|
| 4 | 5000 | 0.03 | 0.026 | 1.002 |
| 16 | 5000 | 0.06 | 0.050 | 1.002 |
| 4 | 500 | 0.09 | 0.066 | 1.006 |
| 64 | 5000 | 0.11 | 0.082 | 1.001 |
| 16 | 500 | 0.18 | 0.130 | 1.010 |
| 4 | 50 | 0.28 | 0.151 | 1.026 |
| 64 | 500 | 0.36 | 0.215 | 1.011 |
| 16 | 50 | 0.57 | 0.296 | 1.037 |
| 4 | 5 | 0.89 | 0.305 | 1.083 |
| 64 | 50 | 1.13 | 0.441 | 1.047 |
| 16 | 5 | 1.79 | 0.539 | 1.118 |
| 64 | 5 | 3.58 | 0.712 | 1.157 |

The moved share is close to one function of $\chi$, and about $0.8\chi$ for small $\chi$. **Heuristic:** a slope error $\eta=(nb^3)^{-1/2}$ acts on the fit like a force. The fit can yield by $w^{5/4}$ in natural units at a cost of order $w^{5/2}$, so it moves when $\eta w^{5/4}\gtrsim w^{5/2}$, that is $\eta\gtrsim(T/G)^{1/2}$. So the cuts should agree if and only if $nb^3\gg G/T$. The ratio of the counts is close to one far beyond this, and depends mostly on $nb^3$.

## 7. What is proved of the reduction to ratio one

| Step | Status |
|---|---|
| Squeeze of $m/J$ between one-sided derivatives | proved, section 2 |
| What is really needed: (i) equal cost differences for $f$ and $g$, (ii) no jump for the oracle | proved, Theorem 3 |
| Order $J$ of both counts | proved, GL and GP |
| $e$ as mean cost of the limit problem | infinite, Theorem 4. Replace it by differences |
| (D), no jump in the limit problem | **open**, supported by simulation |
| (E), existence of $\lim D_L/L$ | **open** |
| (i) for the pilot at scale $T^2/G$ | proved only for the pilots of Theorem 1, end of section 4. **Open** in general, and as deep as ratio one |
| (ii) for the sample | proved only for prices up to $(\lambda\log n)^{-A}$, section 4. **Open** for $h\to0$ after $n\to\infty$ |
| From the sample to the limit problem at scale $w$, near a fit chosen from the data | **open**. Not written anywhere |
| $m_g/m_f\to1$, $\lambda\le n^{c_0}$, $f\in C^1$, $\inf f,\inf\lvert f'\rvert>0$, error $\ll(\lambda\log n)^{-A}$ | **proved**, Theorem 1 |
| $m_g/m_f\to1$ for all $T\ll G\ll n^{3/4}$ under (S) | open |
| $m_f/J$ has a limit | open. Theorem 1 does not help, it compares two fits |

**Next steps.**
1. Lower the power $A$. If it could be brought near $\frac12$ and $c_0$ to $\frac1{12}$, a pilot with $b=n^{-1/5}$ would be covered on the grid $n^{5/12}$ of the paper, since there $nb^3=n^{2/5}\gg G/T=n^{1/12}$. The losses are in step 3 (density $\lambda^{-C_1}$ of forced knots) and in the union in step 4.
2. For (D): a union over chains, but scale by scale. If two chains for prices $\pm h$ differ on a stretch at scale $r$, their costs nearly tie there. A tie to relative precision $h$ should have a probability $\theta(h)\to0$ at each scale. A union over trees of places suggests that stretches of one scale cover a share of at most a power of $\theta(h)$. **What is missing is the sum over the scales.** It has $\log\lambda$ terms, so this would give ratio one for pilots with slope error $\eta$ if $\eta^c\log\lambda\to0$, not for every $\eta\to0$. This is a plan, not a proof.
