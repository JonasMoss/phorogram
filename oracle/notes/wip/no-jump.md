# No jump in the limit problem: what forgetting needs

**Status.** Written by an AI agent, not refereed. No human has read it, nothing is in Lean.
**(D) and (E) are not proved here.** What is proved:
* Theorem 1: a tightness statement (T) about one scale implies that the local law of the optimal chain forgets the far data. The full regeneration argument is written out.
* Corollary 2: (T) and a uniform integrability (U) imply (D) and (E).
* Proposition 3: (T) follows from two simpler statements, (C) about one block with fixed ends and (S) about the outside alone.
* Proposition 4: (U) follows from a bound on near ties at scale one.

**Open:** (C), (S), and the bound on near ties at scale one. The simulations of section 7 support (S). **They do not settle (C), and leave a logarithm possible there.** So (C) is the weakest point.

**Quoted:** only the setting and Theorem 4 of RO, and the counterexample and Lemma 1 of RG. No proof below rests on the last three. **Fails:** (T) is false for arbitrary far data (section 5, remark), so it is stated for the data that occur. **(J) of RG is not proved either** (end of section 8).

Marks: **[P]** proved here, **[H]** heuristic, **[N]** simulated. RO = [ratio-one.md](../ratio-one.md), RG = [ratio-one-general.md](../ratio-one-general.md). The plan is [ratio-one-plan.md](ratio-one-plan.md).

## 1. The state

**The problem** (RO, section 2). $\Pi$ is Poisson of intensity one on $(0,L)\times\mathbb R$, with points $x=(\ell_x,z_x)$. $\tau$ is the independent stable-$\frac12$ clock, $t_x=\tau_{\ell_x}$. We subtract $\Delta^3/12$ for each jump $\Delta$ of $\tau$. So a bin from time $s$ to time $t$ has bias
$$b(s,t)=\tfrac1{12}\Bigl\{(t-s)^3-\sum_{\text{jumps in }(s,t)}\Delta^3\Bigr\}\ge0,$$
and it costs $b(s,t)+\frac{(\Delta z)^2}{t-s}$. Each knot costs $\beta$, $|\beta|\le b$. The start is $(0,0)$, the end is at time $\tau_L$ with free height. $H$ is the least cost.

**Cutting a bin.** Cut a bin at a time $t$ between its ends, at the height of the chord. The noise does not change. The bias falls by the *junction*
$$\tfrac14uv(u+v),\qquad u,v\text{ the lengths of the two parts.}\tag{1.1}$$
A cut is not a knot and has no price.

**The block.** Fix $\ell_0$ and $r$. $g_-$ is the last jump of $\tau$ of size at least $r^2$ before $\ell_0$, at $\ell_-$. $g_+$ is the first one after $\ell_0+1$, at $\ell_+$. $B=(\ell_-,\ell_+)$, $t_-=\tau(\ell_-)$ is the time at the end of $g_-$, $t_+=\tau(\ell_+-)$ the time at the start of $g_+$, $T=t_+-t_-$. $\mathcal O$ is the $\sigma$-field of $\tau$ and of $\Pi$ outside $B$. Given $\mathcal O$, $\Pi\cap B$ is a Poisson process.

**The state.** $A(h)$ is the least cost of a chain from the start to a cut at $(t_-,h)$, by chains with knots left of $B$. $A'(h')$ is the same from a cut at $(t_+,h')$ to the end, with knots right of $B$. All prices of knots outside $B$ are included. $A$ and $A'$ are $\mathcal O$-measurable. Both are finite: no means are used anywhere.
For a finite set of points $\Sigma\subset B$ let $I_\Sigma(h,h')$ be the least cost inside $B$ of a chain from $(t_-,h)$ to $(t_+,h')$ with knots in $\Sigma$, or with no knot. Put
$$Z_\Sigma(h,h')=I_\Sigma(h,h')-\frac{(h'-h)^2}T,\qquad M_0=\inf_{h,h'}\Bigl\{A(h)+A'(h')+\frac{(h'-h)^2}T\Bigr\},$$
$$D(h,h')=A(h)+A'(h')+\frac{(h'-h)^2}T-M_0\ge0 .$$
So $D$ is known from the outside, and $Z$ comes from the inside. **By (1.1) a chain that crosses $t_-$ and $t_+$ at heights $h,h'$ costs at least $M_0+D(h,h')+Z_\Pi(h,h')$ plus its two junctions.**

**Shift and shear [P].** Let $\theta(\ell,z)=(\ell,z+a(\tau_\ell))$ with $a(t)=c+\gamma t$. For a chain from $(s,z)$ to $(t,z')$ inside $B$
$$\sum\frac{(\Delta z+\gamma\Delta t)^2}{\Delta t}=\sum\frac{(\Delta z)^2}{\Delta t}+2\gamma(z'-z)+\gamma^2(t-s).$$
The extra terms depend only on the ends. So $\theta$ maps optimal chains between fixed ends to optimal chains, and $Z_{\theta\Sigma}(h+a(t_-),h'+a(t_+))=Z_\Sigma(h,h')$. Given $\tau$, $\theta\Pi$ has the law of $\Pi$, for $a$ measurable with respect to $\mathcal O$. If we also replace $A(h)$ by $A(h-a(t_-))+2\gamma h$ and $A'(h')$ by $A'(h'-a(t_+))-2\gamma h'$ then $D$ is carried along and all total costs change by one constant. *The frame of the state* is the choice of $a$ for which the infimum $M_0$ is at $(0,0)$ (if it is attained, by a measurable choice).

**The state is semiconcave [P].** Let the best chain to $(t_-,h)$ have last knot at time $t_--u$ and last slope $s$. Then $u\ge r^2$, and
$$A(h+e)\le A(h)+2se+\frac{e^2}{r^2},\tag{1.2}$$
and the same on the right. If $T\le r^2$ and $\pi=\frac{h'-h}T$, moving $h$ by $e$ changes $D$ by at most $2(s-\pi)e+\frac{2e^2}T$. As $D\ge0$, the choice $e=-\frac12(s-\pi)T$ gives
$$(s-\pi)^2\le\frac{2D(h,h')}T.\tag{1.3}$$

## 2. The hypothesis and the results

$K$ is a fixed constant. $\mathcal Q_r(\ell_0)$ is the event $r^2/K\le T\le r^2$. It has probability at least $q(K)>0$ for large $r$, by scaling. For $Y>0$ the strips $S_\pm^Y$ are the points of $B$ within $\ell$-distance $Yr^{-3/2}$ of $\ell_-$, or of $\ell_+$. $\ell_0$ is uniform on $[0,L-1]$, independent of the rest.

> **(T)** For every $\varepsilon>0$ there are $u_0\ge1$, $M,A_0,K_2,y_0^{-1}<\infty$ such that for every $Y$, all $r\ge r_0(Y,\varepsilon)$, all $L\ge L_0(r)$ and all $|\beta|\le b$, conditionally on $\mathcal Q_r(\ell_0)$ the outside $\mathcal O$ is *good* with probability at least $1-\varepsilon$. Good means that there is a number $m=m(\mathcal O)$ such that, in the frame of the state:
> * (T1) $M_0$ is attained at $(0,0)$, and the last knot before $g_-$ and the first after $g_+$ of the chains for $A(0)$, $A'(0)$ are at time distance at most $K_2r^2$ from $t_-$, $t_+$.
> * (T2) The set $\{D\le Mr\}$ lies in $[-r^3,r^3]^2$ and meets at most $A_0$ squares of the grid with side $r^{3/2}$.
> * (T3) Given $\mathcal O$, with probability at least $1-\varepsilon$: $D+Z_\Pi\ge m-u_0r$ everywhere, and $D+Z_\Pi\ge m+2u_0r$ where $D>Mr$.
> * (T4) For all $x\in S^Y_-$, $y\in S^Y_+$ with $|z_x|,|z_y|\le y_0r^{3/2}$: given $\mathcal O$, with probability at least $1-\varepsilon$ there is a chain from $x$ to $y$ with other knots in $\Pi\cap B\setminus(S_-^Y\cup S_+^Y)$ and cost at most $m+u_0r$, prices of $x,y$ not counted.

So (T) allows several windows of heights that nearly tie. **It is weaker than the (T) of the plan, which asks for one window.** The windows may lie far from each other, up to the crude bound $r^3$. What must be bounded is their number.

> **(U)** $\displaystyle\lim_{M\to\infty}\sup_{L\ge1,|\beta|\le b}\frac1L\,\mathbb E\sum_{i<L}n_i\mathbf 1\{n_i>M\}=0$, where $n_i$ is the number of knots with $\ell\in[i,i+1)$.

**Theorem 1 [P, given (T)].** Let $n_{L,\beta}$ be the number of knots of the optimal chain in $[\ell_0,\ell_0+1]$. Then
$$\lim_{L_0\to\infty}\ \sup_{L,L'\ge L_0}\ \sup_{|\beta|\le b}\ d_{TV}\bigl(\text{law of }n_{L,\beta},\ \text{law of }n_{L',\beta}\bigr)=0 .$$
The same holds for the knots in $[\ell_0,\ell_0+a]$, $a$ fixed, up to an affine map $a(\tau)$ of the heights.

**Corollary 2 [P, given (T) and (U)].** $\mathbb EN_L(\beta)/L$ converges uniformly on $[-b,b]$ to a continuous $\nu$. So (D) holds, and $D_L(\beta)/L\to\int_0^\beta\nu$, which is (E). With (T) alone, (D) holds for the count $\sum_i\min(n_i,M)$, for each $M$, in the sense that its mean per unit length converges to a continuous function of $\beta$.

*Proof of Corollary 2.* By Theorem 1 $\nu^M_L(\beta)=\mathbb E\min(n_{L,\beta},M)$ is Cauchy as $L\to\infty$, uniformly in $\beta$. For fixed $L$ it is continuous in $\beta$. Indeed almost surely only finitely many chains have cost at most $H+1$ for some $|\beta|\le b$: a chain that reaches height $\zeta$ has noise at least $\zeta^2/\tau_L$ and at most $C L\zeta$ knots for large $\zeta$, so $\zeta$ is bounded. And at a fixed $\beta$ the optimal chain is unique almost surely, since the costs of two different chains differ by a function of the heights that is not constant on any open set. So near $\beta$ the chain does not change, and dominated convergence applies. A uniform limit of continuous functions is continuous. By (U) $\nu^M_L-\mathbb En_{L,\beta}$ is uniformly small for large $M$. (The interval $[\ell_0,\ell_0+1]$ meets two cells. This is harmless.) So $\mathbb EN_L(\beta)/L\to\nu(\beta)$ uniformly. $\beta\mapsto\mathbb E\{E_L(\beta)-E_L(0)\}$ is concave with derivative $\mathbb EN_L(\beta)$ almost everywhere, which gives (E). $\square$

## 3. Regeneration

The idea: *do not wait for a good place, make one.* Empty the strips next to the two gaps in all relevant windows. Then every chain must pay a large multiple of $r$ at the gaps, except through one inserted point $b$ after $g_-$ and one inserted point $c$ before $g_+$. This costs only a factor in the probability, because **the strips have height of order $r^{3/2}$ and length of order $r^{-3/2}$, so their area is bounded.** Inserted points raise no cost, deleted points lower none. So the bounds from below in (T3) survive the deletion.

**Constants, in this order.** $\varepsilon$. Then $u_0,M,A_0,K_2,y_0$ from (T). Then $\eta=\frac{u_0}{8K_2^2}$ (with $K_2\ge1$). Then $Y_1$, $K_1$, $y_1$: *on $\mathcal Q_r$ with probability at least $1-\varepsilon$ the clock needs from the end of $g_-$ a time in $[40u_0,K_1]\,r^{-3}$ for the $\ell$-length $Y_1r^{-3/2}$, and at most $\eta r^{-3}$ for the length $y_1r^{-3/2}$, and the same before $g_+$.* This is possible since these times have the law of $r^{-3}\tau_{Y_1}$ and $r^{-3}\tau_{y_1}$ up to the conditioning on $\mathcal Q_r$, which has a bounded effect. We call $\mathcal O$ good only if this holds too. Then $y_2=\min(y_0,\frac14)$, $w=y_2r^{3/2}$. Last $r\ge r_0$, so that $b\le\frac{u_0r}{100}$ and all powers of $r$ below are as large as needed. Write $S_\pm$ for $S_\pm^{Y_1}$ and $B^\circ=B\setminus(S_-\cup S_+)$.

**The regions.** Work in the frame of the state. $\mathcal C_-$ is the union of the grid intervals that are first projections of the at most $A_0$ squares in (T2). $\Gamma_-$ is the set of points of $S_-$ with height within distance $1$ of $\mathcal C_-$, or with $|z|\le w$. $\mathcal C_+,\Gamma_+$ are the same on the right. The area of $\Gamma_-\cup\Gamma_+$ is at most $a_0=2Y_1(A_0+3)$.
$s_-$ is the slope of the last bin of the chain for $A(0)$. $\mathcal B_-$ is the *box* of points with $\ell-\ell_-<y_1r^{-3/2}$ and height in $(0,w)$ if $s_-\le0$, in $(-w,0)$ if $s_->0$. $\mathcal B_+$ is the mirror image at $g_+$. The boxes have area $y_1y_2$. All these sets are $\mathcal O$-measurable.

**Lemma 1 (forced points) [P].** *Let $\mathcal O$ be good. Let $\Pi\cap(\Gamma_-\cup\Gamma_+)=\{b,c\}$ with $b\in\mathcal B_-$, $c\in\mathcal B_+$. Given this and $\mathcal O$, with probability at least $1-2\varepsilon$ the first knot in $B$ of the optimal chain is $b$ and the last one is $c$.*

*Proof.* Let $\Sigma=\Pi\cap B\setminus(\Gamma_-\cup\Gamma_+)$. By the independence of a Poisson process on disjoint sets $\Sigma$ has its unconditional law. $Z_\Sigma\ge Z_{\Pi}$ for a full process $\Pi\supset\Sigma$. So the event of (T3) holds for $Z_\Sigma$ with probability at least $1-\varepsilon$. (T4) uses only points of $B^\circ$, so it holds for $x=b,y=c$ with probability at least $1-\varepsilon$. We assume both.

*Upper bound.* Take the chain for $A(0)$, then $b$, then the chain of (T4), then $c$, then the chain for $A'(0)$. Let $u\in[r^2,K_2r^2]$ be the distance of the last knot before $g_-$ from $t_-$, and $v\le\eta r^{-3}$ the distance of $b$ from $t_-$. The first bin has bias $b(t_--u,t_-)+b(t_-,t_b)+\frac14uv(u+v)$, and the junction is at most $\frac12K_2^2\eta r+o(1)$. Its noise is $\frac{(s_-u+z_b)^2}{u+v}\le s_-^2u+\frac{w^2}{r^2}$, *since $s_-z_b\le0$ by the choice of the box*. The right side is the same. So the cost is at most
$$M_0+m+u_0r+K_2^2\eta r+2y_2^2r+2b+o(1)\le M_0+m+\tfrac{13}{10}u_0r .\tag{3.1}$$

*Removing $b$ and $c$.* Consider the part inside $B$, cut at $t_-$ and $t_+$, of a chain that uses $b$. The part before $b$ is no longer than $\eta r^{-3}$, and the whole is no longer than $r^2$. So by (1.1) taking out $b$ raises the cost by at most $\frac14\eta r+b$, and the noise falls. The same holds for $c$. So
$$I_{\Sigma\cup\{b,c\}}\ge I_\Sigma-\tfrac12\eta r-2b\ge I_\Sigma-\tfrac1{10}u_0r .\tag{3.2}$$

*Lower bound.* Let a chain have first knot $x$ and last knot $y$ in $B$, not $x=b$ and $y=c$. Say $x\ne b$. The case $y\ne c$ is the mirror image. Let it cross $t_\pm$ at $h,h'$.
(i) *$D(h,h')>Mr$.* By (T3) and (3.2) it costs at least $M_0+m+2u_0r-\frac1{10}u_0r$, more than (3.1).
(ii) *$D(h,h')\le Mr$ and $x\notin S_-$.* The first bin has a junction with $u\ge r^2$, $v\ge40u_0r^{-3}$. This is at least $\frac14r^4v\ge10u_0r$. So the cost is at least $M_0+m+(10-1-\frac1{10})u_0r$.
(iii) *$D(h,h')\le Mr$ and $x\in S_-$.* As $x\ne b$, $x\notin\Gamma_-$. Since $h\in\mathcal C_-$, $e=z_x-h$ has $|e|\ge1$. Start the inner chain at height $z_x$ in place of $h$. This saves the noise $\frac{e^2}v$, $v=t_x-t_-\le K_1r^{-3}$. By (1.2) $A(h)\ge A(z_x)-2|s||e|-\frac{e^2}{r^2}$, where by (1.3) and (T2)
$$|s|\le\frac{2r^3}T+\Bigl(\frac{2Mr}T\Bigr)^{1/2}\le3Kr .$$
So the cost is at least
$$A(z_x)+I_{\Sigma\cup\{b,c\}}(z_x,h')+A'(h')+|e|\Bigl(\frac{r^3}{2K_1}-6Kr\Bigr)\ge M_0+m-\tfrac{11}{10}u_0r+\frac{r^3}{4K_1},$$
by (T3) at $(z_x,h')$ and (3.2). This is more than (3.1).
(iv) *No knot in $B$.* The bin covers $B$ and both gaps. Its junction at $t_-$ is at least $\frac14r^4T\ge\frac{r^6}{4K}$. $\square$

Steps (i) to (iii) are the answer to the question why no relevant chain avoids the forced points. A chain in another window pays at the gap, since its strip is empty. A chain that comes from far in height to a point near the gap pays $r^3$, since it has only the time $r^{-3}$ for it. A chain in an irrelevant window loses by (T3).

## 4. The coupling

**Two systems.** Take $(L,\ell_0)$ and $(L',\ell_0')$ with the same price. The clocks as seen from $\ell_0$ and $\ell_0'$ have the same law, up to the ends of the intervals. So for fixed $\rho$ we may take them equal on $(\ell_0-\rho,\ell_0+\rho)$, up to a probability that tends to zero as $L,L'\to\infty$. We write as if $\ell_0'=\ell_0$. A prime marks the second system.

**Lemma 2 (one stage) [P].** *Let $\mathcal O$ and $\mathcal O'$ be good, with the same clock in $B$. There is an affine $a$, measurable with respect to $(\mathcal O,\mathcal O')$, such that for $\Pi'\cap B=\theta(\Pi\cap B)$ there is an event $\mathcal N$ that depends on $\Pi\cap(S_-\cup S_+)$ only, with*
$$\Pr(\mathcal N\mid\mathcal O,\mathcal O')\ge p=p(\varepsilon)>0,\qquad\Pr(\text{the knots in }B^\circ\text{ do not correspond under }\theta\mid\mathcal N,\mathcal O,\mathcal O')\le4\varepsilon .$$
*Proof.* Let $\theta$ carry the frame of $\mathcal O$ to the frame of $\mathcal O'$, plus the affine function that is $0$ or $\pm w$ at $t_-$ and $0$ or $\pm w$ at $t_+$, so that the height intervals of the boxes $\mathcal B_\pm$ go to those of $\mathcal B'_\pm$ at the times $t_\pm$. During the time $\eta r^{-3}$ this function moves by at most $2w\eta r^{-3}/T$, a vanishing part of $w$. So $\mathcal B^*_\pm=\mathcal B_\pm\cap\theta^{-1}\mathcal B_\pm'$ has area at least $\frac12y_1y_2$. $\mathcal N$ is the event that $\Pi$ has exactly one point in $\mathcal B^*_-$, exactly one in $\mathcal B^*_+$, and no other point in $\Gamma_-\cup\Gamma_+\cup\theta^{-1}(\Gamma'_-\cup\Gamma'_+)$. Its probability is at least $\frac14(y_1y_2)^2e^{-2a_0}=:p$. On $\mathcal N$ Lemma 1 applies to both systems, by the monotonicity used there, now with more points deleted. $\Pi'\cap B$ is a Poisson process given $(\mathcal O,\mathcal O')$, since $a$ is measurable with respect to these. So with probability at least $1-4\varepsilon$ the optimal chains pass through $b,c$ and through $\theta b,\theta c$, as first and last knots in $B$. Between them they are the optimal chains between fixed ends. By section 1 these correspond. $\square$

*The window must be known from the outside.* Here this is the measurability of $a$. The boxes are placed at the minimum of the state, not at the place where the chain goes in a given sample. That place depends on the inside. The emptied strips make the two agree.

**Proof of Theorem 1.** Fix $\varepsilon$. Let $r_j=a_1^j$ with $a_1$ large, $j_0\le j\le j_0+m$. Let $\mathcal Q^*_j$ be $\mathcal Q_{r_j}(\ell_0)$ together with: the two gaps of scale $r_{j+1}$ are not those of scale $r_j$, and $B_j\subset B^\circ_{j+1}$, $[\ell_0,\ell_0+1]\subset B_j^\circ$. For $a_1$ large, depending on $K$ only, and then $j_0$ large, $\Pr(\mathcal Q_j^*)\ge q/2$. Up to the length $1$, which does not matter as $j_0\to\infty$, $\mathcal Q_j^*$ is the event for $j=0$ moved by the scaling flow of the jumps of $\tau$ around $\ell_0$. This flow is mixing. So for $m\ge m(\varepsilon)$ at least $\frac q4m$ of the $\mathcal Q^*_j$ occur, with probability at least $1-\varepsilon$.
Go from large to small scales. At a scale with $\mathcal Q_j^*$, and $\mathcal O_j,\mathcal O_j'$ good, use the coupling of Lemma 2 in $B_j$. At the others use $\theta=\mathrm{id}$. If $\mathcal N_j$ occurs, stop and keep this coupling in $B_j$. If not, keep the points outside $B_{j'}$, $j'$ the next used scale, and draw the inside of $B_{j'}$ again. $\mathcal N_j$ depends on points outside $B_{j'}$ only. So the inside is still a fresh Poisson process, and both systems have the right law.
*A stage that is not good:* by (T) the mean number of $j$ with $\mathcal Q^*_j$ and $\mathcal O_j$ or $\mathcal O'_j$ not good is at most $4\varepsilon(m+1)$. So it is at least $\frac q8m$ with probability at most $C\varepsilon/q$. *No stop:* otherwise there are at least $\frac q8m$ good stages, and at each the conditional probability to stop is at least $p$. So the probability not to stop is at most $(1-p)^{qm/8}\le\varepsilon$ for $m$ large. *False stop:* given a stop at $j$ the knots in $B_j^\circ\supset[\ell_0,\ell_0+1]$ do not correspond with conditional probability at most $4\varepsilon$.
So the total variation distance is at most $C\varepsilon/q$ for $L,L'\ge L_0(\varepsilon)$. All bounds are uniform in $|\beta|\le b$, and $q$ does not depend on $\varepsilon$. $\square$

*No rate is needed*, neither in (T) nor in $p(\varepsilon)$, since $m$ is chosen last.

## 5. (T) from two simpler statements

The inside and the outside can be separated completely.

> **(C) One block.** Given $\varepsilon$ and $Y$ there is a decreasing $\psi$ with $\sum_i2^{iq'}\psi(2^i)<\infty$ for all $q'$, which does not depend on $Y$, and for $r\ge r_0$, given $\mathcal Q_r$, with probability at least $1-\varepsilon$ in $\tau$ there is a number $m=m(\tau)$ with, for all $u\ge1$,
> * $\Pr\{\inf_QZ_\Pi\le m-ur\mid\tau\}\le\psi(u)$ for each square $Q$ of side $r^{3/2}$,
> * $\Pr\{$the least cost of a chain from $x$ to $y$ with other knots in $B^\circ$, minus $\frac{(z_y-z_x)^2}{t_y-t_x}$, is at least $m+ur\mid\tau\}\le\psi(u)$ for each $x\in S^Y_-$, $y\in S^Y_+$.

> **(S) Number of near ties of the state.** Given $\varepsilon$ there are $A_1,q',K_2$ such that for $r\ge r_0$, $L\ge L_0(r)$, given $\mathcal Q_r(\ell_0)$, with probability at least $1-\varepsilon$: (T1) holds, $|\{D\le ur\}|\le A_1(1+u)^{q'}r^3$ for all $u\ge1$, and in the frame of the state $\{D\le Mr\}\subset[-r^3,r^3]^2$ for each fixed $M$ and $r\ge r_0(M)$.

(C) has no selection in it: fixed ends, one independent block. (S) is about the outside only.

**Proposition 3 [P].** (C) and (S) imply (T).
*Proof.* *Squares.* Let $\inf_QD\le ur$. By (1.2) on both sides, for shifts $(e,e')$ in one of the four quadrants with $|e|,|e'|\le r^{3/2}$ the linear terms are not positive, and $D$ grows by at most $(2+4K)r$. So $\{D\le(u+C)r\}$ has area at least $r^3$ in $Q$ and its neighbours, $C=3+4K$. Hence at most $9A_1(1+C+u)^{q'}$ squares have $\inf_QD\le ur$.
*(T3).* The probability that $D+Z_\Pi<m-u_0r$ somewhere is at most the sum over squares of $\psi(u_0+D_Q)$, $D_Q=\inf_QD/r$. Group by $D_Q\in[2^i,2^{i+1})$. The sum is at most $C\sum_i2^{iq'}\psi(u_0\vee2^i)$, which is less than $\frac\varepsilon2$ for $u_0$ large. Now fix $u_0$. Where $D>Mr$, $D\ge r\max(M,D_Q)$. So $D+Z_\Pi<m+2u_0r$ needs $Z_\Pi<m-r\{\max(M,D_Q)-2u_0\}$. Summing over the squares gives less than $\frac\varepsilon2$ for $M$ large.
*(T2)* is the count of squares with $u=M$. *(T4)* follows from the second line of (C) with $\psi(u_0/2)\le\varepsilon$, as $\frac{(z_y-z_x)^2}{t_y-t_x}\le5Ky_0^2r\le\frac{u_0}2r$ for small $y_0$. $\square$

*Remark.* Only the product of the number of squares and of $\psi$ matters. Without a bound like (S) the statement is false. RG, section 8, has the example: if the chain may start and end at any height $|z|\le A$ at no cost, the count tends to infinity with $A$. There $D=0$ on a set of area $A^2$.

## 6. Uniform integrability

Cut $[0,L]$ at the integers and at the jumps of $\tau$ of size at least one, and cut the pieces again so that each piece $J$ has duration at most $2$. The number of pieces in a unit interval has bounded exponential moments of a small order.

> **(S$_1$)** For $u\ge1$, $L\ge1$, $|\beta|\le b$: $\ \mathbb E\sum_J\#\{(p,q)\in(\Pi\cap J)^2:p,q$ are consecutive knots of a chain of cost at most $H+u\}\le C\,u^{C}L$.

**Proposition 4 [P].** (S$_1$) implies (U).
*Proof.* Let the optimal chain have knots $p_0,\dots,p_n$ in $J$, $n\ge2$. Take out $p_1,\dots,p_{n-1}$. The bias grows by at most $\frac8{12}$, the price falls by $\beta(n-1)$, and the noise falls by $X=\sum\frac{(\Delta z_i)^2}{\Delta t_i}-\frac{(\sum\Delta z_i)^2}{\sum\Delta t_i}$. The chain was optimal. So $X\le E_n:=1+bn$, and in $\Pi\setminus\{p_1,\dots,p_{n-1}\}$ the new chain costs at most the minimum plus $E_n$, since the minimum is not smaller there. By Mecke's formula the mean number of $(J;p_0,\dots,p_n)$ is at most
$$\mathbb E\sum_J\ \sum_{(p,q)}V_n(p,q),$$
the inner sum over the pairs in (S$_1$) with $u=E_n$. $V_n$ is the volume of the positions of $p_1,\dots,p_{n-1}$ with increasing $\ell$ and $X\le E_n$. $X$ is a quadratic form in the $n-1$ heights with determinant $\sum\Delta t_i/\prod\Delta t_i$. So for given $\ell$'s the volume of heights is
$$\frac{(\pi E_n)^{(n-1)/2}}{\Gamma(\frac{n+1}2)}\Bigl(\frac{\prod\Delta t_i}{\sum\Delta t_i}\Bigr)^{1/2}\le\frac{(2\pi E_n)^{(n-1)/2}}{\Gamma(\frac{n+1}2)\,n^{n/2}},$$
and the $\ell$'s add the factor $\frac1{(n-1)!}$. So $V_n\le C_b^n\,n^{-3n/2+C}$. Hence $\frac1L\mathbb E\sum_Jn_J\mathbf 1\{n_J>M\}\le\sum_{n\ge M}(n+1)CE_n^CV_n\to0$, also for negative prices. If a unit cell with $k$ pieces has $n_i>M^2$ knots then either $k>\frac M2$, or $n_i\le2\sum_{J\subset i}n_J\mathbf 1\{n_J>M\}$. In the first case $n_i\le kM+\sum_{J\subset i}n_J\mathbf 1\{n_J>M\}$, and $\mathbb Ek M\mathbf 1\{k>\frac M2\}\to0$. $\square$

## 7. Simulations [N]

Code: `state.cpp`, `state_table.py`, `block.cpp`, `forget.cpp` in [sim/ratio_one](../../sim/ratio_one). Price $0$, pruned programs as in RO, section 6, with the cutoffs described there. Samples where the pruned program finds no chain are left out, 4% to 7% in the first table and as shown in the last.

**Near ties (S).** For the height at time $\tau_{L/2}$, the number of cells of length $s^{3/2}$ through which a chain of cost at most $H+us$ passes. Mean, and 95% quantile after the bar. The inside is not removed here, so this is $D+Z$ and not $D$.

| $L$, samples | $s$ | $u=\frac14$ | $\frac12$ | $1$ | $2$ | $4$ |
|---|---|---|---|---|---|---|
| 32, 1442 | 2 | 1.33 / 2 | 1.65 / 3 | 2.37 / 5 | 3.77 / 8 | 6.73 / 14 |
| 32, 1442 | 4 | 1.32 / 2 | 1.66 / 3 | 2.30 / 5 | 3.58 / 7 | 5.99 / 11 |
| 32, 1442 | 8 | 1.31 / 2 | 1.59 / 3 | 2.12 / 4 | 3.10 / 6 | 4.82 / 9 |
| 64, 410 | 2 | 1.29 / 2 | 1.59 / 3 | 2.21 / 4 | 3.54 / 8 | 6.39 / 13 |
| 64, 410 | 4 | 1.28 / 2 | 1.61 / 3 | 2.28 / 5 | 3.53 / 7 | 6.18 / 13 |
| 64, 410 | 8 | 1.27 / 2 | 1.59 / 3 | 2.18 / 4 | 3.33 / 7 | 5.73 / 11 |
| 64, 410 | 16 | 1.29 / 2 | 1.53 / 3 | 2.09 / 4 | 3.00 / 6 | 4.70 / 8 |

**The numbers hardly depend on the scale $s$ or on $L$, and grow about linearly in $u$.** This is what (S) says. The mean at $u=1$ is about two. Neighbouring cells are counted separately, so this does not say how often there is a second window far away.

**Forgetting.** The same environment on $0<\ell<32$ with two very different states at $\ell=0$: the start at one point, or a free start at any height $|z|\le181$. Knots per unit length, 6000 samples, standard error in brackets.

| $\ell$ | point | free | paired difference |
|---|---|---|---|
| 0 to 1 | 0.942 (0.012) | 1.190 (0.013) | $-0.248$ (0.010) |
| 1 to 2 | 1.285 (0.013) | 1.373 (0.013) | $-0.088$ (0.011) |
| 2 to 4 | 1.340 (0.009) | 1.377 (0.009) | $-0.036$ (0.006) |
| 4 to 8 | 1.362 (0.006) | 1.377 (0.006) | $-0.015$ (0.004) |
| 8 to 16 | 1.355 (0.004) | 1.363 (0.004) | $-0.009$ (0.002) |
| 16 to 32 | 1.358 (0.003) | 1.361 (0.003) | $-0.003$ (0.001) |

The difference falls by a factor of about $1.7$ to $3$ with each factor two of the distance. The local law forgets this change of the state, with a rate near $1/\ell$.

**The cost of one block (C).** A block of length $s$ from height $0$ with free end, all jumps below $s^2$, total time in $[s^2/4,s^2]$. $H,H'$ come from two independent draws of the heights with the same clock. Quantiles of $|H-H'|/s$:

| $s$ | samples | median | 90% | 95% | 99% |
|---|---|---|---|---|---|
| 4 | 8000 of 8000 | 0.20 | 0.76 | 1.08 | 1.9 |
| 8 | 8000 of 8000 | 0.38 | 1.44 | 2.12 | 4.4 |
| 16 | 7913 of 8000 | 0.56 | 2.09 | 3.10 | 7.1 |
| 32 | 2387 of 2500 | 0.74 | 2.91 | 4.56 | 8.7 |
| 64 | 459 of 500 | 0.86 | 3.21 | 4.25 | 6.7 |
| 128 | 204 of 240 | 0.93 (0.09) | 3.75 | 5.2 | 12 |

(C) needs these to stay bounded as $s\to\infty$. **They still grow, though more slowly from $s=32$ on:** the median rises by $0.18$, $0.18$, $0.18$, $0.12$, $0.07$ per doubling, the last with an error of about $0.1$. This looks like slow convergence to a limit, but growth like $\sqrt{\log s}$ is not excluded. At $s=128$ 15% of the samples are left out, and these may be the costly ones. So this test does not decide (C).

## 8. What is missing, and attempts to break (T)

**The precise gap** is (C), (S) and (S$_1$). (S$_1$) is of the type of (S) at scale one.

**(T) was not refuted.** What can go wrong, in my order of danger:
1. **A logarithm in (C).** The mean reduced cost of a block is of order $r\log r$ (RO, Theorem 4). (C) says that its fluctuation, *given the clock*, is of order $r$. **Heuristic for (C) [H]:** a gap $\Delta$ has an influence of order $\sqrt\Delta$, so the variance is of order $\sum\Delta=T\le r^2$, and the largest gaps dominate. If the fluctuation were $r\sqrt{\log r}$, (T) would be false as stated, since the windows compete with a noise larger than the scale $r$ of the state.
2. **Selection.** The chain takes the best of many windows. Tails of $Z$ alone do not suffice, and (S) alone does not either.
3. **Bad blocks.** Two gaps of size at least $r^2$ at a tiny distance in $\ell$ force the chain far away. (T) allows this with probability $\varepsilon$. It is a problem only inside a proof of (C), where bad blocks occur at all lower scales.

**What I tried for (C).** All of this is **[H]** or incomplete.
* *Bounded differences.* Allow cuts at the ends of each gap $\Delta$, as extra knots at any height, for a fee $K_0\sqrt\Delta$. Then redrawing the points between two neighbouring gaps changes the cost by at most the fees at their ends plus a small bias, with certainty. As $\sum K_0^2\Delta\le K_0^2r^2$, McDiarmid's inequality gives Gaussian tails at the scale $r$ around the mean of the *relaxed* cost. But each of the $\log r$ scales may use the extra knots with a small positive frequency. So the two means may differ by $\epsilon(K_0)r\log r$, and this is not enough. Fees $K_0\sqrt\Delta(r^2/\Delta)^{1/10}$ keep the sum of squares and make the extra knots rare at small scales. Then one must show that a fee is paid with a frequency that decays fast in its size, again for a *selected* chain. With a union bound over chains I get a tail exponent $\frac23$, and more than $1$ is needed to sum the scales.
* *Efron and Stein by blocks.* Redraw one sub-block of length $2^{-i}r$. The loss is at most the luck of the chain there plus a typical cost. Taken over $2^i$ sub-blocks this contracts by $2^{-i/2}$ in $L^q$, against a loss $2^{Ci/q}$ from the choice of the ends. So for large $q$ the moments should close at order $r$. The obstacle is item 3: next to a gap much larger than the sub-block the new chain needs a point far away in height, and must be repaired on a larger scale. **I think this is the best route to (C).** If it closes, there is no logarithm in the fluctuations.

**What I tried for (S) [H].** Put new points into a near tied window so that it wins by a clear margin. This has a fixed cost in probability. The winner is unique, so the mean number of near tied windows is at most a constant, *except for windows whose chain already serves its gaps for free*, where nothing can be gained. A window that is lucky at $k$ gaps to precision $\kappa$ should have an extra factor $\kappa^{k/2}$. This would bound the count at scale $r$ by a constant plus half the count at a larger scale. The recursion ends at the top. To write it one needs (C).

**On (J) of RG [H].** The argument should transfer, but this is not automatic.
* The proof uses boundedly many scales $r_{j_0},\dots,r_{j_0+m}$ at the bottom. In the lattice these are fixed as $\theta\to0$, so only a local Poisson limit at fixed scales is needed there.
* *Gain:* the lattice is stationary, and Lemma 1 of RG gives common knots at the top. That is a start for the recursion in (S).
* *Loss:* the clock belongs to the curve, not to all heights at once, and a tilt changes the law of the walk. So Lemma 2 needs a version where the two systems have different clocks, and the place must be chosen by local time or by a typical knot. The analogue of (T) must be stated for that. Not done.
* *So (J) misses three steps:* (C) for the lattice, (S) for the lattice, and a coupling as in Lemma 2 for two systems whose clocks differ. I see no way around (C). I stopped there.

**The weakest steps in what is claimed as proved:** Lemma 1, (iii), and the claim there that deletion keeps (T3); the choice of $\theta$ before the strips are seen in Lemma 2; and in Theorem 1 that the inside is fresh after a failed stage.
