# The variance theorem for heavy tails

Track K of the [count plan](count-plan.md). Continues section 8 of [variance-general.md](variance-general.md), written [V]. Also used: [variance-clt.md](variance-clt.md) = [D], [tail-criterion.md](tail-criterion.md) = [I].

**Status.** Written proof. Refereed by two other agents ([A](../reviews/variance-tails-referee-a.md): sections 1 to 5 and 7, [B](../reviews/variance-tails-referee-b.md): section 6). Both found Theorem 1 correct, with no gap, and asked for minor repairs. The repairs (list in [section 8](#8-quoted-heuristic-open)) were reread by both referees and found correct. Not formalized. Section 8 also lists what is quoted.

## 1. Result

**Regular end.** Constants $0<a\le b$. The density $f$ has a regular end at $+\infty$ if for some $r_0>0$, on $[r_0,\infty)$, $f$ is $C^1$, positive and decreasing with
$$
a\le\theta(x)\le b,\qquad \theta(x)=\frac{x\,|f'(x)|}{f(x)} . \tag{R}
$$
The same at $-\infty$ by reflection. It has a regular end at a finite $z$ if $z$ is the left end of the support ($P(X<z)=0$) and (R) holds on $(z,r_0]$ with $x-z$ in place of $x$ (a pole at $z$). Again also reflected.

**Theorem 1.** Suppose $\{f>0\}$ is, up to a null set, the union of at most two regular ends and of sloping and flat pieces satisfying condition (C) of [V]. Then all conclusions of [V, Theorem 1] hold. In particular, if $f$ has no flat pieces, then for $m=m^\pm$, for fixed $n$ and in the Poisson model,
$$
\operatorname{Var}m\sim v\,n,\qquad \frac{m-\mathbb Em}{\sqrt n}\Rightarrow N(0,v).
$$

**No summability is asked on the regular ends.** Neither (C) nor (T) nor $I(f)<\infty$ is needed there.

| Density | (C) | (T) | Theorem 1 |
|---|---|---|---|
| Tail $1/(x\log^ax)$, $a>2$ | yes | yes | yes |
| same, $\frac32<a\le2$ | **no** | yes | **yes** |
| same, $1<a\le\frac32$ | no | no, $\mathbb Em\gg n^{2/3}$ | **yes** |
| Tail $1/(x\log x(\log\log x)^2)$, $\mathbb Em\asymp n/\log n$ | no | no | **yes** |
| Pole $1/(x\log^a(1/x))$ at the left end of the support, $a>1$ | only $a>2$ | only $a>\frac32$ | **yes** |
| Smooth staircase of [G], Proposition 4, same construction with any $a>1$ | not for $a\le3$ | $a>\frac32$ | no for $a\le3$, (R) fails too |

(Middle parts are assumed to satisfy (C), for example $C^1$ with $ff'\ne0$ off finitely many points of the type in [V, Lemma 2].)

*The staircase* (referee A). The plateau $A_j$ has height about $2^{-j}$, length $2^jj^{-a}$ and slope at most $C2^{-4j}/|A_j|$. A sloping $S$ that meets $A_j$ meets at most three plateaus, since $f$ varies by at most a factor 2 on it. So $|S|\le C2^j$, $q\le e^{-cj}$ and $\log(2/q)\ge cj$.
The pieces that meet $A_j$ have $\sum\sqrt{p_k}\ge\sqrt{P(A_j)}$. So (C) would give $\sum_j\sqrt{j\cdot j^{-a}}<\infty$, that is $a>3$. ([G] states its Proposition 4 for $1<a<\frac32$ only.)

**Relation to (T).** Let $f$ be unimodal with a regular end at each infinite end of the support. If $f$ is unbounded at the mode, let the mode be an end of the support, with a regular end there. (Two-sided poles are not covered, see section 7.) Then (T), $I(f)<\infty$, order $n^{2/3}$ and the limit $\kappa I(f)$ are equivalent ([I], Proposition 6(i), where $|x-x_0|$ stands for $|x|$, which far out only changes the constants). So on this class (with middle part as in Theorem 1) Theorem C of [theorems.md](theorems.md) holds under (T), and also without it.
**It is not proved for every unimodal density under (T).** The main difficulty I see is described in [section 7](#7-the-remaining-obstacle). I found no counterexample.

**What drives it.** Proposition 7: the bins that start in a region far out in a regular end have variance at most $C(a,b)\,(nP(\text{region})+1)$. Two kinds of forced knots are used.

| Where | Cells | Forced knot |
|---|---|---|
| $\lambda(x)=nxf(x)$ large | $\lambda^{2/3}$ expected observations | tip of a V in $W$ (section 3) |
| $\lambda(x)$ bounded or small | a bounded number of expected observations | the observation after a long gap (section 4) |

Lemma X of [V] is not used. No logarithm is lost: on a monotone stretch *arbitrarily long* bins can be excluded with guards that hold with probability close to one.

## 2. Notation and elementary facts

Consider the end at $+\infty$, or a pole at $z=0$. Constants $C,c$ depend on $a,b$ only. (R) stays true for smaller $a$ and larger $b$, so let $a\le\frac12$, $b\ge1$. Poisson model until section 6. $N(\cdot)$ counts observations, $y(\cdot)=nP(\cdot)$, $W=N-y$, and
$$
\lambda(x)=n\,x\,f(x),\qquad dy=\lambda(x)\,\frac{dx}x .
$$

* (2.1) $\sigma^{-b}\le f(\sigma x)/f(x)\le\sigma^{-a}$ for $\sigma\ge1$. So $\lambda(\sigma x)\le\sigma^{1-a}\lambda(x)$.
* (2.2) $y(x,r)\le2\lambda(x)(r/x)^{1-a}$ and $y(x,r)\le nf(x)(r-x)$ for $x<r$.
* (2.3) If $l\le q/2$, the mean of $nf$ on $(l,q)$ is at least $(1+\frac a4)\,nf(q)$, because $(q/u)^a\ge1+a\ln(q/u)\ge1+a\frac{q-u}q$.
* (2.4) $\lambda(x)\to0$ at the end, since $\frac12xf(x)\le P(\frac x2,x)$ (at $\infty$), $xf(x)\le P(0,x)$ (at a pole).

**Costs.** Drop $n^2\int f^2$. (At a pole $f\notin L^2$ is possible. Then the loss is $\int H^2-2\int Hf$ from the start, as in [G], section 1. The bias of a bin is used only inside A-blocks.) A bin $B$ of length $h$ with $c$ observations costs
$$
e(B)=\frac{c^2-2c\,y(B)}h ,\qquad e=0\text{ if }B\text{ is empty or unbounded.} \tag{2.5}
$$
Limiting minimizers are those of [V, section 2]: knots are points $(x,N(x\pm))$ anywhere on the graph, in gaps too, and unbounded bins may be occupied.

**Split test.** Cut $[l,r)$ at $x$. Let $H_l,H_r$ be the heights $N/h$ of the two parts and $m_l,m_r$ the means of $nf$. By the split identity (1) of [G] the cost falls strictly iff
$$
0<H_l-H_r<2(m_l-m_r)\quad\text{(when }m_l>m_r),\qquad\text{for which}\quad |H_l-m_l|+|H_r-m_r|<m_l-m_r\ \text{suffices.} \tag{2.6}
$$
For $r=\infty$ the same is true with $H_r=m_r=0$, directly from (2.5).

**Fixed interval.** Let $K$ be a fixed compact interval in the interior of the end, and call the part of the end beyond $K$ the *outer part*. $f$ is $C^1$ with $f'\ne0$ on $K$, so $K$ contains a sloping interval that is good in the sense of [V] for $n\ge n_0(f)$.
By [V, Lemma 5] no bin contains $K$, except with probability $Cn^{-9}$. **So a bin that meets the outer part stays in the end** (or crosses the pole $z$, which is treated below).

**Blocks.** Constants $L_A,\kappa_0,G_0$ are fixed below, $K_0=2\kappa_0$. Cut the outer part from left to right. At infinity start at the outer end of $K$. At a pole start at $x_*$ with $y(0,x_*)=1$, and leave out a last incomplete block, next to $K$. (In Proposition 7 it belongs to the piece "everything outside the outer part".) From the left end $x$ of a block:

* *A-block*, if $\lambda(x)\ge\kappa_0$: $[x,x+L_A\ell)$ with
$$
\ell=x\lambda(x)^{-1/3},\qquad N_x=nf(x)\ell=\lambda(x)^{2/3}. \tag{2.7}
$$
* *B-block*, if $\lambda(x)<\kappa_0$: go on until $y=G_0$ (*full*) or $\lambda=K_0$ (*short*).

One or two *end pieces* remain, $(0,x_*)$ or an unbounded last piece with $y<G_0$.
A short B-block is followed by an A-block. All blocks have $y\ge1$: for a short one $\lambda$ rises from $\kappa_0$ to $2\kappa_0$, over $\ln x$-length at least $\ln2$. The number of blocks that meet a dyadic shell $[u,2u]$ is at most
$$
C\bigl(1+\sup_{[u,2u]}\lambda^{1/3}\bigr), \tag{2.8}
$$
because a full B-block has $\ln x$-length at least $G_0/K_0\ge1$.

## 3. The forced knot in an A-block

Units: length $\ell$, height $\sqrt{N_x}$ for $W$, cost $nf(x)$, and $U=nf(x)/\sqrt{N_x}$ for heights of the histogram. $Z=W/\sqrt{N_x}$ has jumps $\varepsilon=N_x^{-1/2}$. $\varphi=(nf-nf(x))/U$ is decreasing, and by (2.7) $|\varphi'|=\theta(u)\frac{f(u)}{f(x)}\frac xu$ per unit. So for $\kappa_0$ large (given $L_A$)
$$
\tfrac a2\le-\varphi'\le2b,\qquad \tfrac12\le f/f(x)\le2\qquad\text{on the block}. \tag{3.1}
$$
A bin costs its noise $(\Delta Z)^2/h$ plus its bias $b(B)=\int_B(\varphi-\bar\varphi_B)^2$, up to a constant for each choice of end points.

**Constants,** in this order: $s=\frac a{10}$, $s_0=\frac a{20}$, $M=1+\frac{3b^2}{2s}+4b$, $B_1$, $R$, $C_R$ (a generic constant depending on $R$ and all before), $C_1$, then $\rho$, $\gamma$. $w=1+\rho$, $L_A=2R+4$.

**Shape.** An observation $\tau$ in the middle quarter unit of the block, with $t,Z$ measured from $(\tau,W(\tau-))$. For both $Z(t\pm)$:

* (a) $Z\ge\min(C_1|t|,M)$ for $0<|t|\le1$, and $Z(0+)=\varepsilon$,
* (b) $Z\ge-s|t|-\gamma$ for $1\le|t|\le w$, and $Z\le M+1$ for $|t|\le w$,
* (c) $|Z+s|t||\le\gamma$ for $|t|\ge w$ in the block.

**Lemma 1.** If $\tau$ has the shape property, every cheapest chain from a knot $P'$ in $[-R,-w]$ to a knot $Q'$ in $[w,R]$ contains $T=(0,0)$, that is $\tau$ with its left count.

*Proof.* We may take $P'=(-a',\cdot)$, $Q'=(b',\cdot)$ to be the last knot $\le-w$ and the first $\ge w$. Suppose $T$ is not in the chain. *Inside* knots have $|t|<1$, *ring* knots $1\le|t|<w$. Let $\bar u$ be the polygon through the knots, $e=\bar u(0)$ and $d=\bar u+s|t|$. Then $d=O(\gamma)$ at $-a',b'$, and expanding the square
$$
\text{noise}=s^2(a'+b')+4se+\int(d')^2+O(\gamma). \tag{3.2}
$$
*Comparator:* $P',-w,T,w,Q'$, where $\pm w$ is dropped if it is within $\sqrt\gamma$ of the outer knot. Its noise is at most $s^2(a'+b')+\sigma$, and its bias at most $b[-a',-w]+b[-w,0]+b[0,w]+b[w,b']+\sigma$, with $\sigma=C_R(\rho+\sqrt\gamma)$.
Refining a partition never raises the bias, so the bias of the chain is at least $b[-a',-w]+b[w,b']$.

*Case 1: no inside knot.* Then a bin $[-\alpha,\beta]$ with $\alpha,\beta\ge1$ contains $0$. The means of $\varphi$ on its two parts differ by $\Delta\ge\frac a2\cdot\frac{\alpha+\beta}2\ge\frac a2$.

* If $e\le0$, insert $T$ alone. The heights at the ends are at least $-s\alpha-\gamma$, $-s\beta-\gamma$, so $|e|\le\frac{2s\alpha\beta}{\alpha+\beta}+\gamma$ and the gain is
$$
\frac{\alpha\beta}{\alpha+\beta}\Delta^2-\frac{\alpha+\beta}{\alpha\beta}e^2\ge\frac{\alpha\beta}{\alpha+\beta}\Bigl(\frac{a^2}4-4s^2\Bigr)-C_R\gamma>0 .
$$
* If $e>0$, use the comparator. By (3.2) its noise is not larger, up to $\sigma$. The bias of the chain is at least that of its refinement by $0$ plus $\frac{\alpha\beta}{\alpha+\beta}\Delta^2\ge\frac{a^2}8$, and the refinement has at least the bias of the comparator minus $\sigma$, since its extra knots are ring knots, within $\rho$ of $\pm w$. So the comparator is cheaper.

*Case 2: inside knots.* The bin that has $0$ in its interior, if any, has an inside end point, with height at least $\min(C_1|t|,M)$, and the other end has height at least $-(s+\gamma)|t|$. So $e>0$. (If $0$ is a knot, it is $(0,\varepsilon)$ and $e=\varepsilon$.) Let $y>0$ be the largest height of an inside knot, at $t_p$, and $t_*$ the largest $|t|$ of inside knots.

(i) *$y<M$.* Against the comparator, (3.2) and optimality give $4se+\int(d')^2\le b[-w,0]+b[0,w]+2\sigma\le3b^2$. Also $d(0)=e$, $d(t_p)\ge y$. If $e\ge\frac y2$ then $y\le\frac{3b^2}{2s}$. If not, $\frac{(y/2)^2}{|t_p|}\le3b^2$ and $y<4b$.
So all inside knots have height below $M$, hence at least $C_1|t|$. This gives $C_1t_*\le y<M$.

(ii) *The neighbours are low.* Let $(-\alpha,-h)$, $(\beta,-h')$ be the knots next to the inside knots. If $\alpha\ge w$ then $h\ge s\alpha-\gamma$. If $\alpha$ is in the ring and $h<\frac s2$, then $d(-\alpha)\ge\frac s2$ and $\int(d')^2\ge\frac{(s/2-C\gamma)^2}{R}\ge\frac{s^2}{5R}$.
Now all knots between $P'$ and $Q'$ lie within $\rho+t_*$ of $-w$, $0$ or $w$, so the bias of the chain is at least that of the comparator minus $C_R(\rho+\sqrt\gamma+t_*)$. By (3.2) the comparator is cheaper as soon as $\frac{s^2}{5R}>C_R(\rho+\sqrt\gamma+\frac M{C_1})$. So $\frac h\alpha\ge\frac s3$ always, and likewise $\frac{h'}\beta\ge\frac s3$.

(iii) *Replace all inside knots by $T$, and nothing else.* Let $d_1$ be $\bar u$ minus the polygon $(-\alpha,-h),T,(\beta,-h')$. It vanishes at $-\alpha,\beta$. As in (3.2), now exactly,
$$
\text{noise saved}=2\Bigl(\frac h\alpha+\frac{h'}\beta\Bigr)e+\int(d_1')^2,\qquad d_1(0)=e,\quad d_1(t_p)\ge y .
$$
If $e\ge\frac y2$ this is at least $\frac{2s}3y$. Otherwise it is at least $\frac{y^2}{4|t_p|}\ge\frac{C_1}4y$. The bias rises by at most $C_Rt_*\le\frac{C_R}{C_1}y$: keep the old heights on the two outer bins and extend them to $0$, where $|\varphi|$ is at most $C_R$. If $t_*=0$ it does not rise. So for large $C_1$ the chain was not cheapest. $\square$

**Guards.** $x$ is the left end of the block, $x_e=x+L_A\ell$ the right end.

* right: $|W(x_e,r)|\le\sqrt{N_x}\bigl(B_1+s_0\frac{r-x_e}\ell\bigr)$ and $|W(x_e,r)|\le\frac14\bigl(\lambda(x)+y(x_e,r)\bigr)$ for all $r>x_e$,
* left: $|W(l,x)|\le\sqrt{N_x}\bigl(B_1+s_0\frac{y(l,x)}{N_x}\bigr)$ for $\frac x2\le l<x$, and $|W(l,x)|\le s_0\,y(l,x)$ for $l<\frac x2$.

(Only $l,r$ in the end are considered.)

**Lemma 2.** If $\tau$ has the shape property and the guards hold, then every limiting minimizer without a bin $\supset K$ has the knot $(\tau,W(\tau-))$.

*Proof.* By Lemma 1 it suffices to find knots in $[w,R]$ and in $[-R,-w]$ (measured from $\tau$). Suppose a bin $[l,r)$ contains $[w,R]$, and test the cut $q=\tau+\frac R2\ell$. First let $l$ lie in the end.

*True difference.* Both parts have length at least $\frac R4\ell$. By (3.1), $m_r\le nf(q)-\frac{aR}{16}U$ and $m_l\ge nf(q)$. So $D:=m_l-m_r\ge\frac{aR}{16}U$ and $D\ge m_l-nf(q)$. If $l<\frac x2$, (2.3) gives $D\ge\frac a5m_l$.

*Errors.* $\sqrt{N_x}/\ell=U$. So by the shape and the guards, $|H_r-m_r|\le U\bigl(s+s_0+\frac{C(M+B_1)}R\bigr)$. The term with $M$ occurs if an end point is in the hat $|t|<w$, where $Z\le M+1$ by (b). On the left there is the same bound plus

* for $\frac x2\le l<x$: $s_0\frac{m_l}{\sqrt{N_x}}\le s_0(D+U)$, since $nf(q)\le U\sqrt{N_x}$,
* for $l<\frac x2$: $s_0m_l\le\frac{5s_0}aD=\frac D4$.

For large $R$ the sum is below $D$, and (2.6) gives a gain. For $r=\infty$ only the left error counts, and $D=m_l$. This is again at least $\frac{aR}{16}U$: $\varphi$ falls by at least $\frac{aR}4$ from $q$ to $q+\frac R2\ell$, and $f\ge0$ there, so $m_l\ge nf(q)\ge\frac{aR}4U$. The interval $[-R,-w]$ is treated in the same way with $q=\tau-\frac R2\ell$.

*Pole, $l<0$.* Since $P(X<0)=0$, $N$ and $y$ are those of $[0,r)$. They satisfy $0<N<2y$:

* $N\ge N(0,x)\ge(1-s_0)\,y(0,x)>0$ by the left guard, in the limit $l\downarrow0$.
* $W(0,x)\le s_0y(0,x)$. The part inside the block has $|W|\le C_R\sqrt{N_x}=C_R\lambda(x)^{1/3}$, which for large $\kappa_0$ is at most $\frac14\lambda(x)\le\frac14y(0,x)$. The part beyond $x_e$ has $|W|\le\frac14(\lambda(x)+y(x_e,r))$. The sum is below $y(0,r)$.

So $e([0,r))<0$. By (2.5) replacing $l$ by $0$ shortens the bin and lowers the cost strictly. If $l=-\infty$, the old cost is $0$ and the new one negative. So there is no such bin. ($r=\infty$ does not occur, since such a bin contains $K$.) $\square$

**Lemma 3.** For $\kappa_0$ large, the shape occurs with probability at least $p_A>0$, and each guard with probability at least $\frac{15}{16}$. The violation of a guard at a place more than $k$ blocks away has probability at most $Ce^{-ck}$. $p_A,c,C$ depend on $a,b$ only.

*Proof.* *Shape:* [D, Lemma B], as in [V, Lemma 4]. The proof there works for any constants in (a) to (c), uniformly for rates between $\frac12$ and $2$, for $\varepsilon$ small. *Guards:* exponential inequality for Poisson processes. The slopes per unit of $y$ are at most of order one. $B_1$ large makes the first and the third probable, $\kappa_0$ large the other two, whose failure probability is at most $Ce^{-c\lambda(x)}$.

*Distance, right, $r\le2x$.* $\ell(u)=u\lambda(u)^{-1/3}$ is increasing in $u$, so $k$ blocks have length at least $ck\ell$. (A B-block within $[x,2x]$ occurs only if $\lambda(x)\le C$, and has length at least $c\ell$.) With $t=(r-x_e)/\ell$ the variance is at most $N_xt$ and the allowed deviation $s_0\sqrt{N_x}\,t$. This gives $e^{-ct}$.
*Right, $r>2x$.* The allowed deviation is at least $c\lambda^{2/3}\frac rx$ and the variance at most $2\lambda(\frac rx)^{1-a}$, $\lambda=\lambda(x)$. This gives $\exp(-c\lambda^{1/3}\frac rx)$. By (2.8) and (2.1) the number of blocks between $x$ and $r$ is at most $C\sum_{i\le\log_2(2r/x)}(1+\lambda^{1/3}2^{i(1-a)/3})\le C\lambda^{1/3}\frac rx$. Sum over dyadic $r/x$.
*Second right guard, and left with $l<\frac x2$.* The probability of a violation where $y\ge Y$ is at most $Ce^{-cY}$, and $k$ blocks have $y\ge k$.
*Left with $l\ge\frac x2$.* There $\lambda\ge\frac12\lambda(x)$, so each block has $y\ge cN_x$, and the probability is at most $Ce^{-cy/N_x}$. $\square$

## 4. The forced knot in a B-block

Let $[x_1,x_2)$ be a full B-block: $y=G_0$ and $\lambda\le K_0$ on it. $B$ is an absolute constant. Choose, in this order, $A$ and $G$ with
$$
B+4K_0\sigma^{1-a}\le\frac{\sigma-1}2\ \ (\sigma\ge A),\qquad G=8K_0+2B+8,\qquad G_0=G+1+K_0\ln A .
$$

**Event.** $x_1<g<g'<x_2$ with $y(x_1,g)=G$, $y(g,g')=1$. The block has exactly one observation $\tau$, and $g\le\tau<g'$. Outside, for all $l<x_1$ and $r>x_2$ in the end,
$$
N(l,x_1)\le\tfrac32y(l,x_1)+B,\qquad N(x_2,r)\le2y(x_2,r)+B . \tag{4.1}
$$
Since $\lambda\le K_0$, $\ln(x_2/g')\ge\ln A$. So $x_2\ge A\tau$. With (2.2), for $r>x_2$
$$
N(\tau,r)\le B+2y(\tau,r)\le B+4K_0\Bigl(\frac r\tau\Bigr)^{1-a}\le\frac{r-\tau}{2\tau},\qquad\text{and }N(\tau,r)=0\text{ for }r\le x_2 . \tag{4.2}
$$

**Lemma 4.** On this event every limiting minimizer without a bin $\supset K$ has the knot $(\tau,W(\tau))$, that is $\tau$ with its **right** count.

*Proof.* Suppose not. Then $\tau$ lies in a bin $[l,r)$ with $l\le\tau<r\le\infty$ that continues beyond $\tau$. ($l=\tau$ with the left count is allowed.)

*Pole, $l<0$.* By (4.1) $N(0,r)\le\frac32y(0,x_1)+2B+1+2y(x_2,r)<2y(0,r)$, since $G>2B+1$. As in Lemma 2 there is no such bin. So $l\ge0$, and $\tau-l\le\tau$.

*Step 1: $l<x_1$, or $y(l,\tau)\ge K_0+1$.* Cut just after $\tau$. $H_l\ge\frac1{\tau-l}\ge\frac1\tau$ and $H_r\le\frac1{2\tau}$ by (4.2), so $H_l>H_r$. Also $m_r\le nf(\tau)=\frac{\lambda(\tau)}\tau\le\frac{K_0}{\tau-l}$. So $H_l<2(m_l-m_r)$ follows from
$$
N[l,\tau]+2K_0<2y(l,\tau). \tag{4.3}
$$
If $l\ge x_1$ this reads $1+2K_0<2y(l,\tau)$. If $l<x_1$, the left side is at most $\frac32y(l,x_1)+B+1+2K_0$ and the right side at least $2y(l,x_1)+2G$. So (4.3) holds, and by (2.6) the cut gains.

*Step 2: $x_1\le l\le\tau$ and $y(l,\tau)<K_0+1$.* Let $l_0$ be the last knot $\le x_1$ and $k$ the next one, $x_1<k\le l$. ($l_0$ exists because no bin contains $K$. At a pole it may be negative or $-\infty$.) (If $l=x_1$, move the cut in Step 1: $y(l,\tau)\ge G$.) Bins between $k$ and $l$ are empty. Let $q$ be the point with $y(q,\tau)=\frac G2$. Then $q<l$, as $\frac G2>K_0+1$, and $y(x_1,q)\ge\frac G2$. **New chain:** $[l_0,\min(k,q))$, if $k<q$ the empty bin $[k,q)$, then $[q,\tau]$, $(\tau,r)$.

* *First bin.* If $k>q$ it is cut at $q$, and the cut-off part is empty. This does not raise the cost if $c_1=N[l_0,x_1)=0$, and otherwise by (2.6) if $c_1+2m_r(q-l_0)<2y(l_0,q)$. Here $m_r\le\frac{K_0}q$, and $c_1+2K_0\le\frac32y(l_0,x_1)+B+2K_0<2y(l_0,x_1)+G\le2y(l_0,q)$. This uses $l_0\ge0$. At a pole, $l_0<0$ with $k>q$ and $c_1>0$ does not occur: $c_1\le\frac32y(0,x_1)+B<2y(0,k)$, since $y(x_1,k)\ge\frac G2>B$, so moving $l_0$ to $0$ would gain. (If $l_0=-\infty$, the old cost is $0$ and the new one negative.) If $k\le q$ this bin is not touched.
* *$[q,\tau]$* costs $\frac{1-G}{\tau-q}\le-\frac{G-1}\tau$.
* *$(\tau,r)$ against the old $[l,r)$.* If $r=\infty$ both cost 0. Otherwise let $c_2=N(\tau,r)$, $y_2=y(\tau,r)$, $y'=y(l,\tau)<K_0+1$. The difference new minus old is
$$
\frac{c_2^2-2c_2y_2}{r-\tau}-\frac{(1+c_2)^2-2(1+c_2)(y_2+y')}{r-l}
\le c_2^2\frac{\tau-l}{(r-\tau)(r-l)}+\frac{2y_2}{r-l}+\frac{2y'}{r-l}+\frac{2c_2y'}{r-l} .
$$
  By (4.2) $\frac{c_2}{r-\tau}\le\frac1{2\tau}$. So the first term is at most $\frac1{4\tau}$ and the last at most $\frac{K_0+1}\tau$. The second is at most $2nf(\tau)\le\frac{2K_0}\tau$. The third is at most $\frac{4(K_0+1)}\tau$ if $\tau-l\ge\frac\tau2$. If $l>\frac\tau2$, then $y'\le nf(l)(\tau-l)\le\frac{2K_0}\tau(r-l)$, and it is at most $\frac{4K_0}\tau$. In all, at most $\frac{7K_0+6}\tau$.

Since $G-1>7K_0+6$, the new chain is strictly cheaper. $\square$

**Lemma 5.** The event inside the block has probability $e^{-G_0}$, and each condition in (4.1) has probability at least $\frac{15}{16}$ for a suitable absolute $B$. A violation of (4.1) more than $k$ blocks away has probability at most $Ce^{-ck}$.

*Proof.* The first is the Poisson probability of the pattern $0,1,0$. The rest is the exponential inequality in the variable $y$, as each block has $y\ge1$. $\square$

## 5. The variance in a regular end

A block is *decoupling* if it is an A-block with shape and guards, or a full B-block with the event of section 4. At a decoupling block all limiting minimizers have a common knot. By additivity of the cost the problem then splits there, and each side depends on its own data only. The tie rule of [V] respects this.

**Lemma 6.** Among $k$ consecutive blocks the probability that none is decoupling is at most $Ce^{-c\sqrt k}$. The same holds for blocks that are decoupling for the data and for the data with one other independent piece (outside these $k$ blocks) resampled.

*Proof.* Of two consecutive blocks at least one is an A-block or a full B-block. Truncate the guards at distance $\sqrt k$ blocks. By Lemmas 3 and 5 this changes nothing except with probability $Cke^{-c\sqrt k}$. Choose at least $c\sqrt k$ such blocks, more than $2\sqrt k$ apart from each other and more than $\sqrt k$ from the ends of the run. Their truncated events depend on disjoint data, so they are independent. The inner event is independent of the guards, and the at most four guards fail with probability at most $\frac14$ in all. So each trial succeeds with probability at least $\frac34\min(p_A,e^{-G_0})$.
*Two data sets.* The truncated events see only data inside the run, which both data sets share. So they are the same events for both. Only the violations beyond the truncation are counted twice. $\square$

**Moments.** Let $m_j$ be the number of bins with first observation in block $j$, and $y_j\ge1$ its expected number of observations. Then $\|m_j\|_3\le C\sqrt{y_j}$. For B-blocks and end pieces count observations, $y_j\le G_0$. An A-block is cut into $C$ intervals $J$ of length $\delta\ell$. By (3.1) $n|J|\operatorname{Var}_J(f)^2\le4b^2\delta^3f(x)\le\frac12f(x)\le P(J)/|J|$ for small $\delta$, so [V, Lemma 1] applies.

**Proposition 7.** Let $\mathcal T$ be a set of consecutive blocks (with or without the end piece), $Y=\sum_{j\in\mathcal T}m_j$. In the Poisson model, for $n\ge n_0(f)$,
$$
\operatorname{Var}Y\le C(a,b)\Bigl(\sum_{j\in\mathcal T}y_j+1\Bigr).
$$

*Proof.* Efron–Stein, with these independent pieces: every block, the end piece, and everything outside the outer part as one piece. Resample piece $i$. Let $A_i$ be the set of blocks from the nearest block on the left of $i$ that is decoupling for both data sets to the nearest on the right, both included, extended to the end of the row where there is none. Off an event of probability $Cn^{-9}$ (a bin contains $K$, for one of the two data sets) the two minimizers agree outside $A_i$.
There are at most $Cn$ pieces, and on the exceptional event $Y\le N$. So the total error is $O(1)$. With Hölder and Lemma 6
$$
\|Y-Y^{(i)}\|_2\le\sum_{j\in\mathcal T}\Pr(j\in A_i)^{1/6}\bigl(\|m_j\|_3+\|m_j^{(i)}\|_3\bigr)\le C\sum_{j\in\mathcal T}e^{-c\sqrt{|i-j|}}\sqrt{y_j} .
$$
Square, use Cauchy–Schwarz, and sum over $i$. **Neighbouring $y_j$ need not be comparable**, since only $\sup_j\sum_ie^{-c\sqrt{|i-j|}}\le C$ is used. $\square$

## 6. Proof of Theorem 1

**Set-up.** Number the regular ends $i=1$ or $i=1,2$. Each has its own constants $a_i,b_i$, its own $K_i$, an inner point $x_0^{(i)}$ of $K_i$, and a point $T_i$ in the outer part. Choose the $K_i$ so that the outer parts are disjoint. $E_{T,i}$ is the part of end $i$ beyond $T_i$, $E_T$ their union. "$T\to\infty$" means that every $T_i$ tends to its end. $K_i$ and $x_0^{(i)}$ never change.

*Pieces.* If the two ends overlap, shrink them first so that they share at most one point. Drop the pieces of (C) that lie in a regular end. A piece that contains the inner end point $r_0$ of an end in its interior is cut there. It is sloping, as $f'\ne0$ in the end. There is at most one per end, and what remains of it has a finite term in (C).
Between $r_0$ and $T_i$ the end is compact with $f\in C^1$, $ff'\ne0$, so it consists of finitely many sloping pieces. Add them. The resulting list $\mathcal L_T$ satisfies the summability in (C), with a sum that depends on $T$. This is harmless, as $T$ is fixed while $n\to\infty$. Up to a null set the pieces of $\mathcal L_T$ cover $\{f>0\}\setminus E_T$.

**Poisson model.** Sections 4 to 7 of [V] make statements about counts in the listed pieces, and assume nothing on $f$ elsewhere: [V, Lemma 5] says so, and in [V, Proposition 8] everything between runs of inner blocks is one resampled piece. **One definition changes:** $Z$ now counts the bins with first observation in a sloping piece of $\mathcal L_T$ but not in an inner block. (With the wording of [V, Lemma 9] it would contain $E_T$.) The proof of that lemma bounds exactly this, piece by piece.
So [V] holds for $\mathcal L_T$, with
$$
m=U_r+\sum_jD_j+Y_{\{k>k_0\}}+Z+(\text{flat pieces})+m_{E_T}+m_\partial+O_r(\text{blocks near ends of pieces, as in [V]}).
$$
Here $m_{E_T}=\sum_im_{E_T,i}$ counts the bins with first observation in the full blocks of section 2 beyond $T_i$, with the end piece. $m_\partial$ counts those with first observation in the part beyond $T_i$ of the block that contains $T_i$. For fixed $T$ and large $n$ this is an A-block, so $m_\partial$ has $L^2$ norm $O_T(n^{1/3})$.

The blocks of end $i$ start at $K_i$, and do not depend on $T$. For Proposition 7 in one end, the other end lies in the piece "everything outside the outer part", about which nothing is assumed. So with one constant for all $T$
$$
\limsup_n\frac{\operatorname{Var}m_{E_T}}n\le2\sum_i\limsup_n\frac{\operatorname{Var}m_{E_T,i}}n\le C\,P(E_T),\qquad C=C(a_1,b_1,a_2,b_2).
$$
*Limits.* First fix $T$ and let $n\to\infty$, then $r\to\infty$, then $k_0\to\infty$. The main part ($U_r$ and the flat pieces) then has the limit law of [V, Theorem 1] with normal variance
$$
v\,\bigl(1-p-P(E_T)\bigr),
$$
and the rest has variance at most $(C\,P(E_T)+o(1))\,n$. There are no flat pieces in a regular end, so $p$ and the Rayleigh terms do not depend on $T$. Now let $T\to\infty$, so that $P(E_T)\to0$. This gives the law and the variance in the Poisson model.

**Fixed $n$.** [V, section 7] applies to all terms but $m_{E_T}$ and $m_\partial$. The envelope for $m_\partial$ uses data of probability $o(1)$, so $\|m_\partial\|_2=O_T(n^{1/3})$ also given $N=n$.

*One-sided problems.* Let $Y^{R,i}$ be the count in the blocks of $m_{E_T,i}$ for the problem on the side of $x_0^{(i)}$ that contains the outer part, with a forced knot at $x_0^{(i)}$. In this problem every bin lies on that side of $x_0^{(i)}$, **so no bin contains $K_i$**. Lemmas 2 and 4 therefore apply without any exceptional event, and [V, Lemma 5] is not needed. (At a pole a bin may cross $z$, which these lemmas treat.) The guards refer to fewer intervals, so they are only weaker.
The piece "everything outside the outer part" is now the data between $x_0^{(i)}$ and the first block on that side. So Proposition 7 holds for $Y^{R,i}$, with the same constant.

*Agreement.* **Between $K_i$ and $T_i$** we have $\lambda\ge c_Tn$, so there are at least $c_Tn^{1/3}$ blocks for $n\ge n(T)$. If one of them is decoupling, the full and the one-sided problem have a common knot there and agree beyond it, off an event of probability $Cn^{-9}$ for the full problem. So by Lemma 6 $m_{E_T,i}=Y^{R,i}$ except with probability $C(e^{-c_Tn^{1/6}}+n^{-9})$. Conditioning on $N=n$ multiplies this by at most $C\sqrt n$, and there both counts are at most $n$. So the exceptional part adds $o(1)$ to second moments.

*Conditioning, for each end separately.* $Y^{R,i}$ uses data of probability at most $1-c_i$, with $c_i>0$ the probability on the other side of $x_0^{(i)}$. So
$$
\mathbb E\bigl[(Y^{R,i}-\mathbb EY^{R,i})^2\mid N=n\bigr]\le C(c_i)\operatorname{Var}Y^{R,i}\le C(c_i,a_i,b_i)\,\bigl(nP(E_{T,i})+1\bigr).
$$
Together $Y^{R,1}$ and $Y^{R,2}$ may use almost all data, but only $(s+t)^2\le2s^2+2t^2$ is needed. $c_i$ does not depend on $T$.

*Centering.* In the Poisson model $\mathbb Em_{E_T}=\sum_i\mathbb EY^{R,i}+o(1)$. Hence
$$
\mathbb E\bigl[(m_{E_T}-\mathbb Em_{E_T})^2\mid N=n\bigr]\le C'\bigl(nP(E_T)+1\bigr)+o(1),\qquad C'\text{ free of }T .
$$
So this term also moves the conditional mean by at most $C\sqrt{nP(E_T)}+o(\sqrt n)$, which vanishes on the scale $\sqrt n$ as $T\to\infty$. The other terms are centered as at the end of [V, section 7]. With the limits in the same order as above, law and variance for fixed $n$ follow. $\blacksquare$

## 7. The remaining obstacle

For all unimodal densities one would need Lemma 6, or a substitute, for general decreasing $f$. The proof above uses (R) in several places: a bounded slope ratio in Lemma 1, and (2.1) for the number of blocks and for the B-blocks. I have not shown that all of these can be replaced.
**The problem I see, and where exact common knots are not available, is a steep smooth drop between two long plateaus.** I do not claim that it is the only one. Suppose $f$ falls by a fixed factor over a stretch with less than one expected observation, between plateaus with $\Lambda\gg1$ expected observations each. A knot must sit in the drop. With positive probability there is no observation in or near it. Then the knot sits inside a gap at a free point $x$, and setting the derivative of the cost to zero gives
$$
2nf(x)\,(H_l-H_r)=H_l(2m_l-H_l)-H_r(2m_r-H_r). \tag{7.1}
$$
The right side depends continuously on the data on *both* sides. If the left data change, the knot moves by a small amount (of order $\Lambda^{-1/2}$ observations, heuristically). So two data sets that agree on the right of the drop need not have an exact common knot there, and on nearly flat plateaus no other knots are forced.
A proof has to show that such small shifts change later counts only with small probability and die out from plateau to plateau. That is a stability statement for the optimizer, and I do not have it.

* **At a jump** of $f$ this problem should be absent: (7.1) has no solution at a jump, and the knot sits exactly there with probability close to one (heuristic).
* I see no way to turn the effect into a counterexample. The shifts are smaller than one observation, and their effect on the next plateau is weaker still. I expect $\operatorname{Var}m\sim vn$ for every unimodal $f$ with $f'\ne0$ almost everywhere on $\{f>0\}$, with no tail condition.
* The smooth staircase (section 1) with $\frac32<a\le3$ satisfies (T) and is **not** covered, neither by (C) nor by (R).
* *Two-sided poles* are not covered. There a bin can cross the pole and reach far into the other side, where the guards of sections 3 and 4 say nothing.
* *Outside the ends* (C) is still needed. Lemma X′ of [V] and oscillating $f$ are untouched. So for densities without monotone ends the gap between (C) and (T) remains.

## 8. Quoted, heuristic, open

| Quoted | From | Status there |
|---|---|---|
| Lemma 5, Proposition 8, sections 6 and 7, Theorem 1 | [V] | refereed, repairs reread |
| Envelope, Lemma 1 | [V], from [limit-theorem.md](limit-theorem.md) | refereed |
| Probability of a shape, Lemma B | [D] | refereed |
| Split identity | [G] = [general-densities.md](general-densities.md) | refereed |
| Equivalences under (T), only for the remark in section 1 | [I], Proposition 6 | refereed |

[V, Lemma 3] is not used in the ends. Lemma 1 here is a separate proof with a bounded slope ratio.

**Heuristic:** all of section 7 except (7.1). **Open:** Theorem C for all unimodal densities under (T), and for general densities between (C) and (T).

**Repairs since the first referee reports** (reread since, "Second pass" in both reports). All issues of both referees were accepted, with one correction: in B, issue 8, at most one piece per end contains $r_0$, not two.

| Passage | New argument? |
|---|---|
| Lemma 2, pole: $0<N<2y$ written out, and $l=-\infty$ | Yes, short |
| Lemma 2, $r=\infty$: $m_l\ge\frac{aR}4U$ | Yes, one line, from A |
| Section 1, staircase fails (C) for $a\le3$ | Yes, from A |
| Lemma 6, two data sets: the truncated events coincide | Simpler reason, from A |
| Section 6, rewritten: list $\mathcal L_T$, $Z$, two ends, one-sided problem, agreement, centering | Same proof, details from B |
| Sections 1, 2, 4, 7: wording, scope of section 7 | No |

**Numerical checks** (scratch programs, not kept in the project).

* *Lemma 1.* Exact shortest paths on random paths with the shape property, slope of $\varphi$ switching between $0.25$ and $4$, $s=0.05$. $T$ was forced in all 2000 cases with $C_1\ge100$ ($R=10$ and $30$), and failed in 186 of 300 with $C_1=10$. An earlier run had 5 failures in 300. There the candidate list lacked the points $\pm w$, which the comparator uses and which exist on every real path.
* *Lemma 4.* Exact shortest paths with about 40 free positions in each gap (a grid, so exact only over these candidates), random $\theta$ and $\lambda\le K_0$. For $K_0=1$: not forced in 9 of 139 cases with $G=1$, in none of 139 for each of $G=3,6,10,20,40$. For $K_0=3$: 1 of 93 with $G=3$, none of 93 for $G=8$ and $30$. The proof asks for much larger $G$.
* *Variance.* Shortest path with free knots refined iteratively (a heuristic optimizer, as in [V] and [D]), density $\propto1/(x\log^ax)$ on $[e,\infty)$, fixed $n$. The tail is $\{\lambda\lesssim8\}$.

| $a$ | $n$ | Samples | $\mathbb Em/\sqrt n$ | $\operatorname{Var}m/n$ (SE) | Tail count: mean, variance |
|---:|---:|---:|---:|---:|---:|
| 2 | 100 | 2000 | 4.19 | 0.323 (0.010) | 17.9, 9.6 |
| 2 | 400 | 500 | 5.61 | 0.380 (0.024) | 34.3, 20.8 |
| 2 | 1000 | 160 | 6.52 | 0.400 (0.045) | 54.4, 23.5 |
| 1.7 | 400 | 400 | 6.67 | 0.342 (0.024) | 52.6, 29.9 |
| 1.5 | 100 | 2000 | 5.31 | 0.334 (0.011) | 30.6, 15.7 |
| $\frac12+x$ on $[0,1]$, for comparison | 400 | 400 | 2.14 | 0.424 (0.030) | |

[D] gives $0.35$ to $0.40$ for the named densities. For $\frac12+x$ this optimizer gave $0.319$ (0.014) at $n=100$ and $0.424$ (0.030) at $n=400$, against $0.354$ (0.015) and $0.367$ (0.010) with the solver of [D], so differences below about $0.05$ mean nothing here. The tail count has variance of the order of its mean, not of its square.

*Checks by referee A* (own programs, not kept, exact only over 12 to 24 free positions in each long gap). $y$ is the expected number of observations in a far region, and growth of $\operatorname{Var}/y$ with $y$ would speak against Proposition 7. None was seen (Poisson model):

| Tail | Samples | $y$ | $\operatorname{Var}/y$ |
|---|---:|---|---|
| $\lambda\equiv0.3$ | 2000 | 5.6, 22.5, 90 | 0.46, 0.40, 0.40 |
| $\lambda\equiv1.5$ | 800 | 5.6, 22.5, 180 | 0.38, 0.33, 0.31 |
| Type $1/(x\log^{1.2}x)$ | 1000 | 2.5, 11, 28, 308 | 0.57, 0.48, 0.47, 0.34 |
| The same as a pole | 800 | 2.5, 11, 28, 308 | 0.47, 0.49, 0.48, 0.34 |
| Sawtooth, $\theta\in\{0.1,5\}$, $\lambda$ from 0.1 to 100 | 400 | 123, 189, 410, 819 | 0.10, 0.11, 0.10, 0.11 |

Standard errors are 0.008 to 0.025. In Lemma 4 the knot was always forced from $G=8$ on, and not always for $G=2$. In Lemma 1 it was forced in all cases for $C_1\ge1000$, but not for $C_1=100$ with $a=0.2$, $b=3$. So the $C_1\ge100$ seen above is not a general threshold.

**For a referee, first** (written before the reports; both referees went through these points):

1. Lemma 4, Step 2: the comparison of $(\tau,r)$ with $[l,r)$, when $r$ is close to $\tau$ and when $l\ll\tau$.
2. Lemma 3, the right guard for $r>2x$: the count of blocks against the exponent $\lambda^{1/3}r/x$. This is what allows cells of very different size in one row.
3. Lemma 1, order of constants: $M$ depends on $a,b$ only, $R$ on $M$ and $B_1$, $C_1$ on $R$. Then (ii), and that (iii) is an exact comparison with no error $\sigma$.
4. Lemma 2: the term $s_0m_l$ for bins that reach far to the left, and bins that cross a pole.
5. Section 6: that [V] may be applied to a list $\mathcal L_T$ that does not cover $\{f>0\}$, and the order of limits with $T$ last.
