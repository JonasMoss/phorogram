# Windows with many observations

*By an AI agent. [Refereed](../reviews/contents-high-referee.md) by a second agent: correct after small repairs, with two gaps. The repairs are made here, and the proof of Proposition A1 is shorter. [Reread](../reviews/contents-critical-reading.md) by a third agent after the repairs, with small corrections. **The results are proved in Lean**: `unit_unif`, `window_cut`, `cell_goal` and `profile_high` in [CriticalMain.lean](../lean/TameBins/CriticalMain.lean).*

This note treats bins at places with high density. Let $\rho_k(\lambda)$ be the number of bins with $k$ observations per observation where the local intensity $nxf(x)$ is $\lambda$, and $\rho_*=\rho_0$ the same for all occupied bins (`IsProfile`). Let $\kappa$ be `countC` and $p_k=e^{-k}k^{k-1}/k!$.

**Theorem F1.** As $\lambda\to\infty$, $\lambda^{1/3}\rho_*(\lambda)\to\kappa$ and $\lambda^{1/3}\rho_k(\lambda)\to\kappa p_k$ for each $k\ge1$.

**Corollary.** $\pi^{(p)}_k\to p_k$ as $p\uparrow3/2$ (`lawOf`).

**Theorem A** (section 3) is a window law for a sequence of windows. It has the conclusion of statement (U) of [contents-critical.md](contents-critical.md), and one more hypothesis: cuts at the ends of the windows are cheap. Lemmas C, D and E (section 5) prove this hypothesis for all windows that are needed, at infinity and at poles. So the contents law at index $3/2$ (Theorem F2 of contents-critical.md) holds for all critical arms (section 6.1).

**Status.** The proofs below are complete on paper, given theorems in Lean and Lemma 3 of contents-critical.md (the tail lemma). A referee found that lemma correct, as Lemma 4 of the earlier version ([report](../reviews/contents-critical-referee.md)). The [referee report](../reviews/contents-high-referee.md) on this note found two gaps, both with short repairs. Sections 3 and 5.3 are changed accordingly. The new version has been [reread](../reviews/contents-critical-reading.md), and F1, its corollary and (U) for the cells are in Lean.

## 1. The constant

For $f=\lambda/x$ we have $(f|f'|)^{1/3}=\lambda^{2/3}/x$. So there are $\kappa\lambda^{2/3}$ bins and $\lambda$ observations per unit of $\log x$. The quotient is $\kappa\lambda^{-1/3}$. This confirms the constant and the power.

The same on $[0,1]$: take a cell of length $\frac12$ in $\log x$ and scale it to $[0,1]$. The density is $\varphi_0(x)=2\delta_0/(1+\delta_0x)$ with $\delta_0=e^{1/2}-1$. Then $\int(\varphi_0|\varphi_0'|)^{1/3}=2^{-1/3}$, and with $\lambda/2$ observations $\kappa2^{-1/3}(\lambda/2)^{2/3}=\frac12\kappa\lambda^{2/3}$.

## 2. What does not work

**`count_law` for one fixed density.** If $I(f)=\int(f|f'|)^{1/3}<\infty$, then the places with bounded $\lambda$ hold only $o(n^{2/3})$ bins. This is below the error of `count_law`. So `count_law` says nothing about $\rho$ at a fixed large $\lambda$, and exact scaling does not help. One needs a law for single windows and a bound for the bad windows.

**Transport as in contents-lean.md, section 3.** There one carries the density $\varphi_i$ to its limit $\varphi$ by the quantile transport. A fit of $\varphi_i$ becomes a fit of $\varphi$ with small excess, that is $o(n^{-2/3})$. This is true. But it does not give the count, since `unit_law` also needs `NearBetween` with $n^3\tau\le1$. Small excess is not enough: one can merge neighbouring bins with almost equal heights at almost no cost. In simulated fits, removing 10% of the bins in this way raised the loss by less than $10^{-4}\lambda^{4/3}$ per unit of $\log x$, while the loss itself has order $\lambda^{4/3}$.

**Contacts after the transport.** A repair suggests itself: show that a contact of the carried fit is almost a contact of the original fit. This fails. A *contact* is a point inside a bin where the gap $n(F_n-\int H)$ is zero. In a bin with $c$ observations and length $h$ the transport moves the gap by up to $c\,\sigma h$, where $\sigma\to0$ is the size of $T''$. For typical bins this is $\sigma n^{1/3}$, and the gap must be known up to a constant.

**What works.** The count is compared with the time that the gap spends in a tube of width $an^{1/3}$. A shift by $\sigma n^{1/3}$ does not matter there. The comparison is made in the original coordinates, where the fit is near optimal. The transport is used only for statements that need small excess and nothing more: the tube time, the upper bound of the count, and the contents of the completion.

## 3. The window law for a sequence

Let $f$ be the density of the sample. For a bin $[l,r)$ and $l<v<r$ let the *split cost* at $v$ be the loss after the cut minus the loss before. Let $c_i$ be the counts, $p_i$ the expected counts, $e_i=c_i-p_i$ and $h_i$ the lengths on both sides, $h=h_1+h_2$, and $\bar e_i=e_i/h_i$, $\bar p_i=p_i/h_i$. Then
$$n^2\cdot\text{split cost}=\frac{h_1h_2}{h}\big[(\bar e_1-\bar e_2)^2-(\bar p_1-\bar p_2)^2\big].\tag{1}$$

**Theorem A.** Let $n_i\to\infty$ and let $J_i=[a_i,a_i+w_i]$ be windows in the domain. Let $f$ be $C^1$ on $J_i$, with
$$\frac{f(a_i+w_is)}{f(a_i)}\to\varphi(s)\ \text{ in }C^1[0,1],\qquad\varphi>0,\ \varphi'\ne0,\qquad\nu_i=n_i\int_{J_i}f\to\infty.$$
Assume

(C) for every $\kappa'>0$, with probability tending to 1, the following holds for $v=a_i$ and for $v=a_i+w_i$: all intervals $[l,r)$ that lie **inside a bin of a near fit** and contain $v$ in the interior have a split cost at $v$ of at most $\kappa'\nu_i^{4/3}/(n_i^2w_i)$.

Let $w_i^*=n_i^{2/3}\int_{J_i}(f|f'|)^{1/3}$. Then for all $\varepsilon,\delta,K$ and all large $i$, with probability at least $1-\delta$, all near fits have
$$\big||\text{bins inside }J_i|-\kappa w_i^*\big|\le\varepsilon w_i^*,\qquad\big||\text{bins inside }J_i\text{ with }k\text{ observations}|-\kappa p_kw_i^*\big|\le\varepsilon w_i^*\quad(k\le K).$$

"Bins" are occupied bins. Nothing is assumed outside of the windows except (C). The density may also depend on $i$.

The error is relative to $w_i^*$. This is what sums over many cells need. In Lean it is `InsideLaw f u w (ε * ∫ x in u..u + w, rate f x) K`, and not `InsideLaw f u w ε K`, whose error $\varepsilon n^{2/3}$ says nothing for a moving window.

(C) speaks of intervals inside bins, and not only of bins, because a bin that contains both ends of the window is cut twice. After the first cut, the piece for the second cut is not a bin of a near fit. Bounds for the bin alone do not give a bound for this piece.

(C) is a statement about one window. Its bad event is part of the bad event of the cell. So in a sum over cells it is treated like the other bad events, by Lemma T, and no event is needed that is common to all cells.

### 3.1 The law on $[0,1]$

**Proposition A1.** Let $\varphi_i\to\varphi$ in $C^1[0,1]$ be densities on $[0,1]$ with $\varphi>0$ and $\varphi'\ne0$. For all $\varepsilon,\delta,K$ there are $d,e>0$ such that for all large $i$ and $N\ge N_0$, for $N$ independent observations from $\varphi_i$, with probability at least $1-\delta$: all partitions $P$ with `UnitNear` $\varphi_i\,X\,d\,e\,P$ satisfy `UnitLaw` $\varphi\,\varepsilon\,K\,X\,P$.

Write $T=N^{1/3}$, and $\sigma\to0$ for the distance of $\varphi_i$ from $\varphi$ in $C^1$. Constants $C$ and $c_0>0$ depend on $\varphi$ only.

*Idea.* Carry $P$ to a partition $P'$ and the sample $X$ to a sample $X'$ of the fixed density $\varphi$. Then $P'$ has small excess and the same contents as $P$. Small excess gives the upper bound of the count. For the lower bound one needs that $P$ is near optimal, and this is known in the original coordinates only. There the up-crossings of $P$ are compared with the time in a tube, and the time in a tube is carried over.

*Order of the constants.* They are chosen in the order
$$\varepsilon,\delta,K\ \to\ \vartheta\ \to\ M\ \to\ (a_0,\beta)\ \to\ d\ \to\ a\ \to\ e\ \to\ L\ \to\ (i_0,N_0).$$

- $\vartheta=\varepsilon/28$.
- $M$: with probability at least $1-\delta/8$ the least loss for $\varphi_i$ is at most $MT^{-2}$, and the same for $\varphi$. One $M$ serves all $i$, since the constant in `oracle_risk` is $\int\varphi_i'^2+2$.
- $a_0$ and $\beta$ come from `dens_tube` and `dens_robust` on $[0,1]$, with loss bound $\Lambda=M+2$, lower bound $\frac12\min\varphi$ and mean at most $\frac18\delta\vartheta T^2$. They do not depend on $d$. By Markov's inequality the remainders are at most $\vartheta T^2$ with probability at least $1-\delta/8$ each.
- $d\le\frac18$ is so small that $\kappa\int(\varphi|\varphi'|)^{1/3}$ over $[0,2d]\cup[1-2d,1]$ is at most $\vartheta$. Put $I=[2d,1-2d]$.
- $a\le a_0$ is so small that $\int_I$ `tubeRate` is within $\vartheta$ of $\kappa\int_I(\varphi|\varphi'|)^{1/3}$ (`tubeRate_lim`).
- $e\le\frac12$ is so small that `ups_limit` for $\varphi$ and `tube_limit` for $\varphi$ and $I$ hold for the excess $2e$, with accuracy $\vartheta$.
- $L$ is large, depending on $a,M,\vartheta$. Then $i$ and $N$ are large.

The events of `ups_limit`, `tube_limit` and `completed_borel` get the failure probability $\delta/8$ each. So all seven events hold together with probability at least $1-\delta$.

*Step 1. Transport.* Let $S$ be the increasing map with $\int_0^{S(x)}\varphi=\int_0^x\varphi_i$. It carries $\varphi_i$ to $\varphi$. We have $S'=\varphi_i/\varphi(S)$ and $\varphi(S)S''=\varphi_i'-\varphi'(S)S'^2$. So $|S-x|+|S'-1|+|S''|\le\sigma'$ with $\sigma'\to0$. Here one uses that $\varphi'$ is uniformly continuous.

Let $X'=SX$ and $P'=SP$. Then $X'$ is a sample from $\varphi$. A bin $b$ with length $h$, count $c$ and probability $p$ becomes a bin with the same $c$ and $p$ and length $(1+O(\sigma'))h$. So **$P$ and $P'$ have the same contents**. The loss of the bin is
$$\frac{(c/N-p)^2}{h}+\frac1{2h}\int_b\int_b(\varphi_i(x)-\varphi_i(y))^2dx\,dy .$$
Both terms change by a factor $1+O(\sigma')$ only. For the second, note that $(\varphi\circ S)'/\varphi_i'\to1$ uniformly because $\varphi'\ne0$, and use Cauchy's mean value theorem. So for all partitions at once
$$\mathrm{loss}_\varphi(P')=(1+O(\sigma'))\,\mathrm{loss}_{\varphi_i}(P).$$
$S$ is a bijection of the partitions, so the least losses compare in the same way. Hence excess $e$ of $P$ for $\varphi_i$ gives excess $2e\le1$ of $P'$ for $\varphi$, if $\sigma'(M+1)\le c_0e$.

*Step 2. Upper bound of the count.* By `ups_eq` and `ups_limit` for the fixed density $\varphi$,
$$\mathrm{occupied}(P)=\mathrm{occupied}(P')\le\mathrm{ups}(P')\le\kappa T^2\int_0^1(\varphi|\varphi'|)^{1/3}+\vartheta T^2.\tag{2}$$

*Step 3. Tube time.* Let $G_P(x)=N(F_N(x)-\int_0^xH_P)$ be the gap, and
$$Z_i(P)=\int_I\mathrm{tri}_a\big(G_P(x)/T\big)\,T\varphi_i(x)\,dx\qquad(\texttt{histTube}),\qquad \mathrm{tri}_a\le\tfrac1a,\quad \mathrm{Lip}(\mathrm{tri}_a)\le\tfrac1{a^2}.$$
Let $Z(P')$ be the same for $\varphi$, $P'$, $X'$ and **the same interval $I$**. Then $I$ is fixed, as `tube_limit` requires. The substitution $y=S(x)$ carries $\varphi_i\,dx$ to $\varphi\,dy$ and $I$ to $S(I)$. The end points of $I$ move by at most $\sigma'$, and the integrand is at most $CT/a$. Otherwise only the gaps differ. At a point $x$ of the bin $[l,r)$,
$$|G_P(x)-G_{P'}(Sx)|=c\,\Big|\frac{Sx-Sl}{Sr-Sl}-\frac{x-l}{r-l}\Big|\le C\sigma'c\,h .$$
Call a bin *normal* if $h\le L/T$ and $c\le2(\max\varphi_i)Nh$. In normal bins the shift is at most $C\sigma'L^2T$.

The other bins have small total length. The loss is at most $(M+1)T^{-2}$. A bin of length $h$ has loss at least $c_0h^3$, since $|\varphi_i'|$ is bounded below. So bins with $h>L/T$ have total length at most $(T/L)^2\sum h^3\le CM/L^2$. In a bin with $c>2(\max\varphi_i)Nh$ the height exceeds $\varphi_i$ by $\max\varphi_i$, so the loss is at least $c_0h$, and these bins have total length at most $CMT^{-2}$. Together
$$|Z_i(P)-Z(P')|\le CT\Big[\frac{\sigma'L^2}{a^2}+\frac{M}{aL^2}+\frac{M}{aT^2}+\frac{\sigma'}a\Big].\tag{3}$$
For fixed $a$ take $L$ large, then $i$ and $N$ large. The right side is at most $\vartheta T$.

By `tube_limit` for $\varphi$, applied to $P'$, the number $Z(P')/T$ is within $\vartheta$ of $\int_I$ `tubeRate`. By `dens_tube` for $\varphi_i$, applied to $P$, $\mathrm{ups}(P,I)$ is within $\vartheta T^2$ of $T\,Z_i(P)$. With (3) and the choice of $a$,
$$\mathrm{ups}(P,I)\ge\kappa T^2\int_I(\varphi|\varphi'|)^{1/3}-4\vartheta T^2\ge\kappa T^2\int_0^1(\varphi|\varphi'|)^{1/3}-5\vartheta T^2.\tag{4}$$

*Step 4. Contacts, and the lower bound of the count.* On $[0,1]$, $\mathrm{ups}=\mathrm{occupied}+\mathrm{contacts}$ (`ups_eq`). Use `contacts_card` for $\varphi_i$ and $P$. Take for $G$ a fixed division of $[0,1]$ into intervals on which $\varphi'$ changes by less than $\frac18\min|\varphi'|$, and $K=\{[0,1]\}$. For large $i$ the slope condition holds on every piece inside an interval of $G$, so $D=S=\emptyset$. The bound for the contacts has these terms:

- pieces across a division point, at most $6|G|$, and up-crossings outside of $\bigcup G$, none;
- pieces with large height, at most $4N\,\mathrm{loss}/M'=O(T)$, and long pieces, at most $2T$;
- contacts with an observation nearby (`badUps`). This is $2\cdot$`weakUps` on $[0,1]$, at most $2\vartheta T^2$ by one use of `dens_robust`;
- contacts between the knots, at most $2N^3\tau/c_1\le2/c_1$ by `card_between`. This holds for all densities at once. Here, **and only here**, `NearBetween` is used. It is used for $\varphi_i$ and $P$, where it is given;
- $\mathrm{ups}(P,[0,2d]\cup[1-2d,1])$. This term is subtracted from $\mathrm{ups}(P)$, and $\mathrm{ups}(P,I)$ remains. So no bound for up-crossings near the ends is needed.

For large $N$ this gives with (4)
$$\mathrm{occupied}(P)\ge\mathrm{ups}(P,I)-3\vartheta T^2\ge\kappa T^2\int_0^1(\varphi|\varphi'|)^{1/3}-8\vartheta T^2.\tag{5}$$

*Step 5. Contents.* Let $Q'$ be the completion of $P'$ (`exists_completion`): the same histogram, no contacts, and $\mathrm{occupied}(Q')=\mathrm{ups}(P')$. The excess of $P'$ is at most 1, so `completed_borel` for the fixed density $\varphi$ gives the Borel law for $Q'$, with error $\vartheta T^2$. By (2) and (5), $\mathrm{ups}(P')-\mathrm{occupied}(P')\le9\vartheta T^2$. The number of bins with $k$ observations differs between $P'$ and $Q'$ by at most twice this number. So $|m_k(P)-p_k\,\mathrm{occupied}(P)|\le28\vartheta T^2=\varepsilon T^2$, as at the end of the proof of `unit_law`. $\square$

**What is used for which density.**

| Statement | Density and partition | Needs of the partition |
|---|---|---|
| `ups_limit`, `tube_limit` | $\varphi$, $P'$ | `Excess` at most a small $e$ |
| `completed_borel`, `exists_completion` | $\varphi$, $P'$ | `Excess` at most 1 |
| `dens_tube`, `dens_robust` | $\varphi_i$, $P$ | loss at most $\Lambda T^{-2}$ |
| `contacts_card` | $\varphi_i$, $P$ | nothing |
| `card_between` | $\varphi_i$, $P$ | `NearBetween` |

`Excess` is a bound for the loss of a partition of $[0,1]$. It says nothing about knots or about near optimality on parts. So no step needs that $P'$ is near optimal between knots. This would be false in general.

**What must be uniform in the density.** Only `dens_tube` and `dens_robust` on $[0,1]$, and the bound $M$ for the least loss. In the statements the bound on $n$ may depend on the density. In the proofs it comes from `spot_sum`. There it depends on the probability of the interval, which is 1 here, on $a$ and on the number of intervals, which is 1 here. The referee has checked this in the proofs.

**The shapes that are needed.** Lemma U below needs $\varphi\propto1/(1+cs)$ with $c=\sqrt2-1$ or $c=\frac1{\sqrt2}-1$ only. For these $G=\{[0,\frac12],[\frac12,1]\}$ is enough. On each half $|\varphi'|$ varies by a factor of at most $1.46$, so $|\varphi'-a|\le0.19|a|$ for the middle value $a$, and `card_between` allows $\frac14|a|$. On all of $[0,1]$ the factor is 2, and one interval is not enough.

### 3.2 From $[0,1]$ to windows

*Proof of Theorem A.* The scaled densities $\varphi_i$ below tend to $\varphi/\int_0^1\varphi$ in $C^1$, and Proposition A1 is used with this limit. This is the proof of `inside_law`, with $\nu_i^{1/3}$ in place of $n^{1/3}$. Let $N$ be the number of observations in $J=J_i$ and $\varphi_i$ the scaled density. Given $N$, the scaled observations are independent with density $\varphi_i$. By Chebyshev, $|N/\nu_i-1|\le C(\delta\nu_i)^{-1/2}$ with probability at least $1-\delta$.

*The cut.* Let $B$ be a fit within $\tau$ of the least loss. Cut the bins that contain an end of $J$. By (C) this adds at most $2\kappa'\nu_i^{4/3}/(n_i^2w_i)$. Replacing the part in $J$ by any other partition of $J$ gives a fit, so the part $P$ of the cut fit in $J$ has a loss in $J$ within $\tau+2\kappa'\nu_i^{4/3}/(n_i^2w_i)$ of the least. (`NearD.image` is this statement for `CutOK`.) If one bin $[l,r)$ contains both ends, cut first at $a_i+w_i$ and then the piece $[l,a_i+w_i)$ at $a_i$. This piece lies inside a bin of $B$, so (C) covers it.

*Excess.* Scale to $[0,1]$. For $g=(\nu_i/N)\varphi_i$ the partition $P$ has $\|H_P-g\|^2$ within $t=\tau'+C\kappa'N^{-2/3}$ of the least value. The passage from $g$ to $\varphi_i$ costs $O(|\nu_i/N-1|)\cdot O(N^{-1/3})+O(|\nu_i/N-1|^2)=O(N^{-5/6})$. So the excess is at most $e$ if $\kappa'$ is small and $\tau$ is small (`excess_of_near`). In Lean this lemma asks for `Budget`, a bound for the least loss and a bound for counts. Its proof uses the first half only. This half holds for all $\varphi_i$ with one $M$, see 3.1.

*Knots near the ends.* Since $|\varphi_i'|$ is bounded below, a bin of $P$ that covers $[0,d]$ or $[1-d,1]$ has loss at least $c_0d^3$, and this is larger than $CN^{-2/3}$. So $P$ has knots $a\le d$ and $b\ge1-d$ inside $(0,1)$. They are knots of $B$ (`first_knot`, `last_knot`). Between them $B$ is within $\tau$ of optimal, with no cut costs. This is `NearBetween` for $g$. Choose $\tau$, depending on the sample, with $N^3\tau'\le1$.

Now Proposition A1 applies to $P$. The bins of $B$ inside $J$ and the bins of $P$ differ by at most 4. $\square$

## 4. Bad cells

The limit law allows a cell to be bad with small probability. The number of cells grows with $n$, so one needs a bound for the mean count on bad events. Lemma 3 of contents-critical.md gives it:

**Lemma T.** For every $\varrho>0$ there are $K_\varrho,\nu_0$ such that for every density and every window $J$ with `Win`, `FlatOn` and $\nu=n\int_Jf\ge\nu_0$ there is $U\ge0$ with $EU\le\varrho\nu^{2/3}$, and almost surely all near fits have at most $K_\varrho\nu^{2/3}+U$ bins that meet $J$.

`few_goal` alone gives the first moment only, and this is not enough. I had a second proof, with higher moments of the majorants. Lemma T is shorter.

## 5. Cuts are cheap

### 5.1 Arms at infinity

**Lemma C.** Let $f$ fall on $[x_1,\infty)$ with $x f(x)$ falling there too, and let $\int_{x_1}^\infty f>0$. Let $f$ be arbitrary to the left of $x_1$. Suppose that $f(vy)/f(v)\to1/y$ uniformly on $[\frac12,2]$ as $v\to\infty$. Put $\lambda=nvf(v)$. For every $\kappa'>0$ there are $C,v_0,\Lambda$ such that for $v\ge v_0$, $\lambda\ge\Lambda$, with probability at least $1-C\lambda^{-1/3}\log\lambda$, **all intervals** $[l,r)$ with $l<v<r$ have a split cost at $v$ of at most $\kappa'\lambda^{4/3}/(n^2v)$.

*Proof.* Scale so that $v=1$. Then $nf(1)=\lambda$. Let $l<v<r$. Whether $[l,r)$ is a bin of a near fit plays no role. Side 1 is the left one. We use the maximal inequality
$$E\sup e^2\le A\,m\tag{6}$$
for the errors of all intervals that start at $1$ and lie in a given interval with expected count $m$ (`win_sup`).

*Right side.* We have $nf\le\lambda/x$ on $[1,\infty)$, so $\bar p_2\le\lambda$. Claim: with the stated probability $e_2^2/h_2\le\kappa''\lambda^{4/3}$ for all $r$. For $2^j\le h_2\le2^{j+1}$, by (6) the probability of failure is at most $A\lambda\log(1+2^{j+1})/(\kappa''\lambda^{4/3}2^j)$ for $j\ge0$ and $2A\lambda^{-1/3}/\kappa''$ for $j<0$. The sum over $j\ge0$ converges. (In Lean one may stop where the expected count reaches $n$, as in Lemma D.) Use $j<0$ down to $h_2=\lambda^{-4/3}$. This is $O(\log\lambda)$ terms. With probability at least $1-\lambda^{-1/3}$ there is no observation within $\lambda^{-4/3}$. Then for shorter $h_2$ we have $e_2^2/h_2\le\lambda^2h_2\le\lambda^{2/3}$.

*Left side, $h_1\le\frac12$.* Here $nf\le3\lambda$. In the same way $e_1^2/h_1\le\kappa''\lambda^{4/3}$. By (1) the cost is at most $2e_1^2/h_1+2e_2^2/h_2$.

*Left side, $h_1>\frac12$.* With probability at least $1-C/\lambda$ we have $|e_1|\le p_1/6$ for all such $l$. For this use (6) on intervals whose expected counts double, starting from at least $\lambda/2$. The sum of the bounds $C/(2^j\lambda)$ converges. No bound for $f$ is needed.

*Case (i), $\bar p_1\ge1.38\,\bar p_2$.* Then $(\bar p_1-\bar p_2)^2\ge(1-\frac1{1.38})^2\bar p_1^2\ge0.075\,\bar p_1^2$, and $2\bar e_1^2\le\frac2{36}\bar p_1^2\le0.056\,\bar p_1^2$. By (1) the cost is at most $\frac{h_1h_2}{h}\,2\bar e_2^2\le2e_2^2/h_2$.

If $l\ge x_1$, we are in this case. Since $f$ falls, $\bar p_1$ is at least the mean of $nf$ over $[\frac12,1]$. This is close to $2\lambda\log2>1.386\lambda$, and $\bar p_2\le\lambda$.

*Case (ii), $l<x_1$ and $\bar p_1<1.38\,\bar p_2$.* Then $h_2=p_2/\bar p_2\le1.38\,p_2h_1/p_1$, and $1/h_1=\bar p_1/p_1\le1.38\lambda/p_1$. So
$$2h_2\bar e_1^2\le2.76\,\frac{p_2e_1^2}{p_1h_1}\le3.81\,\lambda\,p_2\,\frac{e_1^2}{p_1^2}.$$
Here $p_2\le n\int_v^\infty f$ and $p_1\ge q:=n\int_{x_1}^vf$. For large $v$, $p_2\le q$. By (6) on intervals with expected counts $2^jq$, the probability that $p_2e_1^2/p_1^2>\kappa''\lambda^{1/3}$ for some $l$ is at most $\sum_jC/(\kappa''\lambda^{1/3}2^j)$. Otherwise the cost is at most $3.81\,\kappa''\lambda^{4/3}+2e_2^2/h_2$. $\square$

The mirror image holds at $-\infty$. The windows in F1 and F2 are cells $[v,\sqrt2v]$. For them $\nu\asymp\lambda$ and $w\asymp v$, so Lemma C gives (C) at both ends.

**Why `CutOK` is not enough.** `cut_cheap` bounds $e_1^2/h_1+e_2^2/h_2$ for all $l$ and $r$. At this scale the bound is false. A left part that reaches to the centre has $e_1^2\approx n$, much more than $\lambda^{4/3}$. The negative term in (1) is needed.

### 5.2 No bin reaches over a pole

Let $0$ be a pole and let an arm go to $0$ from the right. We assume:

- $f$ falls on $(0,x_1]$. With $u=\log(1/x)$ and $\psi=xf$ we have $\psi\to0$, $\psi'/\psi\to0$ and $-u\psi'/\psi\to p_*<\infty$ as $u\to\infty$. (These hold on every live arm with $p_*<\infty$.)
- On the other side, on $[-x_2,0)$, $f$ falls away from $0$ or is bounded. (The other side is live or not.)
- Elsewhere $f$ is arbitrary.

**Lemma D.** There are $C,y_0$, which depend on $f$, such that for $0<y\le y_0$ and all $n$ with $\lambda:=n\psi(y)\ge1$, with probability at least $1-C/\lambda$, no near fit has a bin $[l,r)$ with $l\le0$ and $r>2y$.

*Idea.* Such a bin contains the spike $[-y,y)$ and the low part $[y,2y)$. It is better to cut the spike out.

*Notation.* Let $q=n\int_0^yf$ and $m=n\int_{-y}^0f$, and let $P=(q+m)/(2y)$ be the mean of $nf$ over $[-y,y)$. The bounds needed are:

- (a) $q\ge c_0u\lambda$ with $u=\log(1/y)$. For $s>p_*$ the function $u^s\psi$ rises for large $u$, and $q=n\int_u^\infty\psi$. So $K:=q/\lambda\ge6$ for small $y$.
- (b) The mean of $nf$ over $[y,r)$ is at most $nf(y)=\lambda/y$ for all $r>2y$. If $r\le x_1$, this holds since $f$ falls. If $r>x_1$, the mean is at most $n/(x_1-y)\le2n/x_1$, and $f(y)\ge2/x_1$ for small $y$.
- (c) $y/\psi(y)\to0$, even after multiplication by any power of $u$. For $\psi(y)$ is at least a power of $1/u$, and $y=e^{-u}$.

*Three events.* Their complements have probability at most $C/\lambda$ together. We use (6), which holds for intervals with one fixed end and any density.

1. $|e|\le p/10$ for all intervals $[-s,y)$ with $s\ge0$. Here $p$ is the expected count and $e$ the error. All these intervals have $p\ge q$. Double the expected counts. The failure probability is at most $C/q$.
2. $e^2/h\le q^2/(400y)$ for all intervals $[y,y+h)$ with $h\ge y$. For $2^jy\le h\le2^{j+1}y$ inside $(0,x_1]$ the expected count is at most $C\lambda2^{j/2}$, because $\psi$ varies slowly in $u$. By (6) the failure probability is at most $C\lambda2^{j/2}\,2^{-j}q^{-2}$. The sum is at most $C\lambda/q^2$. For intervals that reach beyond $x_1$ we have $h\ge x_1/2$ and expected count at most $n$. The failure probability is at most $Cny/(x_1q^2)=C\lambda q^{-2}\,y/(x_1\psi(y))\le C\lambda/q^2$ by (c).
3. $e^2/h\le yP^2/50$ for all intervals $[-y-h,-y)$ with $h\ge y$.
 - If $f$ falls away from $0$ on the left, then $nf\le m/y$ at distance at least $y$. So the expected count for $h\le2^{j+1}y$ is at most $2^{j+1}m$, and the failure probability for this $j$ is at most $Cm/(yP)^2=4Cm/(q+m)^2\le C/q$. There are at most $Cu$ values of $j$ before $x_2$. The sum is at most $Cu/q\le C/\lambda$ by (a).
 - If $f\le B$ on the left, the sum is at most $CunBy/q^2=CBu\,\lambda q^{-2}\,y/\psi(y)\le C/\lambda$ by (c).
 - Beyond $x_2$ the failure probability is at most $Cny/(x_2q^2)\le C/\lambda$, as in 2.

Now let $[l,r)$ be a bin with $l=-s\le0$ and $r>2y$. We show that some division of it has a smaller loss, by at least a fixed positive amount for given $n,y$. Then the bin is not in a near fit.

*Case $s\le2y$.* Cut at $y$. Here $h_1=s+y\le3y$ and $h_2\ge y$. We have $\bar p_1\ge q/(3y)$ and by (b) $\bar p_2\le\lambda/y\le\frac3K\bar p_1\le\frac12\bar p_1$. By event 1, $|\bar e_1|\le\bar p_1/6$. By event 2, $\bar e_2^2\le q^2/(400y^2)$, so $|\bar e_2|\le q/(20y)\le\bar p_1/6$. By (1)
$$n^2\cdot\text{split cost}\le\frac{h_1h_2}h\Big[\frac19-\frac14\Big]\bar p_1^2<0 .$$

*Case $s>2y$.* Cut at $-y$ and at $y$. The parts are $[l,-y)$, $[-y,y)$, $[y,r)$, with lengths $h_1\ge y$, $h_2=2y$, $h_3\ge y$. For counts $c_i=p_i+e_i$ and totals $p,e,h$ the loss of the bin minus the loss of the parts is, in units of $n^{-2}$,
$$\Big[\sum_i\frac{p_i^2}{h_i}-\frac{p^2}h\Big]+\frac{e^2}h-\sum_i\frac{e_i^2}{h_i}.$$
The bracket is the variance of the three means with weights $h_i$. It is at least the part from the second and third interval alone:
$$\Big[\dots\Big]\ge\frac{h_2h_3}{h_2+h_3}(\bar p_2-\bar p_3)^2\ge\frac{2y}3\Big(\frac P2\Big)^2=\frac{yP^2}6 ,$$
since $\bar p_2=P$ and $\bar p_3\le\lambda/y\le2P/K\le P/2$. The errors are at most
$$\frac{e_1^2}{h_1}\le\frac{yP^2}{50},\qquad\frac{e_2^2}{h_2}\le\frac{(2yP/10)^2}{2y}=\frac{yP^2}{50},\qquad\frac{e_3^2}{h_3}\le\frac{q^2}{400y}\le\frac{yP^2}{100}.$$
So the gain is at least $(\frac16-\frac1{20})yP^2>0$. $\square$

**Remarks.**

- Nothing is said about the mean over $[l,-y)$. It may be as large as $2P$. The gain comes from the right side only.
- Another idea is to use many good blocks on the arm, where $n\psi$ is bounded (`Lln.core`). The probability there is no problem: it is at most $\zeta$ for each $\zeta>0$. But `Window` asks for $24n^{2/3}\le\alpha_n$. At a pole with $\psi=u^{-3/2}(\log u)^{-1}$ there are only $o(n^{2/3})$ observations between the pole and a place with bounded $n\psi$. So the hypothesis fails exactly for some critical arms. Lemma D does not need blocks.

### 5.3 Arms at a pole

**Lemma E.** Let the arm be as in 5.2. For every $\kappa'>0$ there are $C,v_0,\Lambda$ such that for $0<v\le v_0$ and $\lambda=n\psi(v)\ge\Lambda$, with probability at least $1-C\lambda^{-1/3}\log\lambda$:

1. all intervals $[l,r)$ with $0<l<v<r$ have a split cost at $v$ of at most $\kappa'\lambda^{4/3}/(n^2v)$;
2. the same holds for all intervals that lie inside a bin of a near fit and contain $v$ in the interior.

*Proof.* Part 2 follows from part 1 and Lemma D with $y=v/2$. A bin $[l',r')$ of a near fit with $l'<v<r'$ has $r'>2y$, so $l'>0$. Then all intervals inside this bin have $l>0$ too. Here $n\psi(v/2)\ge\lambda/2$ for small $v$. Now let $0<l<v<r$. The rest does not use near fits.

*Left side.* $f$ falls on $(0,v]$. If $v-l\le v/2$, then $nf\le3\lambda/v$ there, and $e_1^2/h_1\le\kappa''\lambda^{4/3}/v$ as in Lemma C. If $v-l>v/2$, then $\bar p_1$ is at least the mean of $nf$ over $[v/2,v)$, which is close to $2\lambda\log2/v$. By 5.2 (b) with $v$ in place of $y$, $\bar p_2\le\lambda/v$ (for $r\ge2v$ as there, and for $r<2v$ since $f$ falls). So we are in case (i) of Lemma C, and the cost is at most $2e_2^2/h_2$. The event $|e_1|\le p_1/6$ is as there.

*Right side.* We need $e_2^2/h_2\le\kappa''\lambda^{4/3}/v$ for all $r>v$. For $h_2\le v$ this is as in Lemma C, since $nf\le\lambda/v$. For $2^jv\le h_2\le2^{j+1}v$ with $r\le x_1$ the expected count is at most $C\lambda2^{j/2}$, and by (6) the failure probabilities sum to at most $\sum_jC2^{-j/2}\lambda^{-1/3}/\kappa''$. For $r>x_1$ we have $h_2\ge x_1/2$ and expected count at most $n$. The failure probability is at most
$$\frac{2A\,n\,v}{x_1\kappa''\lambda^{4/3}}=\frac{2A}{x_1\kappa''}\cdot\frac v{\psi(v)}\cdot\lambda^{-1/3}\le C\lambda^{-1/3}$$
by (c). So the density beyond the arm does not matter, for every $v\le v_0$, and other poles there do no harm. $\square$

## 6. Proof of F1

If F2 is formalized, this section and section 8 are not needed. Lemmas 5, 7 and 8 of contents-critical.md derive the same from Lemma U, in a shorter way. The proof here is independent of F2.

Take `ex s` with $s=5/4$, that is $f(x)=\frac14x^{-1}(\log x)^{-5/4}$ for $x\ge e$ and $0$ elsewhere. Let $\psi=xf$, a function of $u=\log x$. Lemma C applies, with $x_1=e$. For $v\to\infty$ and $n\psi(v)\to\infty$ the cells $[v,\sqrt2v]$ satisfy Theorem A, with $\varphi(s)\propto1/(1+(\sqrt2-1)s)$. By contradiction along sequences:

**Lemma U.** For all $\varepsilon,\delta,K$ there are $\Lambda,v_0$ such that the conclusion of Theorem A holds, with probability at least $1-\delta$, for all $n$ and every single cell $[v,\sqrt2v]$ with $v\ge v_0$ and $n\psi(v)\ge\Lambda$.

*Assembly.* Fix $K$ and $\omega>0$. Let $\lambda\ge\Lambda$ and $b\in(\lambda,2\lambda)$. Let $J_n$ be the set of places with $\lambda<n\psi<b$. In $u$ this is an interval of length $V_n\to\infty$, and $J_n$ moves to infinity. Divide it into cells and at most two rests. Let $w_j^*$ be as in Theorem A, and $A=\sum w_j^*=(1+o(1))\int_{J_n}(n\psi)^{2/3}du$. Let $D_k$ be the number of bins with $k$ observations and last observation in $J_n$, with $D_0$ for all occupied bins, and $p_0=1$.

- In a good cell, the count inside is within $\varepsilon w_j^*$ of $\kappa p_kw_j^*$.
- In a bad cell, the difference is at most $(\kappa+2K_\varrho)w_j^*+U_j$ by Lemma T. For the mean, replace the bad event by a measurable set of the same outer probability.
- At most one bin contains a given end point of a cell. This gives at most $C\lambda^{-2/3}A+3$ bins.
- The rests hold at most $C\lambda^{2/3}$ bins in mean (`few_goal`). This is $o(A)$.

The mean of the total error is at most $\big(\varepsilon+(\kappa+2K_\varrho)\delta+2\varrho+C\lambda^{-2/3}\big)A+o(A)$. Choose $\varrho$, then $\varepsilon,\delta$, then $\Lambda$. By Markov's inequality, with probability at least $\frac34$ all near fits have $|D_k-\kappa p_kA|\le\omega A$ for $k\le K$.

By `IsProfile.law` in the window of `window_ex`, and by `total_avg`, with probability at least $\frac34$ all near fits have $|D_k-\int_{J_n}\rho_k(n\psi)\,n\psi\,du|\le\eta\int_{J_n}n\psi\,du$. (The proof of `Approx.example_law` can be copied. That lemma itself is about `Approx`, and not about `IsProfile`.) The two events have a common sample with a near fit (`exists_fit`). Divide by $\int_{J_n}n\psi\,du$. The quotient $A/\int_{J_n}n\psi\,du$ is between $b^{-1/3}$ and $\lambda^{-1/3}$, up to a factor $1+o(1)$. Let $n\to\infty$, then $\eta\to0$, then $b\downarrow\lambda$. Since $\rho_k$ is continuous (`le_of_avg`, `ge_of_avg`), we get the bound below. In `ge_of_avg` one lower bound has to serve for all $b\in(\lambda,M)$, and here the lower bound contains $b^{-1/3}$. So use it with $M$ close to $\lambda$, and then let $M\downarrow\lambda$.
$$\big|\lambda^{1/3}\rho_k(\lambda)-\kappa p_k\big|\le\omega\qquad\text{for all }\lambda\ge\Lambda,\ 0\le k\le K.\qquad\square$$

The limits are taken in the order $n\to\infty$, then $\lambda\to\infty$. This is allowed because $\Lambda$ does not depend on $n$.

### 6.1 The contents law at index 3/2

**Lemma U for all arms.** Let $f$ satisfy `Shape` and `LogShape`, and let $D$ be a domain. Let $e$ be a live arm with $p_*<\infty$, at infinity or at a pole, and let $t$ be $|x|$ or the distance to the pole. For all $\varepsilon,\delta,K$ there are $\Lambda,u_0$ such that for all $n$ and all $v$ with $n\psi(v)\ge\Lambda$, and with $v\ge e^{u_0}$ at infinity or $v\le e^{-u_0}$ at a pole, the conclusion of Theorem A holds for the window $\{v\le t\le\sqrt2v\}$ with probability at least $1-\delta$.

*Proof.* Otherwise there is a sequence of windows where it fails, with $|\log v_i|\to\infty$ and $n_i\psi(v_i)\to\infty$. Since $\psi$ is bounded, $n_i\to\infty$. By Lemma 2 of contents-critical.md, $f(a_i+w_is)/f(a_i)\to1/(1+cs)$ in $C^1$, where $c=\sqrt2-1$ if $x$ grows with $t$, and $c=1/\sqrt2-1$ otherwise. Moreover $\nu_i\asymp n_i\psi(v_i)$ and $w_i\asymp v_i$. Lemma C or Lemma E at $t=v_i$ and at $t=\sqrt2v_i$, or its mirror image, gives (C). The hypotheses hold: on a live arm $f$ falls away from the pole or towards infinity, $\psi$ falls towards the end, $\psi'/\psi\to0$ for $p_*<\infty$, and a side of a pole that is not live has bounded $f$ near the pole. This contradicts Theorem A. $\square$

**Theorem F2 without (U).** (U) in contents-critical.md is this lemma. So Theorem F2 holds for all densities with `Shape` and `LogShape`, index $3/2$ and $I(f)=\infty$, **with critical arms at infinity or at poles**, and (U) is not assumed. The same is true for section 7 and Lemma 7 there.

**The form of (U).** The Lean form is `CellGoal` in contents-critical.md, section 2. It has `Shape`, `LogShape`, a live end with finite $p_*$, one cell, and an error relative to the number of bins in the cell. This is what the lemma says. Two remarks on the translation:

- `CellGoal` counts the distance as $u=|\log t|$, with the cell $u\le|\log t|\le u+\frac12\log2$. At a pole this cell is $\{v\le t\le\sqrt2v\}$ with $u=-\log(\sqrt2v)$. So $n\psi\ge\Lambda$ is asked there at $t=\sqrt2v$, and here at $t=v$. Since $\psi'/\psi\to0$, this changes $\Lambda$ by a factor close to 1 only.
- A law for an arbitrary density and every window of the right shape is not proved here, and it is not needed. Without a condition on $f$ outside of the window, I have no proof that long bins can be cut cheaply.

The sum over cells needs no change. For each cell it uses one bad event of probability at most $\delta$ and Lemma T. The events of Lemmas C, D and E are parts of this bad event.

## 7. A shorter route to F1 alone

In section 6 one may fix $\lambda$ and let $n\to\infty$. Then the cells have a bounded number of observations, and Proposition A1 is not needed. This also answers the question whether one density is enough: **one fixed density, `ex (5/4)`, is enough for F1**, and the sequence of densities is only a small perturbation.

**Lemma P.** For all $\varepsilon,\delta,K$ there is $\Lambda$, and for each $\lambda\ge\Lambda$ there is $n(\lambda)$, such that for $n\ge n(\lambda)$ and for each single cell $J$ in the places with $\lambda<n\psi<2\lambda$, the conclusion of Theorem A holds for $J$ with probability at least $1-C\delta$.

*Proof.* Let $\varphi_j$ be the scaled densities of the cells and $\varphi_0$ the limit, and $\vartheta_n=\sup_j\sup|\log(\varphi_j/\varphi_0)|$. Then $\vartheta_n\to0$ for fixed $\lambda$, because the cells move to infinity. Proceed as in section 3.2. With probability at least $1-\delta$ the number $N$ is between $c_0\lambda$ and $2\lambda$. Two remarks replace Proposition A1.

- *Law.* $\prod\varphi_j(x_i)\le e^{N\vartheta_n}\prod\varphi_0(x_i)\le2\prod\varphi_0(x_i)$ for large $n$. So an event of probability $\delta$ for $\varphi_0$ has probability at most $2\delta$ for $\varphi_j$.
- *Loss.* For a partition of $[a,b]\subset[0,1]$ the losses $\int H^2-2\int Hg$ for $g$ and $g'$ differ by at most $2\sup|g-g'|$, since $\int H\le1$. So a fit within $t$ of optimal for a multiple $m\varphi_j$, $m\le2$, is within $t+C\vartheta_n$ of optimal for $m\varphi_0$. For large $n$ we have $N^3C\vartheta_n\le\frac12$, since $N\le2\lambda$.

So `unit_law` for the one density $\varphi_0$ applies, with $\Lambda$ so large that $c_0\Lambda\ge N_0$. $\square$

Lemma P replaces Lemma U in section 6. Lemma C and Lemma T are still needed. For F2 Lemma P is not enough: there cells with $\lambda$ up to order $n$ count, and $N^3\vartheta_n$ is not small. The referee has worked this out: for $\psi\sim u^{-3/2}$ Lemma P reaches cells with $\lambda\lesssim n^{2/11}$ only, and the others hold about $\frac9{11}$ of the bins.

## 8. The limit $p\uparrow3/2$

Let $\Phi_k(p)=\int_0^\infty\rho_k(s)s^{-1/p}ds$ (`weight`), and $\alpha=1/p-2/3$, so $\alpha\downarrow0$. Let $\eta>0$. By F1 there is $S\ge1$ with $|\rho_k(s)-\kappa p_ks^{-1/3}|\le\eta s^{-1/3}$ for $s\ge S$. For $p\ge\frac54$ the part of the integral over $(0,S)$ is at most $\int_0^Ss^{-1/p}ds\le5S$, since $\rho_k\le1$. And
$$\int_S^\infty s^{-1/3-1/p}ds=\frac{S^{-\alpha}}\alpha .$$
So $\limsup_{\alpha\downarrow0}|\alpha\Phi_k(p)-\kappa p_k|\le\eta$. Hence $\alpha\Phi_k(p)\to\kappa p_k$, also for $k=0$ with $p_0=1$. Since $\kappa>0$, $\pi_k^{(p)}=\Phi_k/\Phi_0\to p_k$. $\square$

This is the continuity at $3/2$ from the left in `ContentsLaw`. From the right the law is constant.

## 9. Numerics

The programs are small and heuristic. They test plausibility only.

**The limit.** Poisson observations with intensity $\lambda/x$ on $[1,e^W]$. The optimizer is a shortest path with refined free knots.

| $\lambda$ | Bins | $\lambda^{1/3}\rho_*$ | $k=1$ | $k=2$ | $k=3$ |
|---:|---:|---:|---:|---:|---:|
| 50 | 8,439 | 0.78 | 0.380 | 0.156 | 0.093 |
| 400 | 9,384 | 0.72 | 0.346 | 0.131 | 0.074 |
| limit | | $0.54\pm0.03$ | 0.368 | 0.135 | 0.075 |

The limit in the last row is the estimate of $\kappa$ in [limit-constants.md](limit-constants.md). The values agree with [contents-tame.md](contents-tame.md), section 8. The convergence of $\lambda^{1/3}\rho_*$ is slow, and the table does not confirm the constant. For $\lambda\ge3000$ the optimizer had not converged in the allowed time, so these runs are not used.

**Merging.** Removing the cheapest 10% of the occupied bins raised the loss by $5\cdot10^{-5}\lambda^{4/3}$ per unit of $\log x$ for $\lambda=50$, and by less than $10^{-5}\lambda^{4/3}$ for $\lambda=400$ and $3000$. This is the point of section 2.

**Transport.** For $\varphi=1/((1+x)\log2)$ and densities at distance of order $0.1$, $0.01$, $0.001$, the quotient of the biases of a bin was in $[0.55,2.7]$, $[0.93,1.09]$ and $[0.992,1.008]$ over 3000 random bins. The relative shift of the gap at the middle of a bin, divided by its length, was at most $0.039$, $0.0041$ and $0.00041$. Both are of the order of the perturbation, as Step 1 and Step 3 say.

**Cuts.** The identity (1) held in $10^6$ random cases up to rounding. For exact intensity $\lambda/x$ on $(0,\infty)$ I computed the bound $\sup2e_1^2/h_1+\sup2e_2^2/h_2$ of Lemma C, in units of $\lambda^{4/3}$. The median was 2.1, 1.09 and 0.59 for $\lambda=10^3,10^4,10^5$. So it tends to 0, slowly. The $\Lambda$ of the proof is very large.

**Poles.** I tested the three events of Lemma D by simulation, for $\psi=u^{-3/2}$ on the right, $\log(1/y)=20$ and $100$, and four kinds of other sides: the same arm, nothing, $f=|x|^{-1/2}$ and $f$ constant. For $\lambda=100$ and $300$ samples each, the 99% quantiles of $|e_2|/p_2$ were at most $0.041$ (needed: $0.1$). Those of $e_3^2/h_3$ and $e_1^2/h_1$ were at most $2\cdot10^{-4}yP^2$ (needed: $0.01$ and $0.02$). For $\lambda=10$ and $\log(1/y)=20$ the first event can fail. The two gain inequalities held in $4\cdot10^5$ random configurations.

## 10. Plan for Lean

The line counts are guesses. The numbers of the rows are those of the first version, because contents-critical.md refers to them.

**Lemma U for all arms**, that is `CellGoal`:

| | Part | Reuse | Lines |
|---|---|---|---:|
| 1 | Cuts with the split cost (1), for intervals inside a bin | `NearD.image`, `split_sum`, `split_identity` (`TailCounts/Line`) | 90 |
| 2 | Lemma C | `win_sup`, `side_err`, `mostly_empty` | 300 |
| 4 | The window argument with explicit bounds and a relative error | `excess_of_near`, `first_knot`, `last_knot`, `NearD.between`, `unit_to_inside`; copy of `inside_law` | 230 |
| 8 | `dens_tube` and `dens_robust` on $[0,1]$, and the bound for the least loss, uniform in the density | the proofs of `spot_sum`, `dens_tube`, `dens_robust`, `oracle_risk` | 80 |
| 9 | A1, Step 1: transport | | 250 |
| 10 | A1, Step 3: tube time on one interval, one direction | `tube_limit`, `tubeRate_lim` | 130 |
| 11 | A1, Step 4: contacts | `contacts_card`, `card_between`, `ups_eq` | 150 |
| 12 | A1, Steps 2 and 5, and the constants | `ups_limit`, `completed_borel`, `exists_completion`; end of `unit_law` | 40 |
| 13 | Theorem A from A1 | row 4 | 80 |
| 14 | (6) for intervals with one fixed end and any density | `sup_stat`, `fixed_sample_max` (`LineUpper/Sup`), `tally_moments` | 50 |
| 15 | Bounds (a), (b), (c) and the dyadic sums at a pole | `rpow_monotone`, `rpow_antitone`, `End.f_pt`, `exists_drop_lim` | 90 |
| 16 | Lemma D | (1), rows 14 and 15 | 200 |
| 17 | Lemma E, given Lemma C | row 2 | 70 |
| 18 | Lemma U for all arms | row 13, part 4 of contents-critical.md | 60 |
| | **Lemma U** | | **1,820** |

The first version had 1,960 lines. Theorem A is shorter by 150 lines, and the cuts are longer by 10.

**Not counted here.** These parts are in the plan of contents-critical.md (section 12 there):

- Lemma T is parts 1 to 3 there (old row 5);
- the limit of $\rho_k$ and the limit $p\uparrow3/2$, sections 6 and 8 here, are parts 12 and 13 there (old rows 6 and 7);
- the convergence of the cells in $C^1$, used in row 18, is part 4 there.

That plan has 1,410 lines for the full `ContentsLaw`, given (U). Together this is $1410+1820=3230$ lines from what is in Lean now.

**If only F1 is wanted**, A1 and Lemmas D and E are not needed:

| | Part | Lines |
|---|---|---:|
| 1, 2, 4 | Cuts, Lemma C, window argument with `unit_law` | 620 |
| 3 | Lemma P: loss and law under a perturbation (`win_transfer`) | 120 |
| 5 | Lemma T | 285 |
| 6 | Section 6 (`few_goal`, `IsProfile.law`, `window_ex`, `total_avg`, `exists_fit`, `fail_and`, `meet_markov`, `le_of_avg`, `ge_of_avg`) | 260 |
| 7 | Section 8 (`int_near`, `int_far`, `weight_pos`) | 130 |
| | **F1 and the continuity at 3/2** | **1,415** |

If F2 is wanted anyway, row 3 and sections 6 and 8 are lost work.

### 10.1 Order of work

Six blocks can start at the same time, if the statements in 10.2 are fixed first.

| Block | Rows | Proves | Needs | Lines |
|---|---|---|---|---:|
| A | 8 | `TubeUnif`, `RobustUnif`, `LeastUnif` | nothing | 80 |
| B | 9 | `TransportGoal` | nothing | 250 |
| C | 10, 11, 12 | `UnitUnif` (A1) | statements of A and B | 320 |
| D | 1, 4, 13 | `WindowCut` (Theorem A) | statements of `UnitUnif` and `LeastUnif` | 400 |
| E | 2, 17 | `CutArm` (Lemma C, Lemma E part 1) | rows 14, 15 | 370 |
| F | 14, 15, 16 | `NoCross` (Lemma D) | nothing | 340 |
| G | 18 | `CellGoal` | statements of D, E, F and `CellShape` | 60 |

- Rows 14 and 15 are used by E and F. They come first in F, or are a small block of their own.
- `CellShape` is part 4 of contents-critical.md. The parts 1 to 5 and 8 to 10 there do not use (U), and can run at the same time as A to F.
- The longest chain is short, since each block uses only the statements of the others. The blocks B, C and D have the highest risk. In B it is the bound for the loss of all partitions at once. In C it is the order of the constants.

### 10.2 The statements between the blocks

These definitions are compiled, with small changes, in `lean/TameBins/CriticalUnit.lean` and `lean/TameBins/CriticalInterface.lean`. Those files are the ones that count. Names of the project are used as they are. The first ones are for $[0,1]$, in the namespace `OracleCount.LineCount`, with `SharpCount`, `GeneralPilot` and `SharpRisk` open.

```lean
/-- A density on [0,1] that is C¹ and positive, with a derivative without zeros. -/
structure Smooth01 (φ : ℝ → ℝ) : Prop where
  h1 : H1Density φ
  smooth : ContDiffOn ℝ 1 φ (Icc 0 1)
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < φ x
  slope : ∀ x ∈ Icc (0:ℝ) 1, derivWithin φ (Icc 0 1) x ≠ 0

/-- Distance at most σ in C¹[0,1]. -/
def C1Near (φ g : ℝ → ℝ) (σ : ℝ) : Prop := ∀ x ∈ Icc (0:ℝ) 1,
  |g x - φ x| ≤ σ ∧ |derivWithin g (Icc 0 1) x - derivWithin φ (Icc 0 1) x| ≤ σ

/-- Block A. `dens_tube` on [0,1], for one interval, with `n₀` before the density. -/
def TubeUnif : Prop := ∀ Λ δ lo : ℝ, 0 ≤ Λ → 0 < δ → 0 < lo → ∃ a₀ : ℝ, 0 < a₀ ∧
  ∀ a, 0 < a → a ≤ a₀ → ∃ n₀ : ℕ, ∀ (f g : ℝ → ℝ) (hi l r : ℝ), Dens f g → Spot f lo hi 0 1 →
    0 ≤ l → l ≤ r → r ≤ 1 → ∀ n ≥ n₀, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ I, Ioo l r ⊆ I → I ⊆ Icc l r →
          |(ups X B I : ℝ) - (n:ℝ)^(1/3:ℝ)*histTube a f X B l r| ≤ R X

/-- Block A. `dens_robust` on [0,1], with `n₀` before the density. -/
def RobustUnif : Prop := ∀ Λ δ lo : ℝ, 0 ≤ Λ → 0 < δ → 0 < lo → ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ n₀ : ℕ,
  ∀ (f g : ℝ → ℝ) (hi : ℝ), Dens f g → Spot f lo hi 0 1 →
    ∀ n ≥ n₀, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ β ≤ β₀, (weakUps β X B (Icc 0 1) : ℝ) ≤ R X

/-- Block A. The first half of `Budget`, with one `M` for all densities of bounded energy. -/
def LeastUnif : Prop := ∀ L δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ g, H1Density g →
  (∫ x in (0:ℝ)..1, deriv g x ^ 2) ≤ L → ∀ n : ℕ, 1 ≤ n →
    (sampleLaw g n).real {X | ¬ (n:ℝ)*oracleLoss g X ≤ M*cube n} ≤ δ

/-- The partition with the knots moved by S. -/
def moveBins (S : ℝ → ℝ) (B : Bins) : Bins := B.image fun b => (S b.1, S b.2)

/-- Block B. Step 1 of A1, and the shift of the gap in Step 3. -/
def TransportGoal : Prop := ∀ φ, Smooth01 φ → ∀ ϑ : ℝ, 0 < ϑ → ∃ σ : ℝ, 0 < σ ∧
  ∀ g, Smooth01 g → C1Near φ g σ → ∃ S : ℝ → ℝ, Measurable S ∧ StrictMonoOn S (Icc 0 1) ∧
    ContDiffOn ℝ 1 S (Icc 0 1) ∧ S 0 = 0 ∧ S 1 = 1 ∧
    (∀ x ∈ Icc (0:ℝ) 1, |S x - x| ≤ ϑ ∧ (∫ t in (0:ℝ)..S x, φ t) = ∫ t in (0:ℝ)..x, g t) ∧
    ∀ n : ℕ, (sampleLaw g n).map (fun X i => S (X i)) = sampleLaw φ n ∧
      ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ioo (0:ℝ) 1) →
        |oracleLoss φ (fun i => S (X i)) - oracleLoss g X| ≤ ϑ * oracleLoss g X ∧
        ∀ B, FreePartition B → FreePartition (moveBins S B) ∧
          |histLoss φ (fun i => S (X i)) (moveBins S B) - histLoss g X B| ≤ ϑ * histLoss g X B ∧
          occupied (fun i => S (X i)) (moveBins S B) = occupied X B ∧
          (∀ k, sizeCount (fun i => S (X i)) (moveBins S B) k = sizeCount X B k) ∧
          ∀ b ∈ B, ∀ x ∈ Ico b.1 b.2,
            |gap (fun i => S (X i)) (moveBins S B) (S x) - gap X B x| ≤
              ϑ * (n * sampleMass X b.1 b.2) * (b.2 - b.1)

/-- Block C. Proposition A1, with explicit constants in place of a sequence. -/
def UnitUnif : Prop := ∀ φ, Smooth01 φ → ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ K : ℕ,
  ∃ d e σ : ℝ, ∃ N₀ : ℕ, 0 < d ∧ d ≤ 1/4 ∧ 0 < e ∧ 0 < σ ∧
    ∀ g, Smooth01 g → C1Near φ g σ → ∀ N ≥ N₀, ∃ E : Set (Fin N → ℝ), MeasurableSet E ∧
      (sampleLaw g N).real Eᶜ ≤ δ ∧ ∀ X ∈ E, ∀ B, UnitNear g X d e B → UnitLaw g ε K X B
```

The conclusion of `UnitUnif` is for $g$, and not for $\varphi$, so that `unit_to_inside` applies. The two rate integrals are close for small $\sigma$.

The next ones are for the line, in the namespace `TameBins.Profile.Tails`, with `TameBins.Sparse.Ends` open and with the names above.

```lean
/-- The loss with one more knot at `v`, minus the loss of the bin `[l,r)`. -/
def cutCost (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (l v r : ℝ) : ℝ :=
  binValue f X l v + binValue f X v r - binValue f X l r

/-- (C) at `v`, for all intervals inside a bin of `B`. -/
def CutIn (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (B : Bins) (v κ : ℝ) : Prop :=
  ∀ b ∈ B, ∀ l r, b.1 ≤ l → l < v → v < r → r ≤ b.2 → cutCost f X l v r ≤ κ

/-- Block D. Theorem A, with explicit constants in place of a sequence. -/
def WindowCut : Prop := ∀ φ, Smooth01 φ → ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ K : ℕ,
  ∃ κ σ Λ : ℝ, 0 < κ ∧ 0 < σ ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ), Density f → IsDomain f D →
    ∀ (n : ℕ) (u w q : ℝ), 0 < w → u ∈ D → u + w ∈ D → (∫ x in u..u + w, f x) = q → 0 < q →
      Smooth01 (unitFun f u w q) → C1Near φ (unitFun f u w q) σ → Λ ≤ n * q →
      samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
        CutIn f X B u (κ * (n * q) ^ (4 / 3 : ℝ) / (n ^ 2 * w)) ∧
        CutIn f X B (u + w) (κ * (n * q) ^ (4 / 3 : ℝ) / (n ^ 2 * w))} ≤ ENNReal.ofReal δ →
      samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
        InsideLaw f u w (ε * ∫ x in u..u + w, rate f x) K X B} ≤ ENNReal.ofReal (2 * δ)

/-- Block E. Lemma C (`e.ρ = 1`) and part 1 of Lemma E (`e.ρ = -1`). No near fits. -/
def CutArm : Prop := ∀ f, Shape f → LogShape f → ∀ (e : End) (p : ℝ), Live f e →
  HasLim f e (p : EReal) → ∀ κ δ : ℝ, 0 < κ → 0 < δ → ∃ Λ v₀ : ℝ, ∀ (n : ℕ) (v : ℝ),
    v₀ ≤ v → Λ ≤ n * e.psi f v →
      samples f n {X | ¬∀ l r, l < e.pt v → e.pt v < r → (e.ρ = 1 ∨ e.z ∉ Icc l r) →
        cutCost f X l (e.pt v) r ≤
          κ * (n * e.psi f v) ^ (4 / 3 : ℝ) / (n ^ 2 * Real.exp (e.ρ * v))} ≤ ENNReal.ofReal δ

/-- Block F. Lemma D: a bin around a point of the arm does not reach the pole. -/
def NoCross : Prop := ∀ f D, Shape f → LogShape f → IsDomain f D → ∀ (e : End) (p : ℝ),
  e.ρ = -1 → Live f e → HasLim f e (p : EReal) → ∀ δ : ℝ, 0 < δ → ∃ Λ v₀ : ℝ,
    ∀ (n : ℕ) (v : ℝ), v₀ ≤ v → Λ ≤ n * e.psi f v →
      samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → ∀ b ∈ B,
        b.1 < e.pt v → e.pt v < b.2 → e.z ∉ Icc b.1 b.2} ≤ ENNReal.ofReal δ

/-- The limit shape of a cell. -/
def cellLimit (e : End) (s : ℝ) : ℝ :=
  let c : ℝ := if e.σ = 1 then √2 - 1 else 1 / √2 - 1
  c / Real.log (1 + c) / (1 + c * s)

/-- Part 4 of contents-critical.md, as it is used in block G. -/
def CellShape : Prop := ∀ f, Shape f → LogShape f → ∀ (e : End) (p : ℝ), Live f e →
  HasLim f e (p : EReal) → ∀ σ : ℝ, 0 < σ → ∃ v₀ : ℝ, ∀ v ≥ v₀, ∃ q : ℝ, 0 < q ∧
    (∫ x in cellLeft e v..cellLeft e v + cellLen e v, f x) = q ∧
    Smooth01 (unitFun f (cellLeft e v) (cellLen e v) q) ∧
    C1Near (cellLimit e) (unitFun f (cellLeft e v) (cellLen e v) q) σ
```

Block G is then: from `WindowCut` for the two functions `cellLimit`, from `CutArm` and `NoCross` at `v` and at `v + log 2 / 2`, and from `CellShape`, prove `CellGoal`.

**Points to watch.**

- `unitFun`, `Piece` and `IsKnot` exist more than once in the project. `LineCount.unitFun` (four arguments and `x`) and `OracleCount.IsKnot` are meant.
- `unit_to_inside` ends in `InsideLaw` with an absolute error for the windows of one density. Rows 4 and 13 need the relative form.
- `win_transfer` has the form "for all large $n$" for one window. Row 4 needs it for one $n$, with a bound that depends on $nq$ only. The proof gives this.
- `win_sup` is stated for `Win`. Case (ii) of Lemma C and Lemma D need (6) for intervals with an arbitrary density (row 14).

## 11. What is open

- *Lean.* Nothing that F1 and F2 need. The proofs are in the files `Critical*.lean` in `lean/TameBins`. They are shorter than this note in places. In Step 3 of A1 the constant $L$ and the normal bins are not needed, since the bound $\sum h^3\le C\cdot\mathrm{loss}$ covers long bins directly. In section 5, Lemma C and part 1 of Lemma E are one lemma in the distance to the end, for infinity and poles and both directions.
- (U) in full generality, with an arbitrary density outside of the windows, is not proved (section 6.1). F1 and F2 do not need it.
- F1 gives no rate. The numerics suggest that the convergence is slow.
