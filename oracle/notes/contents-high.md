# Windows with many observations

*By an AI agent. Not refereed.*

This note treats bins at places with high density. Let $\rho_k(\lambda)$ be the number of bins with $k$ observations per observation where the local intensity $nxf(x)$ is $\lambda$, and $\rho_*=\rho_0$ the same for all occupied bins (`IsProfile`). Let $\kappa$ be `countC` and $p_k=e^{-k}k^{k-1}/k!$.

**Theorem F1.** As $\lambda\to\infty$, $\lambda^{1/3}\rho_*(\lambda)\to\kappa$ and $\lambda^{1/3}\rho_k(\lambda)\to\kappa p_k$ for each $k\ge1$.

**Corollary.** $\pi^{(p)}_k\to p_k$ as $p\uparrow3/2$ (`lawOf`).

**Theorem A** (section 3) is a window law for a sequence of windows. It is statement (U) of [contents-critical.md](contents-critical.md), with one more hypothesis: cuts at the ends of the windows are cheap. Lemma C (section 5) proves this hypothesis for the windows that are needed.

**Status.** The proofs below are complete on paper, given theorems in Lean and Lemma 4 of contents-critical.md. I read the proof of that lemma and found no error. Exceptions are marked: section 5 has a remark on poles that is only a sketch. Nothing here is in Lean.

## 1. The constant

For $f=\lambda/x$ we have $(f|f'|)^{1/3}=\lambda^{2/3}/x$. So there are $\kappa\lambda^{2/3}$ bins and $\lambda$ observations per unit of $\log x$. The quotient is $\kappa\lambda^{-1/3}$. This confirms the constant and the power.

The same on $[0,1]$: take a cell of length $\frac12$ in $\log x$ and scale it to $[0,1]$. The density is $\varphi_0(x)=2\delta_0/(1+\delta_0x)$ with $\delta_0=e^{1/2}-1$. Then $\int(\varphi_0|\varphi_0'|)^{1/3}=2^{-1/3}$, and with $\lambda/2$ observations $\kappa2^{-1/3}(\lambda/2)^{2/3}=\frac12\kappa\lambda^{2/3}$.

## 2. What does not work

**`count_law` for one fixed density.** If $I(f)=\int(f|f'|)^{1/3}<\infty$, then the places with bounded $\lambda$ hold only $o(n^{2/3})$ bins. This is below the error of `count_law`. So `count_law` says nothing about $\rho$ at a fixed large $\lambda$, and exact scaling does not help. One needs a law for single windows and a bound for the bad windows.

**Transport as in contents-lean.md, section 3.** There one carries the density $\varphi_i$ to its limit $\varphi$ by the quantile transport. A fit of $\varphi_i$ becomes a fit of $\varphi$ with small excess, that is $o(n^{-2/3})$. This is true. But it does not give the count, since `unit_law` also needs `NearBetween` with $n^3\tau\le1$. Small excess is not enough: one can merge neighbouring bins with almost equal heights at almost no cost. In simulated fits, removing 10% of the bins in this way raised the loss by less than $10^{-4}\lambda^{4/3}$ per unit of $\log x$, while the loss itself has order $\lambda^{4/3}$.

**Contacts after the transport.** A repair suggests itself: show that a contact of the carried fit is almost a contact of the original fit. This fails. A *contact* is a point inside a bin where the gap $n(F_n-\int H)$ is zero. In a bin with $c$ observations and length $h$ the transport moves the gap by up to $c\,\sigma h$, where $\sigma\to0$ is the size of $T''$. For typical bins this is $\sigma n^{1/3}$, and the gap must be known up to a constant.

**What works.** The count is compared with the time that the gap spends in a tube of width $an^{1/3}$. A shift by $\sigma n^{1/3}$ does not matter there. The comparison is made in the original coordinates, where the fit is near optimal. The transport is used for the tube time only.

## 3. The window law for a sequence

Let $f$ be the density of the sample. For a bin $[l,r)$ and $l<v<r$ let the *split cost* at $v$ be the loss after the cut minus the loss before. Let $c_i$ be the counts, $p_i$ the expected counts, $e_i=c_i-p_i$ and $h_i$ the lengths on both sides, $h=h_1+h_2$, and $\bar e_i=e_i/h_i$, $\bar p_i=p_i/h_i$. Then
$$n^2\cdot\text{split cost}=\frac{h_1h_2}{h}\big[(\bar e_1-\bar e_2)^2-(\bar p_1-\bar p_2)^2\big].\tag{1}$$

**Theorem A.** Let $n_i\to\infty$ and let $J_i=[a_i,a_i+w_i]$ be windows in the domain with
$$\frac{f(a_i+w_is)}{f(a_i)}\to\varphi(s)\ \text{ in }C^1[0,1],\qquad\varphi>0,\ \varphi'\ne0,\qquad\nu_i=n_i\int_{J_i}f\to\infty.$$
Assume

(C) for every $\kappa'>0$, with probability tending to 1, all bins $[l,r)$ that contain $v=a_i$ or $v=a_i+w_i$ in the interior have a split cost at $v$ of at most $\kappa'\nu_i^{4/3}/(n_i^2w_i)$.

Let $w_i^*=n_i^{2/3}\int_{J_i}(f|f'|)^{1/3}$. Then for all $\varepsilon,\delta,K$ and all large $i$, with probability at least $1-\delta$, all near fits have
$$\big||\text{bins inside }J_i|-\kappa w_i^*\big|\le\varepsilon w_i^*,\qquad\big||\text{bins inside }J_i\text{ with }k\text{ observations}|-\kappa p_kw_i^*\big|\le\varepsilon w_i^*\quad(k\le K).$$

"Bins" are occupied bins. Nothing is assumed outside of the windows except (C). The density may also depend on $i$.

### 3.1 The law on $[0,1]$

**Proposition A1.** Let $\varphi_i\to\varphi$ in $C^1[0,1]$ be densities on $[0,1]$ with $\varphi>0$ and $\varphi'\ne0$. For all $\varepsilon,\delta,K$ there are $d,e>0$ such that for all large $i$ and $N\ge N_0$, for $N$ independent observations from $\varphi_i$, with probability at least $1-\delta$: all partitions $P$ with `UnitNear` $\varphi_i\,X\,d\,e\,P$ satisfy `UnitLaw` $\varphi\,\varepsilon\,K\,X\,P$.

Write $T=N^{1/3}$, and $\sigma\to0$ for the distance of $\varphi_i$ from $\varphi$ in $C^1$. Constants $C$ and $c_0>0$ depend on $\varphi$ only.

*Step 1. Transport.* Let $S$ be the increasing map with $\int_0^{S(x)}\varphi=\int_0^x\varphi_i$. It carries $\varphi_i$ to $\varphi$. We have $S'=\varphi_i/\varphi(S)$ and $\varphi(S)S''=\varphi_i'-\varphi'(S)S'^2$. So $|S-x|+|S'-1|+|S''|\le\sigma'$ with $\sigma'\to0$. Here one uses that $\varphi'$ is uniformly continuous.

A bin $b$ with length $h$, count $c$ and probability $p$ becomes a bin with the same $c$ and $p$ and length $(1+O(\sigma'))h$. Its loss is
$$\frac{(c/N-p)^2}{h}+\frac1{2h}\int_b\int_b(\varphi_i(x)-\varphi_i(y))^2dx\,dy .$$
Both terms change by a factor $1+O(\sigma')$ only. For the second, note that $(\varphi\circ S)'/\varphi_i'\to1$ uniformly because $\varphi'\ne0$, and use Cauchy's mean value theorem. So for all partitions at once
$$\mathrm{loss}_\varphi(SP)=(1+O(\sigma'))\,\mathrm{loss}_{\varphi_i}(P).$$
The least loss for $\varphi$ is at most $MT^{-2}$ with high probability (`budget_tight`). So excess $e$ for $\varphi_i$ gives excess $2e$ for $\varphi$ if $\sigma'M\le c_0e$.

*Step 2. Tube time.* Let $G_P(x)=N(F_N(x)-\int_0^xH_P)$ be the gap, and
$$Z_i(P)=\int_I\mathrm{tri}_a\big(G_P(x)/T\big)\,T\varphi_i(x)\,dx\qquad(\texttt{histTube}),\qquad \mathrm{tri}_a\le\tfrac1a,\quad \mathrm{Lip}(\mathrm{tri}_a)\le\tfrac1{a^2}.$$
Let $Z(SP)$ be the same for $\varphi$, $SP$, $SX$ and $S(I)$. Since $\varphi_i\,dx$ is carried to $\varphi\,dy$, only the gaps differ. At a point $x$ of the bin $[l,r)$,
$$|G_P(x)-G_{SP}(Sx)|=c\,\Big|\frac{Sx-Sl}{Sr-Sl}-\frac{x-l}{r-l}\Big|\le C\sigma'c\,h .$$
Let $L$ be large. Call a bin *normal* if $h\le L/T$ and $c\le2(\max\varphi_i)Nh$. In normal bins the shift is at most $C\sigma'L^2T$.

The other bins have small total length. The loss is at most $(M+1)T^{-2}$. A bin of length $h$ has loss at least $c_0h^3$, since $|\varphi_i'|$ is bounded below. So bins with $h>L/T$ have total length at most $(T/L)^2\sum h^3\le CM/L^2$. In a bin with $c>2(\max\varphi_i)Nh$ the height exceeds $\varphi_i$ by $\max\varphi_i$, so the loss is at least $c_0h$, and these bins have total length at most $CMT^{-2}$. Together
$$|Z_i(P)-Z(SP)|\le CT\Big[\frac{\sigma'L^2}{a^2}+\frac{M}{aL^2}+\frac{M}{aT^2}\Big].\tag{2}$$
For fixed $a$ take $L$ large, then $i$ and $N$ large. The right side is at most $\vartheta T$.

By `tube_limit` for the fixed density $\varphi$, applied to $SP$, the number $Z(SP)/T$ is within $\vartheta$ of $\int_I$ `tubeRate`. By `tubeRate_lim` this is within $\vartheta$ of $\kappa\int_I(\varphi|\varphi'|)^{1/3}$ for small $a$.

*Step 3. Up-crossings.* By `dens_tube`, with probability at least $1-\delta$ the number of up-crossings of $P$ in $I$ is within $\vartheta T^2$ of $T\,Z_i(P)$, in the original coordinates and for the density $\varphi_i$. The width $a_0$ there depends on the loss bound and the lower bound of the density only. In the statement the bound on $n$ may depend on the density. In the proof (`spot_sum`, `dens_tube`) it depends on the probability of the interval, on $a$ and on the number of intervals only. So it is uniform in $i$. With Step 2, for finitely many intervals $I$,
$$\big|\mathrm{ups}(P,I)-\kappa T^2\int_I(\varphi|\varphi'|)^{1/3}\big|\le4\vartheta T^2.\tag{3}$$

*Step 4. Contacts.* On $[0,1]$, $\mathrm{ups}=\mathrm{occupied}+\mathrm{contacts}$ (`ups_eq`). Use `contacts_card` for $\varphi_i$ itself. Take for $G=K$ a fixed division of $[0,1]$ into intervals on which $\varphi'$ changes by less than $\frac18\min|\varphi'|$. For large $i$ the slope condition holds on every piece inside such an interval, so $D=S=\emptyset$. The terms are:

- pieces across a division point, at most $6|G|$, and up-crossings outside of $\bigcup G$, none;
- pieces with large height, at most $4N\,\mathrm{loss}/M'=O(T)$, and long pieces, at most $2T$;
- contacts with an observation nearby (`badUps`), at most $\vartheta T^2$ by `dens_robust`, for small $\beta$. Uniformity in $i$ is as in Step 3;
- up-crossings in $[0,2d]\cup[1-2d,1]$, at most $\vartheta T^2$ by (3), if $d$ is small;
- the other contacts, at most $2N^3\tau/c_1\le2/c_1$ by `card_between`. It holds for all densities at once, and near optimality is used for $\varphi_i$, where it is given.

So $\mathrm{occupied}\ge\mathrm{ups}-5\vartheta T^2$, and clearly $\mathrm{occupied}\le\mathrm{ups}$. With (3) this is the statement on the count.

*Step 5. Contents.* Let $Q$ be the completion of $P$ (`exists_completion`): the same histogram, no contacts, and $\mathrm{occupied}(Q)=\mathrm{ups}(P)$. Then `inside_deviation` with $l=0$, $r=1$ gives the Borel law for $Q$. Its input is `good_sample` and `near_budget`. Both concern uniform times, so they hold with the same bounds for all densities. $P$ and $Q$ differ in at most $C\vartheta T^2$ bins, as in the proof of `unit_law`. $\square$

### 3.2 From $[0,1]$ to windows

*Proof of Theorem A.* This is the proof of `inside_law`, with $\nu_i^{1/3}$ in place of $n^{1/3}$. Let $N$ be the number of observations in $J=J_i$ and $\varphi_i$ the scaled density. Given $N$, the scaled observations are independent with density $\varphi_i$. By Chebyshev, $|N/\nu_i-1|\le C(\delta\nu_i)^{-1/2}$ with probability at least $1-\delta$.

*The cut.* Let $B$ be a fit within $\tau$ of the least loss. Cut the bins that contain an end of $J$. By (C) this adds at most $2\kappa'\nu_i^{4/3}/(n_i^2w_i)$. Replacing the part in $J$ by any other partition of $J$ gives a fit, so the part $P$ of the cut fit in $J$ has a loss in $J$ within $\tau+2\kappa'\nu_i^{4/3}/(n_i^2w_i)$ of the least. (`NearD.image` is this statement for `CutOK`.) If one bin contains both ends, cut twice.

*Excess.* Scale to $[0,1]$. For $g=(\nu_i/N)\varphi_i$ the partition $P$ has $\|H_P-g\|^2$ within $t=\tau'+C\kappa'N^{-2/3}$ of the least value. The passage from $g$ to $\varphi_i$ costs $O(|\nu_i/N-1|)\cdot O(N^{-1/3})+O(|\nu_i/N-1|^2)=O(N^{-5/6})$. So the excess is at most $e$ if $\kappa'$ is small and $\tau$ is small (`excess_of_near`).

*Knots near the ends.* Since $|\varphi_i'|$ is bounded below, a bin of $P$ that covers $[0,d]$ or $[1-d,1]$ has loss at least $c_0d^3$, and this is larger than $CN^{-2/3}$. So $P$ has knots $a\le d$ and $b\ge1-d$ inside $(0,1)$. They are knots of $B$ (`first_knot`, `last_knot`). Between them $B$ is within $\tau$ of optimal, with no cut costs. This is `NearBetween` for $g$. Choose $\tau$, depending on the sample, with $N^3\tau'\le1$.

Now Proposition A1 applies to $P$. The bins of $B$ inside $J$ and the bins of $P$ differ by at most 4. $\square$

## 4. Bad cells

The limit law allows a cell to be bad with small probability. The number of cells grows with $n$, so one needs a bound for the mean count on bad events. Lemma 4 of contents-critical.md gives it:

**Lemma T.** For every $\varrho>0$ there are $K_\varrho,\nu_0$ such that for every density and every window $J$ with `Win`, `FlatOn` and $\nu=n\int_Jf\ge\nu_0$ there is $U\ge0$ with $EU\le\varrho\nu^{2/3}$, and almost surely all near fits have at most $K_\varrho\nu^{2/3}+U$ bins that meet $J$.

`few_goal` alone gives the first moment only, and this is not enough. I had a second proof, with higher moments of the majorants. Lemma T is shorter.

## 5. Cuts are cheap

**Lemma C.** Let $f$ fall on $[x_1,\infty)$ with $x f(x)$ falling there too, and let $\int_{x_1}^\infty f>0$. Let $f$ be arbitrary to the left of $x_1$. Suppose that $f(vy)/f(v)\to1/y$ uniformly on $[\frac12,2]$ as $v\to\infty$. Put $\lambda=nvf(v)$. For every $\kappa'>0$ there are $C,v_0,\Lambda$ such that for $v\ge v_0$, $\lambda\ge\Lambda$, with probability at least $1-C\lambda^{-1/3}\log\lambda$, all bins that contain $v$ in the interior have a split cost at $v$ of at most $\kappa'\lambda^{4/3}/(n^2v)$.

*Proof.* Scale so that $v=1$. Then $nf(1)=\lambda$. Let $[l,r)$ be the bin. Side 1 is the left one. We use the maximal inequality
$$E\sup e^2\le A\,m\tag{4}$$
for the errors of all intervals that start at $1$ and lie in a given interval with expected count $m$ (`win_sup`).

*Right side.* We have $nf\le\lambda/x$ on $[1,\infty)$, so $\bar p_2\le\lambda$. Claim: with the stated probability $e_2^2/h_2\le\kappa''\lambda^{4/3}$ for all $r$. For $2^j\le h_2\le2^{j+1}$, by (4) the probability of failure is at most $A\lambda\log(1+2^{j+1})/(\kappa''\lambda^{4/3}2^j)$ for $j\ge0$ and $2A\lambda^{-1/3}/\kappa''$ for $j<0$. The sum over $j\ge0$ converges. Use $j<0$ down to $h_2=\lambda^{-4/3}$. This is $O(\log\lambda)$ terms. With probability at least $1-\lambda^{-1/3}$ there is no observation within $\lambda^{-4/3}$. Then for shorter $h_2$ we have $e_2^2/h_2\le\lambda^2h_2\le\lambda^{2/3}$.

*Left side, $h_1\le\frac12$.* Here $nf\le3\lambda$. In the same way $e_1^2/h_1\le\kappa''\lambda^{4/3}$. By (1) the cost is at most $2e_1^2/h_1+2e_2^2/h_2$.

*Left side, $h_1>\frac12$.* With probability at least $1-C/\lambda$ we have $|e_1|\le p_1/6$ for all such $l$. For this use (4) on intervals whose expected counts double, starting from at least $\lambda/2$. The sum of the bounds $C/(2^j\lambda)$ converges. No bound for $f$ is needed.

*Case (i), $\bar p_1\ge1.38\,\bar p_2$.* Then $(\bar p_1-\bar p_2)^2\ge(1-\frac1{1.38})^2\bar p_1^2\ge0.075\,\bar p_1^2$, and $2\bar e_1^2\le\frac2{36}\bar p_1^2\le0.056\,\bar p_1^2$. By (1) the cost is at most $\frac{h_1h_2}{h}\,2\bar e_2^2\le2e_2^2/h_2$.

If $l\ge x_1$, we are in this case. Since $f$ falls, $\bar p_1$ is at least the mean of $nf$ over $[\frac12,1]$. This is close to $2\lambda\log2>1.386\lambda$, and $\bar p_2\le\lambda$.

*Case (ii), $l<x_1$ and $\bar p_1<1.38\,\bar p_2$.* Then $h_2=p_2/\bar p_2\le1.38\,p_2h_1/p_1$, and $1/h_1=\bar p_1/p_1\le1.38\lambda/p_1$. So
$$2h_2\bar e_1^2\le2.76\,\frac{p_2e_1^2}{p_1h_1}\le3.81\,\lambda\,p_2\,\frac{e_1^2}{p_1^2}.$$
Here $p_2\le n\int_v^\infty f$ and $p_1\ge q:=n\int_{x_1}^vf$. For large $v$, $p_2\le q$. By (4) on intervals with expected counts $2^jq$, the probability that $p_2e_1^2/p_1^2>\kappa''\lambda^{1/3}$ for some $l$ is at most $\sum_jC/(\kappa''\lambda^{1/3}2^j)$. Otherwise the cost is at most $3.81\,\kappa''\lambda^{4/3}+2e_2^2/h_2$. $\square$

The mirror image holds at $-\infty$. The windows in F1 and F2 are cells $[v,\sqrt2v]$. For them $\nu\asymp\lambda$ and $w\asymp v$, so Lemma C gives (C) at both ends.

**Why `CutOK` is not enough.** `cut_cheap` bounds $e_1^2/h_1+e_2^2/h_2$ for all $l$ and $r$. At this scale the bound is false. A left part that reaches to the centre has $e_1^2\approx n$, much more than $\lambda^{4/3}$. The negative term in (1) is needed.

**Poles (sketch).** Let the arm go to a pole at $0$, and let $v\downarrow0$. If $f=0$ on the other side of the pole, the proof changes little. For $l>0$ case (i) applies. For $l\le0$ the error $e_1$ is that of $[0,v)$, one random number, and in case (ii) $e_1^2/h_1\le1.38\lambda e_1^2/p_1$. On the right the sum of (expected count)/(length) over dyadic lengths is $O(\lambda)$ because $xf$ varies slowly in $\log x$. If there is mass on both sides, the errors at all lengths on the other side must be added. This works if $|x|\,|f'|/f$ has a limit there. I have not written this out. F1 does not need poles. F2 does, for densities with a critical arm at a pole.

## 6. Proof of F1

Take `ex s` with $s=5/4$, that is $f(x)=\frac14x^{-1}(\log x)^{-5/4}$ for $x\ge e$ and $0$ elsewhere. Let $\psi=xf$, a function of $u=\log x$. Lemma C applies, with $x_1=e$. For $v\to\infty$ and $n\psi(v)\to\infty$ the cells $[v,\sqrt2v]$ satisfy Theorem A, with $\varphi(s)\propto1/(1+(\sqrt2-1)s)$. By contradiction along sequences:

**Lemma U.** For all $\varepsilon,\delta,K$ there are $\Lambda,v_0$ such that the conclusion of Theorem A holds for all $n$ and all cells with $v\ge v_0$ and $n\psi(v)\ge\Lambda$.

*Assembly.* Fix $K$ and $\omega>0$. Let $\lambda\ge\Lambda$ and $b\in(\lambda,2\lambda)$. Let $J_n$ be the set of places with $\lambda<n\psi<b$. In $u$ this is an interval of length $V_n\to\infty$, and $J_n$ moves to infinity. Divide it into cells and at most two rests. Let $w_j^*$ be as in Theorem A, and $A=\sum w_j^*=(1+o(1))\int_{J_n}(n\psi)^{2/3}du$. Let $D_k$ be the number of bins with $k$ observations and last observation in $J_n$, with $D_0$ for all occupied bins, and $p_0=1$.

- In a good cell, the count inside is within $\varepsilon w_j^*$ of $\kappa p_kw_j^*$.
- In a bad cell, the difference is at most $(\kappa+2K_\varrho)w_j^*+U_j$ by Lemma T.
- At most one bin contains a given end point of a cell. This gives at most $C\lambda^{-2/3}A+3$ bins.
- The rests hold at most $C\lambda^{2/3}$ bins in mean (`few_goal`). This is $o(A)$.

The mean of the total error is at most $\big(\varepsilon+(\kappa+2K_\varrho)\delta+2\varrho+C\lambda^{-2/3}\big)A+o(A)$. Choose $\varrho$, then $\varepsilon,\delta$, then $\Lambda$. By Markov's inequality, with probability at least $\frac34$ all near fits have $|D_k-\kappa p_kA|\le\omega A$ for $k\le K$.

By `Approx.example_law`, with probability at least $\frac34$ all near fits have $|D_k-\int_{J_n}\rho_k(n\psi)\,n\psi\,du|\le\eta\int_{J_n}n\psi\,du$. The two events have a common sample with a near fit (`exists_fit`). Divide by $\int_{J_n}n\psi\,du$. The quotient $A/\int_{J_n}n\psi\,du$ is between $b^{-1/3}$ and $\lambda^{-1/3}$, up to a factor $1+o(1)$. Let $n\to\infty$, then $\eta\to0$, then $b\downarrow\lambda$. Since $\rho_k$ is continuous (`le_of_avg`, `ge_of_avg`),
$$\big|\lambda^{1/3}\rho_k(\lambda)-\kappa p_k\big|\le\omega\qquad\text{for all }\lambda\ge\Lambda,\ 0\le k\le K.\qquad\square$$

The limits are taken in the order $n\to\infty$, then $\lambda\to\infty$. This is allowed because $\Lambda$ does not depend on $n$.

## 7. A shorter route to F1 alone

In section 6 one may fix $\lambda$ and let $n\to\infty$. Then the cells have a bounded number of observations, and Proposition A1 is not needed. This also answers the question whether one density is enough: **one fixed density, `ex (5/4)`, is enough for F1**, and the sequence of densities is only a small perturbation.

**Lemma P.** For all $\varepsilon,\delta,K$ there is $\Lambda$, and for each $\lambda\ge\Lambda$ there is $n(\lambda)$, such that for $n\ge n(\lambda)$ the conclusion of Theorem A holds for all cells in the places with $\lambda<n\psi<2\lambda$, with probability at least $1-C\delta$.

*Proof.* Let $\varphi_j$ be the scaled densities of the cells and $\varphi_0$ the limit, and $\vartheta_n=\sup_j\sup|\log(\varphi_j/\varphi_0)|$. Then $\vartheta_n\to0$ for fixed $\lambda$, because the cells move to infinity. Proceed as in section 3.2. With probability at least $1-\delta$ the number $N$ is between $c_0\lambda$ and $2\lambda$. Two remarks replace Proposition A1.

- *Law.* $\prod\varphi_j(x_i)\le e^{N\vartheta_n}\prod\varphi_0(x_i)\le2\prod\varphi_0(x_i)$ for large $n$. So an event of probability $\delta$ for $\varphi_0$ has probability at most $2\delta$ for $\varphi_j$.
- *Loss.* For a partition of $[a,b]\subset[0,1]$ the losses $\int H^2-2\int Hg$ for $g$ and $g'$ differ by at most $2\sup|g-g'|$, since $\int H\le1$. So a fit within $t$ of optimal for a multiple $m\varphi_j$, $m\le2$, is within $t+C\vartheta_n$ of optimal for $m\varphi_0$. For large $n$ we have $N^3C\vartheta_n\le\frac12$, since $N\le2\lambda$.

So `unit_law` for the one density $\varphi_0$ applies, with $\Lambda$ so large that $c_0\Lambda\ge N_0$. $\square$

Lemma P replaces Lemma U in section 6. Lemma C and Lemma T are still needed. For F2 Lemma P is not enough: there cells with $\lambda$ up to order $n$ count, and $N^3\vartheta_n$ is not small.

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

**Transport.** For $\varphi=1/((1+x)\log2)$ and densities at distance of order $0.1$, $0.01$, $0.001$, the quotient of the biases of a bin was in $[0.55,2.7]$, $[0.93,1.09]$ and $[0.992,1.008]$ over 3000 random bins. The relative shift of the gap at the middle of a bin, divided by its length, was at most $0.039$, $0.0041$ and $0.00041$. Both are of the order of the perturbation, as Step 1 and Step 2 say.

**Cuts.** The identity (1) held in $10^6$ random cases up to rounding. For exact intensity $\lambda/x$ on $(0,\infty)$ I computed the bound $\sup2e_1^2/h_1+\sup2e_2^2/h_2$ of Lemma C, in units of $\lambda^{4/3}$. The median was 2.1, 1.09 and 0.59 for $\lambda=10^3,10^4,10^5$. So it tends to 0, slowly. The $\Lambda$ of the proof is very large.

## 10. Plan for Lean

The line counts are guesses.

| | Lemma | Reuse | Lines |
|---|---|---|---:|
| 1 | Cut with the split cost (1) in place of `CutOK` | `NearD.image`, `loss_three` | 80 |
| 2 | Lemma C | `win_sup`, `side_err`, `mostly_empty` | 300 |
| 3 | Lemma P, loss and law under a perturbation | `win_transfer` | 120 |
| 4 | Lemma P, the window argument with explicit bounds | `unit_law`, `budget_tight`, `excess_of_near`, `first_knot`, `last_knot`, `NearD.between`, `unit_to_inside`; copy of `inside_law` | 230 |
| 5 | Lemma T | as in contents-critical.md, section 11, rows 1 to 3 | 285 |
| 6 | Section 6 | `few_goal`, `Approx.example_law`, `exists_fit`, `fail_and`, `meet_markov`, `le_of_avg`, `ge_of_avg`; pattern of `Approx.large` | 260 |
| 7 | Section 8 | `int_near`, `int_far`, `weight_pos`; pattern of `ProfileLawsNear` | 130 |
| | **F1 and the continuity at 3/2, short route** | | **1,405** |
| 8 | `dens_tube` and `dens_robust` with a bound on $n$ that is uniform in the density | the proofs of `spot_sum`, `dens_tube`, `dens_robust` | 80 |
| 9 | Step 1, transport | | 250 |
| 10 | Step 2 | `tube_limit`, `tubeRate_lim`, `budget_tight` | 170 |
| 11 | Steps 3 and 4 | `contacts_card`, `card_between`, `ups_eq` | 230 |
| 12 | Step 5 | `inside_deviation`, `good_sample`, `near_budget`, `exists_completion` | 70 |
| 13 | Theorem A from A1 | row 4 with A1 in place of `unit_law` | 80 |
| | **Theorem A, in addition** | | **880** |

If F2 is wanted anyway, prove Theorem A and use Lemma U in section 6. Then row 3 is not needed. Rows 1, 2 and 5 are common to both routes and can start now.

**Points to watch.**

- `good_sample`, `near_budget`, `dens_tube` and `dens_robust` have the form "for each density, for all large $n$". The proofs give bounds on $n$ that do not depend on the density, but the statements do not say so. The files would need a new statement, or the proofs must be repeated.
- `win_sup` is stated for `Win`. Case (ii) of Lemma C needs (4) for intervals with an arbitrary density. For `ex` this case is simple, since $f=0$ to the left of $e$, and then $e_1$ does not depend on $l<e$.

## 11. What is open

- Lemma C for a pole with mass on both sides (section 5). Until this is written, F2 is proved from these two notes for critical arms at infinity only.
- F1 gives no rate. The numerics suggest that the convergence is slow.
