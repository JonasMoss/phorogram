# The normal limit in Lean: windows, flat intervals, rest

By an AI agent. Status: `NormalLimit` (in `lean/TameBins/Goals.lean`) is reduced in Lean to **one** statement, `RestSmall`. The limit in the windows (`WindowNormal`) and the assembly are proved here, the limit on the flat intervals (`FlatLimit`) is proved in [flat-rayleigh.md](flat-rayleigh.md), part A. `RestSmall` is open in Lean. On paper its content is the variance bounds that [normal-limit.md](normal-limit.md), sections 3.1 to 3.3, quotes from other notes. This note has not been refereed, but sections 2 to 4 are checked by Lean without `sorry` and with the three standard axioms only.

```
theorem TameBins.normalLimit_of_rest (hR : RestSmall) : NormalLimit      -- NormalMain.lean
```

## 1. The interface

File `NormalInterface.lean`. $f$ is a density on the line, $P$ its law, $X_1,\dots,X_n$ are iid. All statements are for a fixed size $n$ of the sample.

* A **window** is $[u,w)$ such that $f$ is $C^2$, positive and $f'\ne0$ on a neighbourhood of $[u,w]$ (`IsWindow f u w`).
* $T_{[u,w)}$ is the least or the greatest number of occupied bins for the histogram problem on $[u,w)$ alone, with knots at $u$ and $w$ (`win f n u w`, where `win` is `winLo` or `winHi`). It is a function of the data in $[u,w)$, and it lies between $0$ and the number of data.
* $J_1,\dots,J_K$ are the maximal flat intervals, and $T_{J_k}$ is the count of the problem on $J_k$ alone (`onFlat`).

**`WindowNormal v`.** For every density $f$, every window and both counts, with $q=P[u,w)$ and $T=T_{[u,w)}$:

1. For all real $t$ and all functions $\Phi_n$ of the data outside of $[u,w)$ with $|\Phi_n|\le1$,
$$\mathbb E\Bigl[e^{it(T-\mathbb ET)/\sqrt n}\,\Phi_n\Bigr]-e^{-vqt^2/2}\,\mathbb E\Phi_n\to0 .$$
2. $\operatorname{Var}T/n\to vq$.

**`FlatLimit`.** For disjoint flat intervals the variables $(T_{J_k}-\mathbb ET_{J_k})/\sqrt n$, for the greatest counts, converge jointly to independent $\sqrt{P(J_k)}\,(R_k-\sqrt{\pi/2})$ with standard Rayleigh $R_k$, and so do the means of continuous functions of at most quadratic growth.

**`RestSmall`.** For every $f$ with `Shape f`, every domain $D$ and the maximal flat intervals $J_k$, and for the least count with $T$ = least, and for the greatest count with $T$ = greatest: for every $\varepsilon>0$ there are finitely many disjoint windows $[u_i,w_i)$ with
$$\sum_iP[u_i,w_i)\ge P\{f'\ne0\}-\varepsilon,\qquad
\operatorname{Var}\Bigl(\text{count}-\sum_iT_{[u_i,w_i)}-\sum_kT_{J_k}\Bigr)\le\varepsilon n\quad\text{for large }n .$$

*Why this is weak.* The windows are chosen by whoever proves it, for each $\varepsilon$. They may be chosen for the least and for the greatest count separately. The means do not occur, no rate is asked for, and the size from which on the bound holds may depend on everything. For a step density $P\{f'\ne0\}=0$, there may be no windows at all, and the statement is about the flat intervals only.

**Theorem 1** (`normalLimit_of_parts`). `WindowNormal v` with $v>0$, `FlatLimit` and `RestSmall` imply `NormalLimit`.

**Theorem 2** (`Normal.window_normal`). There is $v>0$ with `WindowNormal v`.

## 2. Proof of Theorem 1

Files `NormalTools.lean`, `NormalPieces.lean`, `NormalAssembly.lean`.

**Convergence.** Write $Z_n\to\nu$ in the sense of `Lim` if the characteristic functions of $Z_n$ converge to that of $\nu$ and $\mathbb EZ_n^2\to\int z^2d\nu<\infty$.

*(a) This gives the limit of $\mathbb E\varphi(Z_n)$ for continuous $\varphi$ with $|\varphi(z)|\le C(1+z^2)$* (`Lim.quad`). By Lévy's theorem $\mathbb E\psi(Z_n)\to\int\psi\,d\nu$ for bounded continuous $\psi$. Let $c_M(z)$ be $z$ cut off at $\pm M$. Then $\mathbb E[Z_n^2-c_M(Z_n)^2]\to\int(z^2-c_M^2)d\nu$, which is small for large $M$. And $|\varphi(z)-\varphi(c_M(z))|\le C'(z^2-c_{M/2}(z)^2)$, because the left side is zero for $|z|\le M$ and $z^2-c_{M/2}(z)^2\ge\frac34z^2$ for $|z|\ge M$.

*(b) Approximation* (`Lim.of_approx`). Suppose for every $\varepsilon>0$ there are $Y_n\to\nu_\varepsilon$ with $\mathbb E(Z_n-Y_n)^2\le\varepsilon$ for large $n$, and the characteristic functions and the second moments of $\nu_\varepsilon$ converge to those of $\nu$. Then $Z_n\to\nu$. Indeed the characteristic functions of $Z_n$ and $Y_n$ at $t$ differ by at most $|t|\sqrt\varepsilon$, and $|\|Z_n\|_2-\|Y_n\|_2|\le\sqrt\varepsilon$.

*(c) A nearly independent normal variable* (`Lim.add`). Let $Y_n\to\nu$, $\mathbb ES_n^2\to r$, and
$$\mathbb E[e^{isS_n}e^{itY_n}]-e^{-rs^2/2}\,\mathbb Ee^{itY_n}\to0\qquad\text{for all }s,t.$$
Then $S_n+Y_n\to N(0,r)*\nu$. The characteristic function is the case $s=t$. For the second moment: $S_n+Y_n$ and $S_n-Y_n$ both have limits in law, with second moment $r+\int z^2d\nu$ each. Second moments cannot drop in the limit (cut off as in (a)), so $\liminf\mathbb E(S_n\pm Y_n)^2\ge r+\int z^2d\nu$. By the parallelogram identity the sum of the two is $2\mathbb ES_n^2+2\mathbb EY_n^2\to2(r+\int z^2d\nu)$. So both converge to $r+\int z^2d\nu$.

**The windows are disjoint from each other and from the flat intervals.** The first is part of `RestSmall`. For the second, $f'\ne0$ near a window, and $f$ is constant on a flat interval up to finitely many points (`IsWindow.disjoint_flat`).

**The sum** (`sum_lim`). Let $S_n$ be the sum of the centred counts of the windows, divided by $\sqrt n$, and $Y_n$ a function of the data in the flat intervals with $Y_n\to\nu$. Take the windows off one after the other: in $\mathbb E[e^{isS_n}e^{itY_n}]$ the factor of the last window is removed by `WindowNormal`, item 1. $\Phi_n$ is the product of all other factors, which is a function of the data outside of this window. After all steps, with $r=v\sum_iP[u_i,w_i)$,
$$\mathbb E[e^{isS_n}e^{itY_n}]-e^{-rs^2/2}\,\mathbb Ee^{itY_n}\to0 .$$
The second moments are treated in the same induction: with one window at a time, (c) gives the limit of the second moment of the sum from item 2. So $S_n+Y_n\to N(0,r)*\nu$.

**The flat part.** For the greatest count $Y_n=\sum_k(T_{J_k}-\mathbb ET_{J_k})/\sqrt n\to\sum_k\sqrt{P(J_k)}\,(R_k-\sqrt{\pi/2})$ by `FlatLimit`. For the least count $T_{J_k}\le1$, because for a constant density one bin is best (`IsFlat.least`). So $Y_n\to0$ in mean square.

**The end** (`count_lim`). Let $Z_n$ be the centred count divided by $\sqrt n$. Given $\varepsilon$, take the windows of `RestSmall`. Then $\mathbb E(Z_n-S_n-Y_n)^2\le\varepsilon$ for large $n$, since the left side is the variance in `RestSmall` divided by $n$. And $S_n+Y_n\to N(0,r)*\nu$ with $r=v\sum_iP[u_i,w_i)$. Since the windows are disjoint and lie in $\{f'\ne0\}$,
$$v\,(P\{f'\ne0\}-\varepsilon)\le r\le v\,P\{f'\ne0\}.$$
So the characteristic functions at $t$ and the second moments of $N(0,r)*\nu$ and $N(0,vP\{f'\ne0\})*\nu$ differ by at most $v\varepsilon t^2/2$ and $v\varepsilon$. Now (b) and (a) give `NormalLimit`. $\blacksquare$

The counts are between $0$ and $n$ almost surely, and measurable up to null sets, so all moments exist (`bounded_count`, and `Measurable.lean`).

## 3. A sum over some of the blocks, with a factor for the data outside

Files `NormalOutside.lean`, `NormalLocal.lean`. This is the new step. In the theory for $[0,1]$ all blocks take part, and there is no factor.

**The Poisson model.** $N$ is a Poisson variable with mean $n$, and the data are $N$ iid points with law $\mu$. The line is divided into $K$ regions $A_a$, $cn^{1/3}\le K\le n^{1/3}/c$, with $c/K\le\mu(A_a)\le1/(cK)$. $Y_a$ is a function of the data in $A_a$ with mean zero and $\mathbb EY_a^4\le Mn^{4/3}$. (This is the structure `Windows` of `CountClt`.) Let $s$ be a set of at least $c'n^{1/3}$ regions, $U=\bigcup_{a\in s}A_a$, $q=\mu(U)>0$, and $Y_a=0$ for $a\notin s$. Put $S=\sum_aY_a$, $V=\operatorname{Var}S/n$ and $C=\operatorname{Cov}(S,N)/n$.

**Theorem 3** (`outside_limit`). For all $t$ and $\eta>0$ there is $\vartheta>0$ such that, if $|C|\le\vartheta$ for all large $n$, then for all large $n$ and all functions $\Phi$ of the data outside of $U$ with $|\Phi|\le1$
$$\Bigl|\mathbb E\bigl[(e^{itS/\sqrt n}-e^{-Vt^2/2})\,\Phi\ \big|\ N=n\bigr]\Bigr|\le\eta .$$

*Proof.* Let $p_n=P(N=n)$, so $1/(p_n\sqrt n)$ is bounded. By Fourier inversion for the integer variable $N$
$$\mathbb E[\Psi\mid N=n]=\frac1{2\pi p_n\sqrt n}\int_{-\pi\sqrt n}^{\pi\sqrt n}\mathbb E\bigl[\Psi e^{iu(N-n)/\sqrt n}\bigr]du .$$
Let $N_a$ be the number of data in $A_a$ and
$$g(t,u)=\prod_{a\in s}\mathbb E\exp\Bigl(\tfrac i{\sqrt n}\bigl(tY_a+u(N_a-n\mu(A_a))\bigr)\Bigr).$$
Take $\Psi=(e^{itS/\sqrt n}-z)\Phi$ with $z=e^{-Vt^2/2}$. The data in different regions are independent, and so are the data in $U$ and outside. So the mean in the integral is $(g(t,u)-z\,g(0,u))$ times a number of absolute value at most one (`part_mean`).

*Limit of $g$.* Each factor has mean zero in the exponent. By the bounds for the fourth moments the expansion of second order has an error of order $1/n^{1/3}\cdot n^{-1/6}$ for each factor, so $g(t,u)-G(t,u)\to0$ for fixed $u$, with
$$G(t,u)=\exp\bigl(-\tfrac12(Vt^2+2Ctu+qu^2)\bigr)$$
(`part_point`). *Domination.* $|g(t,u)|\le D(1+u^2)^{-1}$ for $|u|\le\pi\sqrt n$, with $D$ free of $n$ and $u$ (`part_dom`). This is the bound of the theory on $[0,1]$. It uses the factors of the regions one by one, so $c'n^{1/3}$ of them are enough. $G$ has a bound of the same kind, because $q>0$ and $|C|\le1$. So $\int|g-G|du\to0$ for $t$ and for $0$ in place of $t$ (`part_limit`).

*The main term.* $G(t,u)-zG(0,u)=z\,e^{-qu^2/2}(e^{-Ctu}-1)$. With $|C|\le\vartheta\le1$ its integral over $u$ is at most $\vartheta$ times a number that depends on $t$ and $q$ only. Take $\vartheta$ small. $\blacksquare$

## 4. Proof of Theorem 2

### 4.1 A window in the unit interval

Files `NormalGrid.lean`, `NormalUnit.lean`. Let $g$ be a continuous density on $[0,1]$ that is positive and consists of finitely many $C^1$ pieces with $g'\ne0$, up to their ends (`PieceSmooth`). Let $0<b<1$ and $q=\int_0^bg$. The window is $[0,b)$.

*Quoted from `CountClt`* ([clt-lean.md](clt-lean.md), [clt-class-lean.md](clt-class-lean.md)), all in Lean:

* (Q1) There is $v>0$, the same for all $g$ and both counts, with: for every $\vartheta>0$ and all intervals $[a,a')$ of length at least $L(\vartheta)n^{-1/3}$, at most a constant times $n^{-1/3}$, and without a point of a finite set inside, $|\operatorname{Var}T_{[a,a')}-vn\int_a^{a'}g|\le\vartheta n\int_a^{a'}g$ and $|\operatorname{Cov}(T_{[a,a')},N)|\le\vartheta n\int_a^{a'}g$ for large $n$, in the Poisson model (`PieceSmooth.long_close`, `exists_rate`, `window_near`).
* (Q2) If an interval is cut into $R$ blocks of length at least $b_0n^{-1/3}$, then the count of the interval minus the sum of the counts of the blocks has a variance of at most $C_1Rn^{2/3}$ (`defect_variance`).
* (Q3) A bound for the fourth moments of the counts (`envelope`), a grid with blocks of $L$ to $2L$ units through given points (`exists_isGrid`), and the normal limit with second moments for the sum over all blocks (`Windows.clt`).

*The sum over the blocks.* Cut $[0,1]$ into blocks of length between $Ln^{-1/3}$ and $2Ln^{-1/3}$, with a cut at $b$. Let $Y_a$ be the centred count of block $a$ if it lies in $[0,b)$, and $Y_a=0$ if not. These satisfy the hypotheses of section 3 with $s$ the blocks in $[0,b)$ (`grid_share`). By (Q1) $|V-vq|\le\vartheta$ and $|C|\le\vartheta$ if $L$ is large and then $n$ is large. The few blocks with an exceptional point inside have a total variance of order $n^{2/3}$ (`grid_sums`).

*The rest.* By (Q2) $\operatorname{Var}(T_{[0,b)}-\sum_{a}T_a)\le C_1Rn^{2/3}\le(C_1/L)n$ in the Poisson model (`grid_rest`).

**Lemma 4** (`transfer_window`). For every $\delta>0$ there is $C_2$ such that for large $n$, every law $\mu$, every $S$ with $\mu(S)\le1-\delta$ and every function $X\ge0$ of the data in $S$: $\mathbb E[X\mid N=n]\le C_2\,\mathbb EX$.

*Proof.* Let $k$ be the number of data in $S$ and $N'$ the number outside, which is a Poisson variable with mean $r\ge\delta n$. By independence $\mathbb E[X\mid N=n]=\mathbb E[X\,P(N'=n-k)/p_n]$, where in $P(N'=n-k)$ the number $k$ is fixed. By Stirling's formula every atom of $N'$ is at most a constant times $1/\sqrt{r}$, and $p_n\ge c/\sqrt n$. $\square$

Lemma 4 for $X=(D-\mathbb ED)^2$, with $D=T_{[0,b)}-\sum_aT_a$, gives $\operatorname{Var}(D\mid N=n)\le C_2(C_1/L)n$. So for every $\vartheta,\varepsilon>0$ there is $L$ such that for large $n$ both bounds hold: $|V-vq|,|C|\le\vartheta$ and $\operatorname{Var}(T_{[0,b)}-S\mid N=n)\le\varepsilon^2n$ (`exists_blocks`).

*The limit* (`unit_limit`). For a function $\Phi$ of the data outside, compare step by step, at $N=n$:
$$e^{it(T-\mathbb ET)/\sqrt n}\ \to\ e^{itS/\sqrt n}\ \to\ e^{-Vt^2/2}\ \to\ e^{-vqt^2/2}.$$
The first step costs at most $|t|(\varepsilon+|\mathbb ES|/\sqrt n)$, and $\mathbb E[S\mid N=n]/\sqrt n\to0$ by (Q3). The second costs $\eta$ by Theorem 3, and the third at most $\vartheta t^2/2$. For the variance: $\operatorname{Var}(S\mid N=n)/n-(V-C^2)\to0$ by (Q3), $|V-C^2-vq|\le2\vartheta$ for $\vartheta\le1$, and the standard deviations of $T$ and $S$ differ by at most $\varepsilon\sqrt n$.

One detail. In the theory for $[0,1]$ the first region also contains the complement of $[0,1)$. It has probability zero. So here $\Phi$ is taken as a function of the number of data outside of $[0,b)$, and this number is almost surely that of the data outside of $U$ (`count_null`). By 4.2 this is enough.

### 4.2 From the unit interval to a window of $f$

Files `NormalZoom.lean`, `NormalWindow.lean`. Let $[u,w)$ be a window of $f$, $\ell=w-u$ and $\sigma(x)=(x-u)/(2\ell)$, so $\sigma$ takes $[u,w)$ to $[0,\frac12)$.

**The density $g$** (`exists_model`, `exists_unit`). Put $g(y)=2\ell f(u+2\ell y)$ on $[0,\frac12]$. Then $\int_0^{1/2}g=q=P[u,w)$, and $q<1$ because $f>0$ to the right of $w$. Continue $g$ on $[\frac12,1]$ with two linear pieces, from $A=g(\frac12)$ to $B$ on a length $\theta$ and from $B$ to $B'$ on the rest, such that the two together have the mass $m=1-q$. With $\theta=\min(\frac14,\frac m{4A})$ and $B=\min(\frac A2,\frac m4)$ the first piece has a mass of at most $\frac3{16}m$, so $B'$, which is then determined by the mass, satisfies $B'\ge3m>B$. So $0<B<A$, $B<B'$, and all slopes are different from zero. $g$ is continuous, positive and `PieceSmooth`.

**The counts agree** (`Scaled.winCounts`). $f(x)=\sigma'g(\sigma(x))$ in the window. So the cost of a partition of $[u,w)$ for $f$ is $\sigma'$ times the cost of its image for $g$, for the same data and the same $n$. So $T^f_{[u,w)}$ is $T^g_{[0,1/2)}$ of the moved data.

**The laws agree** (`Moved.law`). The image of the law of $f$ and the law of $g$ agree on $[0,\frac12)$. So in the Poisson model the data in the window have the same law.

**Fixed $n$, with a factor** (`Moved.exists_outside`). Let $F$ be a function of the data in the window and $\Phi$ one of the data outside. By independence in the Poisson model
$$p_n\,\mathbb E[F\Phi\mid N=n]=\sum_{k\le n}\mathbb E[F;\ N_{\rm in}=n-k]\ \mathbb E[\Phi;\ N_{\rm out}=k].\tag{4.1}$$
Put $A(k)=\mathbb E[\Phi\mid N_{\rm out}=k]$, so $|A|\le1$ if $|\Phi|\le1$. $N_{\rm out}$ has the same law for $f$ and for $g$, since $q$ is the same. So (4.1) for $f$, $F$ and $\Phi$ equals (4.1) for $g$, the same $F$ and the function $A(N_{\rm out})$. So
$$\mathbb E_f[F\Phi\mid N=n]=\mathbb E_g[F\,A(N_{\rm out})\mid N=n].$$
For $\Phi=1$ this says that statistics of the window have the same law for $f$ and for $g$ at fixed $n$, so the same mean and the same variance.

With $F=e^{it(T-\mathbb ET)/\sqrt n}-e^{-vqt^2/2}$ the bound of 4.1, which is uniform in $\Phi$, gives item 1 of `WindowNormal`. Item 2 follows from the case $\Phi=1$. $\blacksquare$

## 5. Inventory

| What | Where | How |
|---|---|---|
| Variance and covariance of the count of a long window, the number $v>0$ | `CountClt` | used as it is, for $g$ |
| Defect of a cut, fourth moments, grids, normal limit for blocks | `CountClt` | used as it is, for $g$ |
| Sum over some of the blocks with a factor for the data outside | `NormalOutside`, `NormalLocal` | new proof, 550 lines |
| Sums over the blocks of a part of $[0,1]$ | `NormalGrid` | restated from the case of the whole interval |
| Poisson model to fixed $n$ for sets of probability up to $1-\delta$ | `NormalGrid` | restated. The version in `CountClt` asks for probability at most $\frac12$ |
| Law and counts under an affine map | `NormalZoom` | restated for laws on the line. `CountClt` has them for densities on $[0,1]$ |
| Exchange of the data outside at fixed $n$ | `NormalZoom` | new |
| Assembly with second moments | `NormalTools`, `NormalPieces`, `NormalAssembly` | new |
| `FlatLimit` | `FlatMain` | another file set, see [flat-rayleigh.md](flat-rayleigh.md) |

The transfer to $[0,1]$ is by an affine map with the same $n$, not by conditioning on the number of data in the window as in `window_goal`. This keeps the factor for the data outside.

## 6. What is left: `RestSmall`

Nothing about critical points, zeros, ends, poles, or jumps is proved here. All of it is in `RestSmall`. It contains the following parts.

1. **Windows exhaust $\{f'\ne0\}$.** For $f$ with `Shape`, finitely many compact windows have probability at least $P\{f'\ne0\}-\varepsilon$. This is elementary: `Shape` gives finitely many open intervals on which $f$ is $C^2$ with $f'\ne0$.
2. **Cuts at the ends of the windows.** The count minus the counts of the windows and of the gaps between them has a variance of $o(n)$ at fixed $n$.
3. **The gaps.** The number of bins in the gaps has a variance of at most $\varepsilon n$, although the gaps contain critical points, zeros, poles and infinite ends. This is the hard part.
4. **The flat intervals.** The bins in $\bar J_k$ are, up to an error with second moment $o(n)$, those of the separate problem on $J_k$. This is part B of [flat-rayleigh.md](flat-rayleigh.md).

If $f$ has a window, the plan of [normal-limit.md](normal-limit.md), section 3.4, is to cut at a point of a window, to prove items 2 to 4 in the Poisson model on each side, and to go to fixed $n$ with Lemma 4, since each side has a probability below one. This is not done in Lean. If $f'=0$ almost everywhere, there is no window, and item 4 is needed at fixed $n$ directly.
