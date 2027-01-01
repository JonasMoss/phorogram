# The normal limit in Lean: windows, flat intervals, rest

**Update.** Both missing parts are proved in Lean now ([`Rest.armSmall`](../lean/TameBins/NormalLimitAll.lean), [`flat_compare`](../lean/TameBins/FlatTheorem.lean)), and so is [`normalLimit`](../lean/TameBins/NormalLimitAll.lean) without hypotheses. The status below is that of these files alone.

By an AI agent. Status: `NormalLimit` (in `lean/TameBins/Goals.lean`) is reduced in Lean to **two** statements on single pieces of the line: `ArmSmall`, on one-sided neighbourhoods of the special points and of $\pm\infty$, and `FlatCompare`, on flat intervals. Both are hypotheses of the theorem below, and are not proved in the files of this note. The limit in the windows, the windows themselves (`WindowClose`) and the assembly are proved here, the limit on the flat intervals (`FlatLimit`) is proved in [flat-rayleigh.md](flat-rayleigh.md), part A. This note has not been refereed, but sections 2 to 4 and 6 to 8 are checked by Lean without `sorry` and with the three standard axioms only.

```
theorem TameBins.Rest.normalLimit_of_arms_flat (hA : ArmSmall) (hF : FlatCompare) : NormalLimit  -- RestWindow.lean
```

It has two steps. The first is `RestSmall` $\Rightarrow$ `NormalLimit` (sections 1 to 5), the second `ArmSmall` and `FlatCompare` $\Rightarrow$ `RestSmall` (sections 6 to 8).

```
theorem TameBins.normalLimit_of_rest (hR : RestSmall) : NormalLimit      -- NormalMain.lean
```

## 1. The interface

File `NormalInterface.lean`. $f$ is a density on the line, $P$ its law, $X_1,\dots,X_n$ are iid. All statements are for a fixed size $n$ of the sample.

* A **window** is $[u,w)$ such that $f$ is $C^1$, positive and $f'\ne0$ on a neighbourhood of $[u,w]$ (`IsWindow f u w`).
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

## 6. `RestSmall` from single pieces: the statements

File `RestInterface.lean`. $D$ is the closed interval that carries the histograms. A **best histogram** is a *best core* (`Gap.IsBest`, see [gap-lean.md](gap-lean.md)): a list of knots $(t,k)$, with $k$ the number of observations to the left of the knot, whose end bins may be infinitely long, with the least loss. Its number of bins is the number of its occupied bins. The least and the greatest count are attained by best cores (`Gap.exists_core`).

* $N_s(I)$ (`inside I s`) is the number of occupied bins of $s$ between neighbouring knots that both lie in the interval $I$. An infinite end bin is not counted.
* **`Close f D count I δ n T`**: there is $E\in L^2$ with $\mathbb EE^2\le\delta n$ such that almost surely $|N_s(I)-T|\le E$ for *all* best histograms $s$ whose number of bins is `count`. The sample has fixed size $n$, and $T$ and $E$ may depend on all of it.

**`ArmSmall`.** $f$ satisfies `Shape`. An *arm* is $[z,c]$ or $[c,z]$ for a point $z$, or $[c,\infty)$, or $(-\infty,c]$. Take an end at which $f$ is curved, which means that $f$ is $C^2$, positive, with $f'\ne0$, and convex or concave in a one-sided neighbourhood. For every $\delta>0$ there are $c$ as close to the end as we like such that the arm $U$ satisfies `SmallArm`: there are a set $O$ with $P(O)\le\frac12$ and for each large $n$ a function $Y$ of the data in $O$ with
$$\operatorname{Var}Y\le\delta n\ \text{ in the Poisson model},\qquad N_s(U)\text{ is close to }Y\text{, with error }\delta\text{, for samples of size }n .$$
This is asked for the least and for the greatest count separately.

*Remark.* An earlier form asked that the error $E$ is a function of the data in $O$ too. That is false: with a positive probability, which depends on $n$, all observations outside of $O$ are so close together that one wide bin covers the arm, whatever the data in $O$ are.

**`WindowClose`.** Let $f$ be any density, $a<u<w<b$, and let $f$ be positive, $C^2$, with $f'\ne0$, and convex or concave on $(a,b)$. For every $\delta>0$ and large $n$, $N_s([u,w])$ is close, with error $\delta$, to the count $T_{[u,w)}$ of the problem on $[u,w)$. This holds for the least and for the greatest count. It is proved in section 8.

**`FlatCompare`.** This is Theorem B of [flat-rayleigh.md](flat-rayleigh.md) at fixed $n$, taken as it is. Let $J$ be a maximal flat interval and $M$ the greatest count of the problem on $J$. There is $\Delta$ with $\mathbb E\Delta^2\le\delta n$ such that almost surely for each best histogram $s$

1. $N_s(\bar J)\le M+\Delta$,
2. there is a best histogram $s'\supseteq s$ whose additional knots lie in $J$, with $N_{s'}(\bar J)\ge M-\Delta$,
3. there is a best histogram $s'$ with the same knots as $s$ outside of $\bar J$ and with $N_{s'}(\bar J)\le1$.

**Theorem 5** (`restSmall_of_parts`, `windowClose`, `restSmall_of_arms`). `ArmSmall` and `FlatCompare` imply `RestSmall`.

## 7. Proof of Theorem 5 from `WindowClose`

**The windows exhaust $\{f'\ne0\}$** (`RestGaps.lean`, `RestCuts.lean`). Let $Z$ be the finite set of the special points of `Shape` and of the ends of the maximal flat intervals. $Z$ cuts the line into finitely many gaps. On each gap $f$ is zero, or a positive constant, or curved (`gap_kind`). For each curved gap $(\alpha,\beta)$, $-\infty\le\alpha<\beta\le\infty$, choose $\alpha<c<d<\beta$. This gives two arms and a window $[c,d)$. By `ArmSmall` $c$ and $d$ can be chosen such that both arms satisfy `SmallArm` with a given $\delta$, and they can be so close to the ends that both arms have probability at most $\eta$, since $P$ has no atoms (`arm_small`). Up to finitely many points $\{f'\ne0\}$ is contained in the curved gaps. With $G$ curved gaps
$$\sum_g P[c_g,d_g)\ \ge\ P\{f'\ne0\}-2G\eta$$
(`Cuts.mass`), which is at least $P\{f'\ne0\}-\varepsilon$ for $\eta=\varepsilon/(2G+2)$. The windows are disjoint.

**Counting** (`RestInside.lean`, `Cuts.count`). The *pieces* $I_i$ are the arms, the windows $[c_g,d_g]$ and the closed flat intervals. Any two have at most one point in common. Let $Z'$ be $Z$ with all $c_g$, $d_g$. Almost surely no observation lies in $Z$ or where $f=0$. Then for every best histogram
$$\Bigl|\text{number of bins}-\sum_iN_s(I_i)\Bigr|\le|Z'|+2 .$$
Indeed a bin between neighbouring knots lies in at most one piece. An occupied bin without a point of $Z'$ inside lies in one gap, or in a part of it, and contains an observation. So $f$ is not zero there, and the bin lies in a piece. The bins with a point of $Z'$ inside are at most $|Z'|$ many, and there are at most two infinite end bins.

**One number for each arm** (`close_of_arm`). Let $Y$ be the statistic of `SmallArm` and $m$ its mean in the Poisson model. By Lemma 4 for $(Y-m)^2$ and $P(O)\le\frac12$, we have $\mathbb E(Y-m)^2\le C\delta n$ at fixed $n$. So $N_s(U)$ is close to the *number* $m$, with error $(2C+2)\delta$, and $C$ is absolute.

**The sum** (`var_of_close`). Take a best histogram whose number of bins is `count`. For all pieces, $N_s(I_i)=T_i+O(E_i)$ with $\mathbb EE_i^2\le\delta n$, where $T_i$ is a number for an arm, $T_{[c_g,d_g)}$ for a window, and $T_{J_k}$ for a flat interval (see below). Let $R$ be the count minus the sum of the $T_{[c_g,d_g)}$ and of the $T_{J_k}$, and $b$ the sum of the numbers for the arms. Then $|R-b|\le B+\sum_iE_i$ with $B=|Z'|+2$, and with $h$ pieces
$$\operatorname{Var}R\le\mathbb E(R-b)^2\le(h+1)(B^2+h\delta n).$$
$h$ depends on $f$ only. So $\delta$ can be chosen at the beginning such that the right side is at most $\varepsilon n$ for large $n$. No independence of the pieces is needed: the errors are added in $L^2$. $\blacksquare$

*If there is no window* (step densities) nothing changes. The passage from the Poisson model to fixed $n$ is made for each arm alone, and `FlatCompare` is for fixed $n$.

**Flat intervals** (`flatClose_of_compare`, `RestFlat.lean`). The number of bins is $N_s(\text{left of }\bar J)+N_s(\bar J)+N_s(\text{right of }\bar J)$ up to 6 (`three_parts`), and the first and the last term depend on the knots outside of $\bar J$ only.

* *Greatest count.* Let $s$ have the greatest count, and take $s'$ from item 2. $s'$ has at most as many bins as $s$, and the same knots outside of $\bar J$. So $N_s(\bar J)\ge N_{s'}(\bar J)-6\ge M-\Delta-6$. With item 1, $|N_s(\bar J)-M|\le\Delta+6$, and $T_J=M$.
* *Least count.* Let $s$ have the least count, and take $s'$ from item 3. $s'$ has at least as many bins as $s$. So $N_s(\bar J)\le1+6$. And $0\le T_J\le1$ (`IsFlat.least`). So the difference is at most 7.

## 8. Proof of `WindowClose`

Files `RestSeg.lean`, `RestTight.lean`, `RestShort.lean`, `RestWindow.lean`. Quoted from [gap-lean.md](gap-lean.md): `agree`, and what follows from it, `cut_shared` (step 2). From `CountClt` and `Rigid`: `exists_row` and `envelope` (steps 3 and 4).

For two knots $p,q$ let a *best part* from $p$ to $q$ be a list of knots from $p$ to $q$ in $D$ with the least loss among all such lists. A *left knot at $t$* is the knot at $t$ with the number of observations in $(-\infty,t)$.

**Step 1. The count between two knots** (`part_count`, `least_part`, `greatest_part`). *Let $f$ be continuous on $[a',b']\subseteq D$ and let the observations be different. The limiting counts of the problem on $[a',b')$ are exactly the numbers of occupied bins of the best parts between the left knots at $a'$ and $b'$. So if a best histogram $s$ with the least count has these two knots, then $|N_s([a',b'])-T_{[a',b')}|\le2$, and the same holds for the greatest count.*

*Proof.* In `CountClt` the limiting counts are the numbers of occupied bins of the marked minimizers (`mem_winCounts`). A mark at a knot says that the observation at the knot belongs to the bin on its left. A best part gives a marked minimizer (`Gap.segMin`). Conversely give the knots of a marked minimizer the numbers of observations that the marks say. These increase from knot to knot, and the cost of the partition is $n$ times the loss of the list plus a constant. A competing list is a marked partition as well, and no marked partition is better than the minimizer. So the list is a best part.

Now let $s$ have the least count. Its part between the two knots is a best part, so $N_s([a',b'])\ge T_{[a',b')}$. Take a best part with $T_{[a',b')}$ occupied bins and put it into $s$ instead. The result is a best histogram, so it has at least as many bins as $s$. Outside of $[a',b']$ nothing changes. So $N_s([a',b'])\le T_{[a',b')}+2$, where 2 is a generous allowance for the end bins. For the greatest count all inequalities are reversed. $\square$

**Step 2. Cuts are knots of best histograms** (`cut_near`). A point $\tau\in(p_0,q_0)$ is a *cut* for $[p_0,q_0]$ in $[l,r]$ if for all $a'\in[l,p_0]$ and $b'\in[q_0,r]$ every best part between the left knots at $a'$ and $b'$ contains the left knot at $\tau$. For $\varepsilon>0$ the sample is *tight* if for every interval the relative frequency and the probability differ by at most $\varepsilon$.

*Let $x\in(a,b)$. There are $\delta,\varepsilon>0$ such that for almost every tight sample every cut for $[x-\frac\delta4,x+\frac\delta4]$ in $[x-\delta,x+\delta]$ is a knot of all best histograms, as a left knot.*

*Proof.* `cut_shared` says: there is an absolute $c>0$ such that this is true if on $[x-\delta,x+\delta]$ the values of $f$ differ by a factor of at most $1\pm c$, if between any knot in $[x-\delta,x-\frac\delta4)$ and any knot in $(x+\frac\delta4,x+\delta]$ there are at least $\frac34$ of the expected number of observations, and if the best histogram has a knot in each of these two intervals. The first is a choice of $\delta$. The second holds if $\varepsilon\le\frac14P[x-\frac\delta4,x+\frac\delta4]$.

For the third let $u'<m'<w'$ be equidistant points in one of the two intervals, and $r>0$ such that $r\le m'-u'$ and $[u'-r,w'+r]$ is still in the interval. Suppose a best histogram has no knot in $[u'-r,w'+r]$. Insert the left knots at $u',m',w'$. The loss of a bin on $[l_1,l_2]$ is
$$\frac{e^2}{l_2-l_1}-\frac{(\int_{l_1}^{l_2}f)^2}{l_2-l_1},\qquad e=\text{relative frequency}-\text{probability}.$$
All new bins have a length of at least $r$. So the errors $e$ raise the loss by at most $4\varepsilon^2/r$. By the convexity of $(y,h)\mapsto y^2/h$ the new knots at $u'$ and $w'$ do not raise the second part, and the knot at $m'$ lowers it by
$$\gamma=\frac{(\int_{u'}^{m'}f)^2}{m'-u'}+\frac{(\int_{m'}^{w'}f)^2}{w'-m'}-\frac{(\int_{u'}^{w'}f)^2}{w'-u'}>0,$$
since $f$ is strictly monotone. If the old bin is infinite its loss is 0, and the same estimate holds. For $4\varepsilon^2/r<\gamma$ this is a contradiction (`knot_wide`). $\square$

A sample is tight off an event of probability $Ce^{-c'n}$ (`tight_likely`), by the uniform bound for the empirical distribution function.

*Remark.* `Gap.shared_likely` says that there are shared knots with probability tending to one. This is not enough here. On the bad event the difference of the counts can only be bounded by $n$, so the bad event needs a probability of $o(1/n)$. The proof of `shared_likely` controls the errors of all short intervals next to a fixed point, and this fails with a probability of the order $1/n$. Here all intervals have a length of at least $r$.

**Step 3. Cuts in short intervals** (`row_cuts`). *Let $[l,r]\subset(a,b)$ be compact. There are $b_0,C,c$ such that for large $n$ and all $l\le p_0<q_0\le r$ with $n^{1/3}(q_0-p_0)\ge b_0$ there is a cut for $[p_0,q_0]$ in $[l,r]$ at which the limiting counts are additive, off an event of probability at most*
$$C\sqrt n\,\exp\bigl(-c\sqrt{n^{1/3}(q_0-p_0)}\bigr).$$
*Proof.* As for `Gap.cuts_likely`, with the dependence on the length kept. Section 4.2 takes $[l,r)$ to the first half of a density $g$ on $[0,1]$. In the Poisson model `exists_row` gives a cut for $g$ off an event of probability $Ce^{-c\sqrt{\cdot}}$. The factor $\sqrt n$ is the price of the passage to fixed $n$ for any event. A cut for $g$ is a cut for $f$. Additivity means that $T_{[a',b')}=T_{[a',\tau)}+T_{[\tau,b')}$ for $l\le a'\le p_0$, $q_0\le b'\le r$, for both counts, because all minimizers on $[a',b')$ have the knot $\tau$. $\square$

**Step 4. Counts of short intervals** (`short_count`). *There are $b_1,M$ such that for large $n$ and all $l\le x<z\le r$ with $n^{1/3}(z-x)\ge b_1$ the greatest count $\hat T_{[x,z)}$ of the problem on $[x,z)$ satisfies $\mathbb E\hat T_{[x,z)}^2\le M\,(n^{2/3}(z-x))^2$ at fixed $n$.*

*Proof.* For $g$ and the Poisson model this is `envelope`. By 4.2 the law of the count is the same for $f$. Lemma 4 for $\hat T^2$ gives fixed $n$, since $P[l,r)<1$. $\square$

**Step 5. The comparison.** Let $l=\frac{a+u}2$, $r=\frac{w+b}2$ and $\ell=n^{-1/4}$. Take $n$ so large that $\ell$ is small against the numbers $\delta$ of step 2 for $x=u$ and $x=w$, and against $u-l$, $r-w$, $w-u$. By step 3 there are cuts
$$\tau_0\in(u-2\ell,u-\ell),\quad\tau_1\in(u+\ell,u+2\ell),\quad\tau_2\in(w-2\ell,w-\ell),\quad\tau_3\in(w+\ell,w+2\ell).$$
Let $B$ be a measurable event that contains all samples that are not tight or do not have these cuts. $n^{1/3}\ell=n^{1/12}$, so
$$P(B)\le C_1e^{-c_1n}+4C\sqrt n\,e^{-cn^{1/24}} .$$
Outside of $B$ the four cuts are knots of every best histogram $s$, by step 2. (A cut for $[p_0,q_0]$ in $[l,r]$ is also one for a larger $[p_0,q_0]$ in a smaller $[l,r]$.) Let $s$ have the least count, $T$ the least count of a problem, and $\hat T$ the greatest. By step 1
$$|N_s([\tau_1,\tau_2])-T_{[\tau_1,\tau_2)}|\le2,\qquad N_s([\tau_0,\tau_1])\le\hat T_{[\tau_0,\tau_1)},\qquad N_s([\tau_2,\tau_3])\le\hat T_{[\tau_2,\tau_3)} .$$
Since $N_s([\tau_1,\tau_2])\le N_s([u,w])\le N_s([\tau_0,\tau_3])=N_s([\tau_0,\tau_1])+N_s([\tau_1,\tau_2])+N_s([\tau_2,\tau_3])$ and $T_{[u,w)}=T_{[u,\tau_1)}+T_{[\tau_1,\tau_2)}+T_{[\tau_2,w)}$,
$$|N_s([u,w])-T_{[u,w)}|\le2+\hat T_{[\tau_0,\tau_1)}+\hat T_{[\tau_2,\tau_3)}+\hat T_{[u,\tau_1)}+\hat T_{[\tau_2,w)} .$$
By additivity at the cuts the four terms are at most $\hat T$ of the intervals $[u-3\ell,u+3\ell)$, $[w-3\ell,w+3\ell)$, $[u,u+3\ell)$ and $[w-3\ell,w)$, which are not random. By step 4 each has a second moment of at most $36M(n^{2/3}\ell)^2=36Mn^{5/6}$. On $B$ the difference is at most $n$. So the error $E$ has
$$\mathbb EE^2\le6\bigl(4+144Mn^{5/6}+n^2P(B)\bigr)=o(n).$$
The proof for the greatest count is the same. $\blacksquare$

## 9. Inventory of sections 6 to 8, and what is open

| File | Content | Lines |
|---|---|---:|
| `RestInterface` | the statements of section 6 | 130 |
| `RestInside` | the number of bins in pieces of the line | 170 |
| `RestGaps`, `RestCuts` | gaps, arms, windows, mass, counting | 530 |
| `RestFixed` | one number for each arm, the sum of the errors | 110 |
| `RestFlat` | flat intervals from `FlatCompare` | 175 |
| `RestMain` | `restSmall_of_parts` | 215 |
| `RestSeg` | step 1 | 240 |
| `RestTight` | step 2 | 210 |
| `RestShort` | steps 3 and 4 | 245 |
| `RestWindow` | step 5, `windowClose`, `normalLimit_of_arms_flat` | 400 |

**Open in these files.**

1. **`ArmSmall`.** Everything about critical points, zeros, jumps, poles and infinite ends is in this statement. Proofs on paper are in [tame-variance-soft.md](tame-variance-soft.md) and [tame-cuts.md](tame-cuts.md). Its division into parts for Lean is in `ZoneInterface.lean` (`armSmall_of_parts`).
2. **`FlatCompare`.** This is part B of [flat-rayleigh.md](flat-rayleigh.md).

**A limit of the statement.** `WindowClose` asks that $f$ is convex or concave near the window, because `agree` does. `IsWindow` alone does not give this: with $f\in C^2$ and $f'\ne0$ the sign of $f''$ may change infinitely often. In `Shape` all pieces are convex or concave, so nothing is lost for `NormalLimit`.
