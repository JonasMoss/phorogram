# The sharp compact oracle risk in Lean

**Verified in Lean:** `sharp_oracle_risk` in [SharpRisk](../lean/SharpRisk/Main.lean), with the three standard axioms and no hypothesis besides $f\in H^1[0,1]$ being a density. This note gives the proof, which avoids Brownian motion and Donsker's theorem. Section 2 is the full argument, and the Lean files follow it lemma by lemma. Sections 3 and 4 are the design as it was before the formalization. No error was found in section 2.

**Theorem.** There is $C>0$ such that for every density $f\in H^1[0,1]$
$$
n^{2/3}\,\mathbb E\inf_H\|H-f\|_2^2\longrightarrow C\int_0^1(f|f'|)^{2/3}\,dx .
$$
The infimum is over histograms on all finite partitions of $[0,1]$ with real knots and empirical bin masses. Zeros and flat pieces of $f$ are allowed, and so is the uniform density.

## 1. The route

1. **Blocks.** Cut $[0,1]$ into $N=\lceil n^{1/3}/T\rceil$ equal blocks and each block into $m=Tk$ equal cells. The integers $T$ (block length) and $k$ (cells per unit of length $n^{-1/3}$) stay fixed while $n\to\infty$. Let $V_J$ be the least scaled loss on block $J$ among partitions with knots at both block ends and all knots on the cell mesh.
2. **One limit theorem.** For fixed $T,k$ only $m$ counts matter in a block. A central limit theorem for $m$ multinomial counts gives the limit of $\frac1N\sum_J\mathbb EV_J$. It is $\int_0^1M_{T,k}(|f'|,f)$, where $M_{T,k}(a,b)$ is the expected least cost over grid partitions with independent Gaussian increments.
3. **Upper bound.** Mesh partitions are partitions, so $n\cdot$oracle $\le\sum_JV_J$ for every sample.
4. **Lower bound.** For every sample and **every** partition with real knots, $\sum_JV_J\le(1+3\varepsilon)\,n\cdot$loss $+$ errors. The errors do not depend on the partition. After multiplication by $n^{-1/3}$ their expectations are small once $n\to\infty$, then $k\to\infty$, then $T\to\infty$. This single inequality handles rounding, short bins and bins across block boundaries.
5. **The constant.** Put $C=\inf_{m,\delta}A(m,\delta)/(m\delta)$, where $A(m,\delta)$ is the normalized Gaussian risk on $m$ cells of width $\delta$. Then the limit in step 2 is at least $CT\int(f|f'|)^{2/3}$ for **every** $T,k$, by scaling and the definition of an infimum. That is all the lower bound needs. The upper bound needs one choice of $T,k$ close to the infimum.

**Why this route.**

* *The rounding problem is one-sided.* Rounding is needed in the lower bound only. Bins shorter than a small multiple $\eta$ of the unit are first merged with a neighbour. Merging never raises the variance part, by Cauchy–Schwarz, and it raises the bias by a controlled amount. After that every bin is long compared with a cell, so moving its ends is cheap.
* *The maximal inequality exists.* The rounding error is a maximum of count errors inside cells. The repository already proves such a bound for a fixed sample size, in [WindowMax](../lean/Count/WindowMax.lean). The proof there gives fourth moments after changing two numbers. I compiled this version.
* *No Poissonization.* The central limit theorem is applied directly to multinomial counts, and expectations of block costs add without independence.
* *No existence proof for the constant.* No superadditive free problem, no limit $D(T)/T$ and no Brownian scaling limit is used.
* *Only differentiability of $f$ at almost every point is used for the local limit.* Differentiability of $\int_0^xf'^2$ at almost every point gives the domination.

**Rejected.**

* *Brownian motion with a functional limit theorem.* Mathlib has `IsBrownianReal` and finite-dimensional tools, but no Donsker theorem and no Skorokhod representation (a search for both names finds nothing).
* *Separate free and pinned local problems with a common limit*, as in the paper. Correct, but it needs superadditivity, a repair on Brownian paths and a second limit theorem.
* *Coupling two sample sizes or two densities* so that the Gaussian functional is never named. One still needs the comparison of all partitions with mesh partitions, and the coupling of the counts costs more than one characteristic function.
* *Poissonization of the blocks.* Independence of blocks is never used, so the transfer back to fixed $n$ would be pure overhead.
* *Fine meshes that depend on $n$.* The central limit theorem then needs a growing number of increments.
* *Rounding knots without merging.* A bin of length $\ll$ one cell can be rounded to a full cell and then carries a charge of order one. Merging first removes this.

## 2. The proof

### Notation

$g=f'$ almost everywhere, $\gamma=\int_0^1g^2$, $S=2+\gamma$. Then $\sup f\le S$ (`Dens.sup_le` in [UnitStat](../lean/LineUpper/UnitStat.lean)). $f$ is extended by constants and $g$ by zero, as in `H1Density.dens`. $F$ is the distribution function (`prim f`) and $P(l,r)=F(r)-F(l)$. For a sample $X$ of size $n$ let
$$
E(l,r)=P_n[l,r)-P(l,r)\ (\texttt{massErr}),\qquad
B(l,r)=\min_c\int_l^r(f-c)^2 .
$$
The minimum is at the mean of $f$. By `loss_centered`, with $c$ the mean, the loss of one bin is exactly
$$
\int_l^r(h-f)^2=B(l,r)+\frac{E(l,r)^2}{r-l}\qquad(h=P_n[l,r)/(r-l)). \tag{2.1}
$$
For integers $T,k\ge1$ and $n\ge1$ put
$$
N=\lceil n^{1/3}/T\rceil,\quad m=Tk,\quad H=\tfrac1N,\quad U=\tfrac1{NT},\quad D=\tfrac1{NTk}.
$$
These are the numbers of blocks and of cells per block, the block length, the unit and the cell width. So $H=TU$, $U=kD$ and
$$
U\le n^{-1/3},\qquad Nn^{-1/3}\to\tfrac1T,\qquad nU^3\to1,\qquad nD\to\infty. \tag{2.2}
$$
Block $J$ is $Q=[z,e)$ with $z=J/N$, $e=z+H$ and nodes $z_i=z+iD$, $0\le i\le m$. Its cost matrix and optimum are
$$
c_J(i,j)=n\,B(z_i,z_j)+\frac{nE(z_i,z_j)^2}{(j-i)D},\qquad V_J=\mathrm{opt}(c_J,m).
$$

### Part A. Chains and the Gaussian constant

For $c:\mathbb N^2\to\mathbb R$ let $\mathrm{opt}(c,0)=0$ and $\mathrm{opt}(c,j)=\min_{i<j}\{\mathrm{opt}(c,i)+c(i,j)\}$ for $j\ge1$. This is the least cost of a chain $0=i_0<\dots<i_r=j$.

**Lemma 1 (chains).** For all $c,c'$ and $m,m'$, $q\ge1$:

* (a) $\mathrm{opt}(c,j)\le\mathrm{opt}(c,i)+c(i,j)$ for $i<j$, with equality for some $i<j$ if $j\ge1$.
* (b) If $c\le c'$ on $i<j\le m$, then $\mathrm{opt}(c,m)\le\mathrm{opt}(c',m)$. If $c\ge0$, then $\mathrm{opt}\ge0$. For $r\ge0$, $\mathrm{opt}(rc,m)=r\,\mathrm{opt}(c,m)$.
* (c) $\mathrm{opt}(c,m+m')\le\mathrm{opt}(c,m)+\mathrm{opt}(c(m+\cdot,m+\cdot),m')$.
* (d) $\mathrm{opt}(c,qm)\le\mathrm{opt}(c(q\cdot,q\cdot),m)$.
* (e) $|\mathrm{opt}(c,m)-\mathrm{opt}(c',m)|\le\sum_{i,j\le m}|c(i,j)-c'(i,j)|$.

*Proof.* (a) is the definition. For (b), (c), (d) use strong induction on the last index. Take the optimal last step $i$ on the right side, apply (a) on the left side with the matching step, and use the induction hypothesis at $i$. (Homogeneity: induction with $\min(rx_i)=r\min x_i$.) For (e) let $s$ be the sum on the right. I claim $\mathrm{opt}(c,j)\le\mathrm{opt}(c',j)+\sum_{i,l\le j}|c-c'|(i,l)$ for $j\le m$. With the optimal last step $i<j$ for $c'$, $\mathrm{opt}(c,j)\le\mathrm{opt}(c,i)+c(i,j)$, and the pair $(i,j)$ is not in the sum up to $i$. Exchange $c$ and $c'$. $\square$

*Lean.* (a), (c), (d), monotonicity and positivity are proved in the block in section 4. Homogeneity and (e) are left. Continuity and measurability in parameters follow from (e).

**The Gaussian model.** Let $g_0,g_1,\dots$ be independent $N(0,1)$ and
$$
c_{a,b,\delta}(i,j)=\frac{a^2((j-i)\delta)^3}{12}+\frac{b\,(\sum_{i\le l<j}g_l)^2}{j-i},\qquad
M(a,b,\delta,m)=\mathbb E\,\mathrm{opt}(c_{a,b,\delta},m),\qquad A(m,\delta)=M(1,1,\delta,m).
$$
$$
C=\inf\Bigl\{\frac{A(m,\delta)}{m\delta}:m\ge1,\ \delta>0\Bigr\}.
$$
$C$ is a number in $[0,\infty)$ that mentions no density. Costs are nonnegative for $b\ge0$, $\delta\ge0$, and one step gives $\mathrm{opt}\le a^2(m\delta)^3/12+b(\sum_{l<m}g_l)^2/m$, which is integrable. So
$$
M(a,b,\delta,m)\le\frac{a^2(m\delta)^3}{12}+b\qquad(m\ge1). \tag{2.3}
$$

**Lemma 2.** Let $a,b,\delta\ge0$.

* (a) $M(a,b,\delta,m+m')\le M(a,b,\delta,m)+M(a,b,\delta,m')$.
* (b) $A(qm,\delta)\le A(m,q\delta)$ for $q\ge1$.
* (c) $A(m,r\delta)\le r^3A(m,\delta)$ for $r\ge1$.
* (d) $M(a,b,\frac1k,Tk)\le T(\frac{a^2}{12}+b)$ for $T,k\ge1$.

*Proof.* (a) Lemma 1(c). The shifted sequence $(g_{m+l})_l$ has the law of $(g_l)$. (b) By Lemma 1(d) $\mathrm{opt}(c_{1,1,\delta},qm)\le\mathrm{opt}(c',m)$ with
$$
c'(i,j)=\frac{((j-i)q\delta)^3}{12}+\frac{(\sum_{qi\le l<qj}g_l)^2}{q(j-i)}
=\frac{((j-i)q\delta)^3}{12}+\frac{(\sum_{i\le p<j}\tilde g_p)^2}{j-i},\qquad\tilde g_p=\frac1{\sqrt q}\sum_{r<q}g_{qp+r}.
$$
The $\tilde g_p$ are again independent $N(0,1)$. (c) The cost with $r\delta$ is at most $r^3$ times the cost with $\delta$. Use Lemma 1(b). (d) Iterate (a) over $T$ groups of $k$ cells and use (2.3) with $m\delta=1$. $\square$

*Lean.* Use `Measure.infinitePi fun _ => gaussianReal 0 1` on `ℕ → ℝ` (`Mathlib/Probability/ProductMeasure.lean`). The shift is `Measure.map_infinitePi_infinitePi_of_inj` (`Mathlib/Probability/Independence/InfinitePi.lean`). For $\tilde g$ use the same lemma with the injection $(p,r)\mapsto qp+r$ from `ℕ × Fin q`, then `Measure.infinitePi_map_curry` and `Measure.infinitePi_map_pi`. The law of one $\tilde g_p$ follows from `gaussianReal_add_gaussianReal_of_indepFun` by induction, or from `charFun_pi` and `charFun_gaussianReal`.

**Lemma 3 (one infimum is enough).** For every $\varepsilon>0$ there are $\delta_0,L>0$ such that $A(m,\delta)\le(C+\varepsilon)m\delta$ whenever $0<\delta\le\delta_0$ and $m\delta\ge L$.

*Proof.* Let $0<\varepsilon'\le1$. Choose $m_*\ge1$, $\delta_*>0$ with $A(m_*,\delta_*)\le(C+\varepsilon')m_*\delta_*$, and $\delta_0=\varepsilon'\delta_*$. For $\delta\le\delta_0$ let $q=\lceil\delta_*/\delta\rceil$, so $\delta_*\le q\delta\le(1+\varepsilon')\delta_*$. By Lemma 2(b,c)
$$
A(qm_*,\delta)\le A(m_*,q\delta)\le(1+\varepsilon')^3A(m_*,\delta_*)\le(1+\varepsilon')^3(C+\varepsilon')m_*\delta_* .
$$
Write $m=u\,qm_*+r$ with $0\le r<qm_*$. By Lemma 2(a) and (2.3)
$$
A(m,\delta)\le u\,A(qm_*,\delta)+\rho,\qquad\rho=\tfrac1{12}(2m_*\delta_*)^3+1 .
$$
Here $A(0,\delta)=0$ if $r=0$, and $r\delta\le qm_*\delta\le2m_*\delta_*$. Since $u\,m_*\delta_*\le u\,m_*q\delta\le m\delta$,
$$
A(m,\delta)\le(1+\varepsilon')^3(C+\varepsilon')m\delta+\rho .
$$
Choose $\varepsilon'$ with $(1+\varepsilon')^3(C+\varepsilon')\le C+\varepsilon/2$ and $L=2\rho/\varepsilon$. $\square$

**Lemma 4 (scaling, zero slope, zero density).** Let $a,b\ge0$.

* (a) $M(a,b,\delta,m)\ge C\,(ab)^{2/3}\,m\delta$ for all $m\ge1$, $\delta>0$.
* (b) $\frac1qM(a,b,\frac1q,q^2)\to C\,(ab)^{2/3}$ as $q\to\infty$ in $\mathbb N$.

*Proof.* If $a,b>0$ let $\ell=(b/a^2)^{1/3}$. Then $a^2(u\delta)^3=b(u\delta/\ell)^3$, so $c_{a,b,\delta}=b\,c_{1,1,\delta/\ell}$ and $M(a,b,\delta,m)=b\,A(m,\delta/\ell)$. By definition this is at least $bC\,m\delta/\ell$, and $b/\ell=(ab)^{2/3}$. Now (b) follows from Lemma 3 with $\delta=1/(q\ell)\to0$ and $m\delta=q/\ell\to\infty$.
If $ab=0$ the right sides vanish and (a) is trivial. For (b) with $a=0$, one step gives $M\le b$. With $b=0$, single cells give $M\le q^2a^2q^{-3}/12$. Both are $o(q)$. $\square$

### Part B. Window maxima and the block comparison

**Lemma 5 (window maxima).** There is a universal $M_0\ge1$ such that for all $f$, all $n\ge2$ and $0\le p\le q\le1$ with $P(p,q)\le\frac12$ some measurable $K\ge0$ satisfies $\mathbb EK\le M_0(nP(p,q)+1)^2$ and, almost surely,
$$
(nE(l,r))^4\le K\qquad\text{for all }p\le l\le r\le q .
$$

*Proof.* Let $b=\max(P(p,q),1/n)\le\frac12$, $a=\min(F(p),1-b)\ge0$, $\varepsilon=(nb)^{-1/2}\le1$. Then $[F(p),F(q)]\subset[a,a+b]\subset[0,1]$.

*The maximal inequality.* [`fixed_sample_max`](../lean/Count/WindowMax.lean) bounds the square of `preState` on this window by a variable with expectation at most a constant. Its proof uses the event $|{\tt preState}|\le8(j+1)$ at a random level $j$ with an exponential tail and the envelope $64(j+1)^{12}$. Since $(8(j+1))^4\le4096(j+1)^{12}$, the same proof with the envelope $4096(j+1)^{12}$ bounds the **fourth** power. The transfer to the fixed sample is unchanged. Both `max_envelope` and `fixed_sample_max` compile with 4096 for 64 and exponent 4 for 2 in the last claim, with the three standard axioms only. (In the first line of the `calc`, rewrite $x^4$ as $(x^2)^2$ before `sq_abs`.)

*Translation.* For $y\in[p,q]$ let $s(y)=\#\{i:a<F(X_i)<F(y)\}-n(F(y)-a)$. After the change of variables `recode`, $\varepsilon\,s(y)$ is `preState` at $(F(y)-a)/b$. So almost surely $s(y)^4\le K_0\varepsilon^{-4}=K_0(nb)^2$ for all $y\in[p,q]$, with $\mathbb EK_0\le M'$. Almost surely $f(X_i)>0$, so $X_i<y$ if and only if $F(X_i)<F(y)$ (`Dens.lt_iff'`), and no $F(X_i)$ equals $a$. Hence $nE(l,r)=s(r)-s(l)$ and $(nE(l,r))^4\le16K_0(nb)^2$. Finally $nb\le nP(p,q)+1$. $\square$

*Lean.* `half_state` and `sup_stat` in [LineUpper/Sup](../lean/LineUpper/Sup.lean) do this translation for the two halves of $[0,1]$. Generalize the first to a window $[a,a+b]$.

**Lemma 6 (three facts about squares).** Let $l<r$.

* (a) *(split)* If $h$ is constant on $[p,q]\subset[l,r]$, $p\le q$, then
$$
\int_l^r(h-f)^2\ \ge\ \frac1{r-l}\Bigl(\int_l^r(h-f)\Bigr)^2+B(p,q).
$$
* (b) *(knots)* If $h$ is the histogram of a partition of $[0,1]$ and $l,r$ are knots, then $\int_l^r(h-f)=E(l,r)$.
* (c) *(trimming)* If $l\le p\le r$ and $p-l\le\rho$, then $B(l,r)\le B(p,r)+\rho\,(r-l)\int_l^rg^2$, with $B(r,r)=0$.

*Proof.* (a) With $u=h-f$ and mean $\bar u$ on $[l,r]$, $\int u^2=(r-l)\bar u^2+\int(u-\bar u)^2$. The last integral is at least the one over $[p,q]$, where $u-\bar u=(\text{const})-f$. (b) At a knot the integral of the histogram equals the empirical distribution function of strictly earlier observations. (c) Let $c$ be the mean of $f$ on $[p,r]$, or $f(r)$ if $p=r$. Then $B(l,r)\le\int_p^r(f-c)^2+\int_l^p(f-c)^2$. On $[l,r]$ $|f-c|^2\le(r-l)\int_l^rg^2$ by Cauchy–Schwarz, since $c$ is a value of $f$ on $[p,r]$. $\square$

*Lean.* (b) is `PartitionOn.at_knot` with `sampleMass_eq`. (c) needs `integral_cauchy` and the mean value property of a continuous function. All are in the repository or mathlib.

**Lemma 7 (block comparison).** Let $T\ge5$, $0<\varepsilon\le\frac13$, $0<\eta\le1$ and $\varepsilon\eta k\ge1$. Fix a sample with all $X_i\ge0$ and a block $Q=[z,e)$. Let $\omega\ge0$ and $R$ satisfy

* $\dfrac{(nE(z_i,y))^2}{nU}\le\omega$ for every cell $i$ and all $y\in[z_i,z_{i+1}]$,
* $\dfrac{nE(z_i,z_j)^2}{(j-i)D}\le\dfrac R4$ whenever $j\ge i+k$ and $i$ or $j$ is one of $0,k,m-k,m$.

Then for **every** finite partition of $[0,1]$ with real knots, and its histogram $h$,
$$
V_J\le(1+3\varepsilon)\,n\!\int_Q(h-f)^2+\frac{8T}{\varepsilon\eta^2}\,\omega+R+2\eta\,nUH\!\int_Qg^2+9nU^2\!\int_{[z,z+3U]\cup[e-3U,e]}g^2 .
$$

*Proof.* A knot means a knot of the given partition. If $[x,y]$ contains no knot, or only $y$, then $h$ is constant on $[x,y)$. For $t\in Q$ let $\lfloor t\rfloor$ be the largest node $\le t$. Let $\mathcal K$ be the finite set of knots in $[z+U,\,e-U]$. Both ends of this interval are nodes. By Lemma 1(a), costs along any chain of nodes from $z$ to $e$ bound $V_J$. I build such a chain.

*Interior steps.* Let $s<t$ be in $\mathcal K$, where $t$ is the **smallest** knot of $\mathcal K$ with $t\ge s+\eta U$. Since $D\le\varepsilon\eta U<\eta U$, $\lfloor s\rfloor<\lfloor t\rfloor$. I claim
$$
c(\lfloor s\rfloor,\lfloor t\rfloor)\le(1+3\varepsilon)\,n\!\int_s^t(h-f)^2+\frac{8\omega}{\varepsilon\eta}+2\eta\,nUH\int_{\lfloor s\rfloor}^{\lfloor t\rfloor}g^2. \tag{2.4}
$$
*Bias.* Let $p=\min(s+\eta U,\lfloor t\rfloor)$. Then $p-\lfloor s\rfloor\le\eta U+D\le2\eta U$. By Lemma 6(c) $B(\lfloor s\rfloor,\lfloor t\rfloor)\le B(p,\lfloor t\rfloor)+2\eta UH\int_{\lfloor s\rfloor}^{\lfloor t\rfloor}g^2$. The function $h$ is constant on $[p,\lfloor t\rfloor)$, because there is no knot in $[s+\eta U,t)$. (If $p=\lfloor t\rfloor$ the term $B$ is zero.)
*Charge.* Write $w(x,y)=nE(x,y)/\sqrt{nU}$ and measure lengths in units $U$: $v=(t-s)/U\ge\eta$ and $v'=(\lfloor t\rfloor-\lfloor s\rfloor)/U\ge v-\frac1k\ge(1-\varepsilon)v$, since $\frac1k\le\varepsilon\eta\le\varepsilon v$. The charge is $w(\lfloor s\rfloor,\lfloor t\rfloor)^2/v'$, and $|w(\lfloor s\rfloor,\lfloor t\rfloor)|\le|w(s,t)|+2\sqrt\omega$. So it is at most
$$
\frac{(1+\varepsilon)w(s,t)^2+(1+\frac1\varepsilon)4\omega}{(1-\varepsilon)v}\le(1+3\varepsilon)\frac{w(s,t)^2}{v}+\frac{8\omega}{\varepsilon\eta}.
$$
Here I used $\frac{1+\varepsilon}{1-\varepsilon}\le1+3\varepsilon$ and $\frac{4(1+1/\varepsilon)}{1-\varepsilon}\le\frac8\varepsilon$ for $\varepsilon\le\frac13$.
*Together.* $w(s,t)^2/v=nE(s,t)^2/(t-s)$. By Lemma 6(a,b), applied on $[s,t]$ with the piece $[p,\lfloor t\rfloor]$ (note $p\ge s$, as $\lfloor t\rfloor>t-D\ge s$), $n B(p,\lfloor t\rfloor)+nE(s,t)^2/(t-s)\le n\int_s^t(h-f)^2$. This proves (2.4).

*The left end.* Let $\mathcal K\ne\emptyset$ and $t_0=\min\mathcal K$.
If $t_0<z+2U$, take the step $z\to\lfloor t_0\rfloor$. Its length is in $[U,2U]$. Its bias is at most $n(2U)^2\int_z^{z+2U}g^2$, and its charge at most $R/4$ (base $z$).
If $t_0\ge z+2U$, take $z\to z+U\to\lfloor t_0\rfloor$. The first step has bias at most $nU^2\int_z^{z+U}g^2$ and charge at most $R/4$ (base $z$). For the second, $h$ is constant on $[z+U,t_0)$, so its bias is at most $n\int_{z+U}^{t_0}(h-f)^2$. Its length is at least $U$, so its charge is at most $R/4$ (base $z+U$).

*The right end.* From $t_0$ take interior steps as long as possible. Let $s\in\mathcal K$ be the last point. So there is no knot in $[s+\eta U,e-U]$.
If $s\ge e-2U$, take the step $\lfloor s\rfloor\to e$. Its length is in $[U,3U]$, so its bias is at most $9nU^2\int_{e-3U}^eg^2$ and its charge at most $R/4$ (base $e$).
If $s<e-2U$, take $\lfloor s\rfloor\to e-U\to e$. The first step is longer than $U$, so its charge is at most $R/4$ (base $e-U$). By Lemma 6(c) with $p=s+\eta U\le e-U$ its bias is at most $n\int_{s+\eta U}^{e-U}(h-f)^2+2\eta\,nUH\int_{\lfloor s\rfloor}^{e-U}g^2$. The last step has bias at most $nU^2\int_{e-U}^eg^2$ and charge at most $R/4$ (base $e$).

*No knots in $[z+U,e-U]$.* Take $z\to z+U\to e-U\to e$. In the middle $h$ is constant, so its bias is at most $n\int_{z+U}^{e-U}(h-f)^2$. The three charges have the bases $z$, $z+U$, $e$.

*Sum.* The intervals over which $(h-f)^2$ is integrated are disjoint. The intervals $[\lfloor s\rfloor,\lfloor t\rfloor]$ of consecutive steps do not overlap. Each of the four bases is used at most once. Every interior step has $t-s\ge\eta U$, so there are at most $T/\eta$ of them. The boundary biases sum to at most the last term. $\square$

*Lean.* Do not count steps. Prove by induction on the number of points of $\mathcal K$ above $s$ that $V_J\le\mathrm{opt}(c_J,\lfloor s\rfloor)+(\text{terms on }[s,e])$, with the charge error written as $\frac{8\omega}{\varepsilon\eta^2}\cdot\frac{e-s}U$. A bound on $n\,B(l,r)$ by $n(r-l)^2\int_l^rg^2$ is Lemma 6(c) with $p=r$. The fact "no knot, so one bin" follows from `covers` and `sep`.

**Lemma 8 (expected errors).** Let $T\ge5$, $k\ge1$ be fixed. For all large $n$ and every block $J$ there are integrable $\omega_J$, $R_J$ that satisfy the two conditions of Lemma 7 almost surely, with
$$
\mathbb E\,\omega_J\le\sqrt{M_0Tk}\Bigl(\frac Sk+\frac1{nU}\Bigr),\qquad
\mathbb E\,R_J\le16\sqrt{M_0}\Bigl(3S\sqrt T+\frac2{nU}\Bigr).
$$

*Proof.* For large $n$, $n\ge2$ and $SH\le\frac12$. So Lemma 5 applies to every subinterval of a block.
*Cells.* Let $K_i$ be the variable of Lemma 5 for cell $i$, and $\omega_J=\frac1{nU}\bigl(\sum_{i<m}K_i\bigr)^{1/2}$. The first condition holds. By Jensen $\mathbb E\omega_J\le\frac1{nU}\bigl(Tk\,M_0(nSD+1)^2\bigr)^{1/2}$, and $D/U=\frac1k$.
*Bases.* Let $x$ be one of the nodes $z,z+U,e-U,e$. Let $K_x$ belong to the window $Q\cap[x-\sqrt TU,x+\sqrt TU]$ and $K_Q$ to $Q$. For a node $y\in Q$ at distance $vU$, $v\ge1$, the charge $\frac{(nE)^2}{nU\,v}$ is at most $\sqrt{K_x}/(nU)$ if $v\le\sqrt T$, and at most $\sqrt{K_Q}/(nU\sqrt T)$ otherwise. So put
$$
R_J=\frac4{nU}\sum_x\Bigl(\sqrt{K_x}+\sqrt{K_Q/T}\Bigr).
$$
$\mathbb E\sqrt{K_x}\le\sqrt{M_0}(2nS\sqrt TU+1)$ and $\mathbb E\sqrt{K_Q/T}\le\sqrt{M_0}(nS\sqrt TU+1)$. Sum over the four bases. $\square$

**Remark.** $\sup_x\,(\text{charge})$ over distances up to $T$ is $O(\sqrt T)$ here. The truth is of order $\log\log T$, but any $o(T)$ is enough. The fourth moment is needed for $\omega_J$ only. A second moment gives $\sum_i\mathbb EK_i^{1/2}/(nU)\approx ST$, which does not vanish with $k$.

### Part C. The limit for fixed $T$ and $k$

**Lemma 9 (sums of small variables).** Let $\mu$ be a probability law on $\mathbb R$ and $Y_n$ measurable with $\int Y_nd\mu=0$, $|Y_n|\le\beta_n\to0$ and $n\int Y_n^2d\mu\to v$. For $X_1,\dots,X_n$ independent with law $\mu$, $\mathbb E\exp(i\sum_{j\le n}Y_n(X_j))\to e^{-v/2}$.

*Proof.* The left side is $\theta_n^n$, $\theta_n=\int e^{iY_n}d\mu$. For real $|y|\le1$, $|e^{iy}-1-iy+\frac{y^2}2|\le3|y|^3$. So $|n(\theta_n-1)+\frac n2\int Y_n^2|\le3\beta_n\,n\int Y_n^2\to0$ and $n(\theta_n-1)\to-\frac v2$. Then $(1+(\theta_n-1))^n\to e^{-v/2}$. $\square$

*Lean.* `integral_fintype_prod_eq_pow` (`Mathlib/MeasureTheory/Integral/Pi.lean`), `Complex.norm_exp_sub_sum_le_norm_mul_exp` with three terms (`Mathlib/Analysis/Complex/Exponential.lean`), and `Complex.tendsto_one_add_pow_exp_of_tendsto` (`Mathlib/Analysis/SpecialFunctions/Complex/LogBounds.lean`). Mathlib's `tendstoInDistribution_inv_sqrt_mul_sum` and its multivariate form (`Mathlib/Probability/CentralLimitTheorem.lean`) need one fixed law for the summands. Here the summands change with $n$, so they do not apply.

**Lemma 10 (weak convergence with a dominating function).** Let $\mu_n\to\nu$ weakly, $0\le\varphi\le G$ continuous, $G$ integrable for all these laws and $\limsup\int Gd\mu_n\le\int Gd\nu$. Then $\int\varphi d\mu_n\to\int\varphi d\nu$.

*Proof.* For continuous $\psi\ge0$, $\int\psi d\nu\le\liminf\int\psi d\mu_n$. Apply this to $\varphi$ and to $G-\varphi$. $\square$

*Lean.* `ProbabilityMeasure.le_liminf_measure_open_of_tendsto` and `lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure` (`Mathlib/MeasureTheory/Measure/Portmanteau.lean`). The second allows unbounded $\psi$.

**Lemma 11 (Pratt).** Let $0\le\varphi_n\le G_n$ almost everywhere, $\varphi_n\to\varphi$ and $G_n\to G$ almost everywhere, all $G_n$ and $G$ integrable and $\int G_n\to\int G$. Then $\int\varphi_n\to\int\varphi$.

*Proof.* Fatou's lemma for $\varphi_n$ and for $G_n-\varphi_n$ (`lintegral_liminf_le'`). $\square$

**Lemma 12 (one block).** Fix $T,k\ge1$. For almost every $x\in(0,1)$, with $J=\lfloor Nx\rfloor$ the block containing $x$,
$$
\mathbb E\,V_J\longrightarrow M\bigl(|g(x)|,f(x),\tfrac1k,Tk\bigr).
$$

*Proof.* Take $x$ where $f$ is differentiable with derivative $a=g(x)$. This is almost every $x$. Let $b=f(x)$. All points of $Q$ are within $H\to0$ of $x$.

*Bias.* On $Q$, $f(y)=f(x)+a(y-x)+r(y)$ with $|r|\le\vartheta_nH$, $\vartheta_n\to0$. For $I=[z_i,z_j]$ the linear part has $B=a^2|I|^3/12$. The map $u\mapsto\|u-\bar u\|_{L^2(I)}$ is a seminorm bounded by $\|u\|_{L^2(I)}$, so
$$
\Bigl|\sqrt{nB(z_i,z_j)}-|a|\sqrt{n|I|^3/12}\Bigr|\le\vartheta_n\sqrt{nH^2|I|}\to0 .
$$
Since $nD^3\to k^{-3}$, $nB(z_i,z_j)\to\beta_{ij}:=a^2((j-i)/k)^3/12$.

*Counts.* Let $\xi_l=nE(z_l,z_{l+1})/\sqrt{nD}$ for $l<m$. Then $c_J(i,j)=nB(z_i,z_j)+(\sum_{i\le l<j}\xi_l)^2/(j-i)$. For $t\in\mathbb R^m$, $\langle\xi,t\rangle=\sum_{j\le n}Y_n(X_j)$ with
$$
Y_n=\frac1{\sqrt{nD}}\sum_{l<m}t_l\bigl(\mathbf 1_{[z_l,z_{l+1})}-p_l\bigr),\qquad p_l=P(z_l,z_{l+1}).
$$
$|Y_n|\le2\sum|t_l|/\sqrt{nD}\to0$, and
$$
n\,\mathbb EY_n^2=\sum_lt_l^2\frac{p_l}D-\frac{(\sum_lt_lp_l)^2}D\longrightarrow b|t|^2,
$$
because $p_l/D$ is a mean of $f$ over a cell within $H$ of $x$, and $p_l\to0$. By Lemma 9 the characteristic function of $\xi$ at $t$ tends to $e^{-b|t|^2/2}$. This is the one of $\sqrt b(g_0,\dots,g_{m-1})$, also for $b=0$. By Lévy's theorem $\xi$ converges in law.

*Cost.* Let $\Psi(\xi)=\mathrm{opt}\bigl(\beta_{ij}+(\sum_{i\le l<j}\xi_l)^2/(j-i),\,m\bigr)$. By Lemma 1(e) $|V_J-\Psi(\xi)|\le\sum_{i<j\leq m}|nB(z_i,z_j)-\beta_{ij}|\to0$, uniformly over samples. (Set both costs to zero for $i\ge j$.) $\Psi$ is continuous and $0\le\Psi\le G:=\beta_{0m}+(\sum_l\xi_l)^2/m$. By `Dens.mass_var`
$$
\mathbb EG(\xi)\le\beta_{0m}+\frac{nP(Q)}{nDm}=\beta_{0m}+\frac{P(Q)}H\to\beta_{0m}+b=\mathbb EG(\sqrt b\,g).
$$
By Lemma 10 $\mathbb E\Psi(\xi)\to\mathbb E\Psi(\sqrt bg)=M(|a|,b,\frac1k,m)$. $\square$

*Lean.* Differentiability: `IntervalIntegrable.ae_hasDerivAt_integral` with `Dens.ftc`. Lévy: `ProbabilityMeasure.tendsto_iff_tendsto_charFun` (`Mathlib/MeasureTheory/Measure/LevyConvergence.lean`) on `EuclideanSpace ℝ (Fin m)`. Limit law: `charFun_stdGaussian` and `map_pi_eq_stdGaussian`. To pass from `ℕ` to `Fin m` use `Measure.map_infinitePi_infinitePi_of_inj` with `Fin.val` and `Measure.infinitePi_eq_pi`. For the bias expand the square instead of using seminorms: $|B_{u+r}-B_u|\le2\sqrt{B_u}\,\|r\|+\|r\|^2$.

**Lemma 13 (average over blocks).** For fixed $T,k\ge1$
$$
\frac1N\sum_{J<N}\mathbb EV_J\longrightarrow\mathcal J(T,k):=\int_0^1M\bigl(|g|,f,\tfrac1k,Tk\bigr)dx .
$$

*Proof.* The left side is $\int_0^1\varphi_n$ with $\varphi_n(x)=\mathbb EV_{\lfloor Nx\rfloor}$. By Lemma 12 $\varphi_n\to M(|g|,f,\frac1k,Tk)$ almost everywhere. One bin per block gives, by `Dens.loss_le` and `Dens.mass_var`,
$$
0\le\varphi_n(x)\le G_n(x):=nH^2\int_Qg^2+\frac{P(Q)}H,\qquad Q\ni x .
$$
At a point where $\int_0^xg^2$ is differentiable with derivative $g(x)^2$, that is almost everywhere, $\frac1H\int_Qg^2\to g(x)^2$. (If $z\le x<e$ and $\Phi'(x)=\lambda$, then $\frac{\Phi(e)-\Phi(z)}{e-z}$ is a convex combination of the slopes from $z$ to $x$ and from $x$ to $e$.) As $nH^3\to T^3$, $G_n\to T^3g^2+f$. Moreover
$$
\int_0^1G_n=\sum_JH\Bigl(nH^2\int_{Q_J}g^2+\frac{P(Q_J)}H\Bigr)=nH^3\gamma+1\to\int_0^1(T^3g^2+f).
$$
Apply Lemma 11. $\square$

This is where the lack of a bound uniform in $x$ is absorbed. No integrability beyond $f'\in L^2$ is used.

### Part D. Assembly

**Lemma 14 (joining).** For every sample, $N\ge1$ and $m\ge1$, $n\inf_H\|H-f\|^2\le\sum_{J<N}V_J$.

*Proof.* By Lemma 1(a) and induction on $j$ there is a `Patch` of $[z,z_j]$ with $n\cdot$`lossOf` $=\mathrm{opt}(c_J,j)$. Join the blocks with `Patch.append` and `Patch.lossOf_append`. A patch of $[0,1]$ is a `FreePartition`. Use `PartitionOn.histLoss_cont`. $\square$

Write $a_n=n^{2/3}\,\mathbb E\inf_H\|H-f\|^2$, $S_n(T,k)=n^{-1/3}\sum_{J<N}\mathbb EV_J$ and $\Lambda=C\int_0^1(f|g|)^{2/3}$. By (2.2) and Lemma 13 $S_n(T,k)\to\mathcal J(T,k)/T$. Lemma 4(a) with $m\delta=T$ gives
$$
\mathcal J(T,k)\ge T\Lambda\qquad\text{for all }T,k\ge1. \tag{2.5}
$$

**Lemma 15 (upper bound).** $\limsup a_n\le\Lambda$.

*Proof.* By Lemma 14 $a_n\le S_n(q,q)$, so $\limsup a_n\le\mathcal J(q,q)/q=\int_0^1\frac1qM(|g|,f,\frac1q,q^2)$ for every $q\geq1$. By Lemma 4(b) the integrand tends to $C(f|g|)^{2/3}$ at every $x$. By Lemma 2(d) it is at most $\frac{g^2}{12}+f$. Use dominated convergence as $q\to\infty$. $\square$

**Lemma 16 (lower bound).** $\liminf a_n\ge\Lambda$.

*Proof.* Let $T\ge5$, $0<\varepsilon\le\frac13$, $0<\eta\le1$, $\varepsilon\eta k\ge1$. Take a sample outside a null set and any partition, with histogram $h$. Sum Lemma 7 over $J$ with $\omega_J,R_J$ from Lemma 8. The left side does not depend on the partition, so on the right $n\int_0^1(h-f)^2$ can be replaced by $n\inf_H\|H-f\|^2$. Take expectations and multiply by $n^{-1/3}$:
$$
S_n(T,k)\le(1+3\varepsilon)\,a_n+e_1+e_2+e_3+e_4 .
$$
With (2.2), $n^{-1/3}N\to\frac1T$, $n^{2/3}U^2\le1$, and $Z_n$ the union of the end zones, $|Z_n|\le6UN=\frac6T$:
$$
\begin{aligned}
e_1&=n^{-1/3}\sum_J\tfrac{8T}{\varepsilon\eta^2}\mathbb E\omega_J, &\limsup_ne_1&\le\frac{8S\sqrt{M_0T}}{\varepsilon\eta^2\sqrt k},\\
e_2&=n^{-1/3}\sum_J\mathbb ER_J, &\limsup_ne_2&\le\frac{48\sqrt{M_0}\,S}{\sqrt T},\\
e_3&=n^{-1/3}\cdot9nU^2\!\int_{Z_n}g^2 &&\le9\int_{Z_n}g^2,\\
e_4&=n^{-1/3}\cdot2\eta nUH\gamma &&\le2\eta T\gamma .
\end{aligned}
$$
Fix $\varepsilon$ and $\varsigma>0$. Choose $T$ so that $e_2\le\varsigma$ for large $n$ and $e_3\le\varsigma$ for all $n$. The second is possible because $g^2\in L^1$ and $|Z_n|\le6/T$. Then choose $\eta$ with $2\eta T\gamma\le\varsigma$. Then choose $k$ with $\varepsilon\eta k\ge1$ and $e_1\le\varsigma$ for large $n$. With (2.5)
$$
(1+3\varepsilon)\liminf a_n\ge\Lambda-4\varsigma .
$$
Let $\varsigma\downarrow0$, then $\varepsilon\downarrow0$. $\square$

*Lean.* For $e_3$ use `exists_pos_setLIntegral_lt_of_measure_lt` (`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`). Integrability of the oracle loss is `oracle_risk` in [Compact](../lean/GeneralPilot/Compact.lean).

**Lemma 17 (a crude lower bound).** For $f(x)=\frac12+x$ there is $c>0$ with $a_n\ge c$ for all large $n$.

*Proof.* Let $N=\lceil n^{1/3}\rceil$, $H=\frac1N$, $Q=[z,e)$ a block and $p=P(Q)\in[\frac H2,\frac{3H}2]$. Let $n$ be so large that $np\ge1$ and $p\le\frac12$. Let $0<\theta<\frac12$, $Q_1=[z,z+\theta H]$ and $Q_2=[e-\theta H,e]$. Take any partition and its histogram $h$.

*Case 1.* If $Q_1$ or $Q_2$ contains no knot, $h$ is constant on it and $\int_Q(h-f)^2\ge(\theta H)^3/12$.

*Case 2.* Otherwise take knots $s\in Q_1$, $t\in Q_2$. By Lemma 6(a,b) $\int_Q(h-f)^2\ge E(s,t)^2/H$. Let $Y=nE(z,e)$, and let $K_1,K_2$ be the variables of Lemma 5 for $Q_1,Q_2$. On the event
$$
G=\{Y^2\ge\tfrac{np}4,\ K_1\le\tfrac{(np)^2}{4096},\ K_2\le\tfrac{(np)^2}{4096}\}
$$
$|nE(s,t)|\ge\frac{\sqrt{np}}2-2\cdot\frac{\sqrt{np}}8=\frac{\sqrt{np}}4$, so $n\int_Q(h-f)^2\ge\frac{p}{16H}\ge\frac1{32}$.

*Probability of $G$.* $\mathbb EY^2=np(1-p)\ge\frac{np}2$ and $\mathbb EY^4\le M_0(np+1)^2\le4M_0(np)^2$. By Cauchy–Schwarz $\mathbb EY^2\le\frac12\mathbb EY^2+\sqrt{\mathbb EY^4}\sqrt{\Pr(Y^2>\frac12\mathbb EY^2)}$. Hence $\Pr(Y^2\ge\frac{np}4)\ge\frac{(\mathbb EY^2)^2}{4\mathbb EY^4}\ge\frac1{64M_0}$. Moreover $P(Q_i)\le\frac32\theta H\le3\theta p$. If also $\frac1{np}\le3\theta$, Markov's inequality gives $\Pr(K_i>\frac{(np)^2}{4096})\le4096M_0(6\theta)^2$. Choose $\theta$, depending on $M_0$ only, with $2\cdot4096\cdot36M_0\theta^2\le\frac1{128M_0}$. Then $\Pr(G)\ge\frac1{128M_0}$ for all large $n$ and every block.

*Sum.* On $G$ the bound $n\int_Q(h-f)^2\ge\min(\frac{n\theta^3H^3}{12},\frac1{32})$ holds for all partitions at once. Add the blocks, take expectations and use $n^{-1/3}N\ge1$ and $nH^3\to1$. $\square$

**Theorem 18.** $C>0$, and $a_n\to C\int_0^1(f|f'|)^{2/3}$ for every density $f\in H^1[0,1]$.

*Proof.* Lemmas 15 and 16 give the limit. $C\ge0$ by definition. For $f=\frac12+x$ the limit is $C\int f^{2/3}\geq c>0$ by Lemma 17. So $C>0$. $\square$

### Where each difficulty is handled

| Difficulty | Place |
|---|---|
| $f=0$ or $f'=0$ on sets | Lemma 4 for $ab=0$, Lemma 12 with $b=0$ allowed. No case split in the assembly |
| $f'$ unbounded | Lemma 13 by Pratt, $e_3$ by absolute continuity of $\int g^2$ |
| Lebesgue points | Differentiability of $f$ and of $\int_0^xg^2$, almost everywhere |
| Bins across block boundaries | Lemma 7: only $\int_Q(h-f)^2$ enters, and the four bases pay for the forced knots |
| Free and pinned ends | Only pinned blocks occur in the limit. The difference is $R_J$, of relative size $T^{-1/2}$ |
| Fixed $n$, dependent blocks | Lemma 12 for fixed $n$. Expectations add |
| Universality of $C$ | $C$ is defined before $f$ and the bound $M_0$ is universal |
| Positivity of $C$ | Lemma 17, from the theorem itself |

**Remark (the same constant as in the paper).** The paper proves the same limit with $C=\inf_T\frac1T\mathbb E\inf_\pi V(\pi,W)$. Limits are unique, so the two constants agree. The Lean theorem does not state this.

**Numerical checks.** Short scripts tested Lemma 7 and (2.4) for $f=\frac12+x$ and $n$ up to $2\cdot10^5$ on random partitions, including clustered knots and knots at observations. They also tested discrete versions of Lemma 6(a,c) for random functions, and the two scalar inequalities. No violation was found. In Lemma 7 and (2.4) the right side was at least seven times the left at these sizes, so that part of the test is weak. Lemma 6 was attained with equality. Simulated $A(40k,\frac1k)/40$ is $0.46,\ 0.32,\ 0.28,\ 0.27$ for $k=2,8,32,100$, with standard errors up to $0.02$. This is consistent with an infimum near the paper's $0.22$.

## 3. Dependencies and work packages

```
1 chains ──> 2 model ──> 3 near inf ──> 4 scaling ─────────────┐
     │                                                          │
     ├───────────────> 7 comparison <── 6 squares               │
     │                      │                                   │
5 windows ──> 8 errors ─────┴──────────────> 16 lower <─────────┤
     │                                          ↑               │
     │      9 CLT, 10 weak ──> 12 block ──> 13 average ──> 15 upper
     │                          11 Pratt ───────↑               ↑
     │                                                     14 joining
     └──> 17 crude bound (with 6) ──────────> 18 <── 15, 16
```

New library `SharpRisk` in `oracle/lean/SharpRisk/`. First agree on `Basic.lean`: `opt` with Lemma 1, `modelCost`, `modelRisk`, `sharpC`, `bias`, `node`, `blockCost`, `blockOpt`, `blocks`. After that the four packages are independent until `Main.lean`.

| Package | Files | Lemmas | Difficulty |
|---|---|---|---|
| 1. Constant | `Model.lean`, `Constant.lean` | 2, 3, 4 | Medium, about 500 lines. The regrouping of Gaussian variables in 2(b) is the slowest part |
| 2. Comparison | `Window.lean`, `Squares.lean`, `Compare.lean`, `Errors.lean` | 5, 6, 7, 8 | **Hard**, about 900 lines. **Lemma 7 is the riskiest lemma** |
| 3. Block limit | `Weak.lean`, `BlockLimit.lean`, `Average.lean` | 9 to 13 | Medium to hard, about 700 lines. Lemma 12 has many limits but no hard idea |
| 4. Assembly | `Joining.lean`, `Positive.lean`, `Main.lean` | 14 to 18 | Medium, about 600 lines. Can start at once from the stated lemmas |

The line counts are guesses from the size of similar files here.

**Why Lemma 7 is the riskiest.** The mathematics is elementary, but it joins a greedy choice of knots, rounding, five cases at the ends and disjoint integrals over real partitions stored as finite sets of pairs. Prove (2.4) as a separate lemma for two knots first. Prove the three end cases as separate lemmas about `opt`. Only then do the induction.

**Imports.** `H1Counts.Local` and `BorelCounts.Closure` both declare `OracleCount.Near`. Do not import both. `MeshLaws.max_envelope` is private in `WindowMax.lean`. Copy it and `fixed_sample_max` with the changed numbers to `Window.lean`, importing `Count.FixedSample`. `Dens.sup_le` can be reproved in a few lines to avoid importing `LineUpper`.

**After the theorem.** It discharges the first sharp input in [general-pilots-lean.md](general-pilots-lean.md). With `compact_excess` it gives the sharp risk of every pilot that satisfies (R).

## 4. Lean statements

The block compiles with the pinned versions. `sorry` marks what is to be proved. The proofs that are present have been checked. From the repository root run

```sh
awk '/^```lean$/ {p=1; next} /^```$/ {p=0} p' oracle/notes/sharp-risk-lean.md | lake env lean --stdin
```

The needed modules `GeneralPilot.Compact` and its imports must be built. The files of the library itself should use `module` and `public import` like the others.

```lean
import GeneralPilot.Compact
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.SharpRisk
open GeneralPilot

/-! ### WP1: chains and the Gaussian constant -/

/-- Least cost of a chain 0 = i₀ < i₁ < … < i_r = m, where the step i → j costs c i j. -/
def opt (c : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => Finset.univ.inf' ⟨(0 : Fin (m+1)), Finset.mem_univ _⟩
      fun i : Fin (m+1) => opt c i + c i (m+1)
termination_by m => m
decreasing_by exact i.isLt

theorem opt_zero (c : ℕ → ℕ → ℝ) : opt c 0 = 0 := by rw [opt]

theorem opt_le (c : ℕ → ℕ → ℝ) {i j : ℕ} (h : i < j) : opt c j ≤ opt c i + c i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
  rw [opt]
  exact Finset.inf'_le (f := fun i : Fin (m+1) => opt c i + c i (m+1)) (Finset.mem_univ ⟨i, h⟩)

theorem opt_eq (c : ℕ → ℕ → ℝ) {j : ℕ} (h : 0 < j) : ∃ i < j, opt c j = opt c i + c i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [opt]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' ⟨(0 : Fin (m+1)), Finset.mem_univ _⟩
    fun i : Fin (m+1) => opt c i + c i (m+1)
  exact ⟨i, i.isLt, hi⟩

theorem opt_mono {c c' : ℕ → ℕ → ℝ} {m : ℕ} (h : ∀ i j, i < j → j ≤ m → c i j ≤ c' i j) :
    opt c m ≤ opt c' m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq c' hm
      rw [he]
      exact (opt_le c hi).trans (add_le_add
        (ih i hi fun a b hab hb => h a b hab (hb.trans hi.le)) (h i m hi le_rfl))

theorem opt_nonneg {c : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → 0 ≤ c i j) (m : ℕ) : 0 ≤ opt c m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq c hm
      rw [he]; exact add_nonneg (ih i hi) (h i m hi)

theorem opt_add (c : ℕ → ℕ → ℝ) (a b : ℕ) :
    opt c (a+b) ≤ opt c a + opt (fun i j => c (a+i) (a+j)) b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => c (a+i) (a+j)) hb
      rw [he]
      linarith [opt_le c (show a+i < a+b by omega), ih i hi]

theorem opt_refine (c : ℕ → ℕ → ℝ) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    opt c (q*m) ≤ opt (fun i j => c (q*i) (q*j)) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => c (q*i) (q*j)) hm
      rw [he]
      linarith [opt_le c (Nat.mul_lt_mul_of_pos_left hi hq), ih i hi]

theorem opt_smul (c : ℕ → ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    opt (fun i j => r * c i j) m = r * opt c m := by sorry

/-- The optimum is Lipschitz in the costs. This gives continuity and measurability. -/
theorem opt_lip (c c' : ℕ → ℕ → ℝ) (m : ℕ) :
    |opt c m - opt c' m| ≤ ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1),
      |c p.1 p.2 - c' p.1 p.2| := by sorry

/-- Independent standard normal variables. -/
def gaussLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

/-- The limiting cost of the cells i, …, j-1 of width δ, with slope a and density b. -/
def modelCost (a b δ : ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  a^2 * (((j:ℝ) - i) * δ)^3 / 12 + b * (∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i)

/-- Expected optimum on m cells. -/
def modelRisk (a b δ : ℝ) (m : ℕ) : ℝ := ∫ g, opt (modelCost a b δ g) m ∂gaussLaw

/-- The universal constant. -/
def sharpC : ℝ := ⨅ p : {p : ℕ × ℝ // 0 < p.1 ∧ 0 < p.2},
  modelRisk 1 1 p.1.2 p.1.1 / (p.1.1 * p.1.2)

theorem modelRisk_add (a b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b) (m m' : ℕ) :
    modelRisk a b δ (m+m') ≤ modelRisk a b δ m + modelRisk a b δ m' := by sorry

theorem modelRisk_refine {δ : ℝ} (hδ : 0 ≤ δ) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    modelRisk 1 1 δ (q*m) ≤ modelRisk 1 1 (q*δ) m := by sorry

theorem modelRisk_near {ε : ℝ} (hε : 0 < ε) : ∃ δ₀ L : ℝ, 0 < δ₀ ∧ 0 < L ∧
    ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      modelRisk 1 1 δ m ≤ (sharpC + ε) * (m*δ) := by sorry

theorem modelRisk_ge {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) {m : ℕ} (hm : 0 < m) :
    sharpC * (a*b)^(2/3:ℝ) * (m*δ) ≤ modelRisk a b δ m := by sorry

theorem modelRisk_tendsto {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun q : ℕ => modelRisk a b (1/q) (q*q) / q) atTop
      (𝓝 (sharpC * (a*b)^(2/3:ℝ))) := by sorry

theorem modelRisk_le {a b : ℝ} (hb : 0 ≤ b) {T k : ℕ} (hT : 0 < T) (hk : 0 < k) :
    modelRisk a b (1/k) (T*k) ≤ T * (a^2/12 + b) := by sorry

/-! ### WP2: window maxima and the block comparison -/

/-- Fourth moment of the largest count error over all subintervals of a window. -/
theorem window_pairs : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
    ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → prim f q - prim f p ≤ 1/2 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧ Integrable K (iidLaw (densLaw f) n) ∧
      (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M * (n * (prim f q - prim f p) + 1)^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        (n * massErr f X l r)^4 ≤ K X := by sorry

/-- Squared bias of one bin. -/
def bias (f : ℝ → ℝ) (l r : ℝ) : ℝ :=
  ∫ x in l..r, (f x - (prim f r - prim f l) / (r - l))^2

theorem binLossOf_bias {f : ℝ → ℝ} (hf : Continuous f) {n : ℕ} (X : Fin n → ℝ) {l r : ℝ}
    (h : l < r) : binLossOf f X l r = bias f l r + massErr f X l r ^ 2 / (r - l) := by
  have hw := (sub_pos.mpr h).ne'
  rw [loss_centered hf h ((prim f r - prim f l)/(r-l)), bias]
  rw [div_mul_cancel₀ _ hw, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]

/-- Left end of cell i in block J, when [0,1] has N blocks of m cells. -/
def node (N m J i : ℕ) : ℝ := (J:ℝ)/N + i/((N:ℝ)*m)

/-- Scaled loss of the cells i, …, j-1 of block J in one bin. -/
def blockCost (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (N m J i j : ℕ) : ℝ :=
  n * binLossOf f X (node N m J i) (node N m J j)

/-- Best scaled loss on block J, with knots at the ends and all knots on the mesh. -/
def blockOpt (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (N m J : ℕ) : ℝ :=
  opt (blockCost f X N m J) m

/-- Observable bounds for the count errors in block J: inside single cells (ω), and between a
base point near an end and mesh points at distance at least one unit (R). -/
structure BlockBounds (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (N T k J : ℕ) (ω R : ℝ) : Prop where
  cell : ∀ i < T*k, ∀ y ∈ Icc (node N (T*k) J i) (node N (T*k) J (i+1)),
    (n * massErr f X (node N (T*k) J i) y)^2 * (N*T) / n ≤ ω
  base : ∀ b ∈ ({0, k, T*k-k, T*k} : Finset ℕ), ∀ i ≤ T*k, ∀ j ≤ T*k, (i = b ∨ j = b) → i+k ≤ j →
    (n * massErr f X (node N (T*k) J i) (node N (T*k) J j))^2 * (N*T) * k / (n * ((j:ℝ)-i)) ≤ R/4

/-- **Block comparison.** Deterministic in the partition B. -/
theorem block_compare {f g : ℝ → ℝ} (hD : Dens f g) {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, 0 ≤ X i) {B : Bins} (hB : FreePartition B) {N T k J : ℕ} (hT : 5 ≤ T) (hk : 0 < k)
    (hJ : J < N) {ω R ε η : ℝ} (hb : BlockBounds f X N T k J ω R)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) :
    blockOpt f X N (T*k) J ≤
      (1+3*ε) * (n * ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, (histogram X B x - f x)^2) +
      8*T/(ε*η^2)*ω + R + 2*η*n/((N:ℝ)^2*T) * (∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * ((∫ x in (J:ℝ)/N..(J:ℝ)/N+3/((N:ℝ)*T), g x ^ 2) +
        ∫ x in ((J:ℝ)+1)/N-3/((N:ℝ)*T)..((J:ℝ)+1)/N, g x ^ 2) := by sorry

/-! ### WP3: convergence on blocks -/

/-- Lyapunov form of the central limit theorem for sums of n functions of the sample. -/
theorem charFun_row {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℕ → ℝ → ℝ} {β : ℕ → ℝ} {v : ℝ}
    (hm : ∀ n, Measurable (Y n)) (hb : ∀ n x, |Y n x| ≤ β n) (hβ : Tendsto β atTop (𝓝 0))
    (h0 : ∀ n, ∫ x, Y n x ∂μ = 0)
    (hv : Tendsto (fun n : ℕ => (n:ℝ) * ∫ x, Y n x ^ 2 ∂μ) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => ∫ X : Fin n → ℝ, Complex.exp (Complex.I * ((∑ i, Y n (X i) : ℝ) : ℂ))
      ∂iidLaw μ n) atTop (𝓝 (Complex.exp (-(v:ℂ)/2))) := by sorry

/-- Weak convergence and domination by a function whose integrals converge. -/
theorem weak_dominated {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [HasOuterApproxClosed E]
    [BorelSpace E] {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : Tendsto μ atTop (𝓝 ν)) {φ G : E → ℝ} (hφ : Continuous φ) (hG : Continuous G)
    (h0 : ∀ x, 0 ≤ φ x) (hle : ∀ x, φ x ≤ G x) (hi : ∀ n, Integrable G (μ n : Measure E))
    (hiν : Integrable G (ν : Measure E)) {b : ℕ → ℝ} (hb : ∀ n, ∫ x, G x ∂(μ n : Measure E) ≤ b n)
    (hbl : Tendsto b atTop (𝓝 (∫ x, G x ∂(ν : Measure E)))) :
    Tendsto (fun n => ∫ x, φ x ∂(μ n : Measure E)) atTop (𝓝 (∫ x, φ x ∂(ν : Measure E))) := by
  sorry

/-- Pratt's lemma. -/
theorem pratt {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ G : ℕ → α → ℝ} {φ' G' : α → ℝ}
    (hφ : ∀ n, AEStronglyMeasurable (φ n) μ) (hG : ∀ n, Integrable (G n) μ) (hG' : Integrable G' μ)
    (h0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ φ n x) (hle : ∀ n, ∀ᵐ x ∂μ, φ n x ≤ G n x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => φ n x) atTop (𝓝 (φ' x)))
    (hl' : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (G' x)))
    (hI : Tendsto (fun n => ∫ x, G n x ∂μ) atTop (𝓝 (∫ x, G' x ∂μ))) :
    Tendsto (fun n => ∫ x, φ n x ∂μ) atTop (𝓝 (∫ x, φ' x ∂μ)) := by sorry

/-- Number of blocks at sample size n. -/
def blocks (T n : ℕ) : ℕ := ⌈(n:ℝ)^(1/3:ℝ) / T⌉₊

/-- At almost every point the risk of the block containing it converges. -/
theorem block_limit {f g : ℝ → ℝ} (hD : Dens f g) {T k : ℕ} (hT : 0 < T) (hk : 0 < k) :
    ∀ᵐ x ∂unitVol, Tendsto (fun n : ℕ => ∫ X, blockOpt f X (blocks T n) (T*k)
      ⌊(blocks T n:ℝ) * x⌋₊ ∂iidLaw (densLaw f) n) atTop
        (𝓝 (modelRisk |g x| (f x) (1/k) (T*k))) := by sorry

/-- The average block risk converges. -/
theorem average_limit {f g : ℝ → ℝ} (hD : Dens f g) {T k : ℕ} (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n), ∫ X, blockOpt f X (blocks T n) (T*k) J
      ∂iidLaw (densLaw f) n) / blocks T n) atTop
        (𝓝 (∫ x in (0:ℝ)..1, modelRisk |g x| (f x) (1/k) (T*k))) := by sorry

/-! ### WP4: assembly -/

theorem oracle_le_blocks {f g : ℝ → ℝ} (hD : Dens f g) {n : ℕ} (X : Fin n → ℝ) {N m : ℕ}
    (hN : 0 < N) (hm : 0 < m) :
    n * oracleLoss f X ≤ ∑ J ∈ Finset.range N, blockOpt f X N m J := by sorry

theorem oracle_upper {f : ℝ → ℝ} (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n ≤
      sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) + ε := by sorry

theorem oracle_lower {f : ℝ → ℝ} (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) - ε ≤
      (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n := by sorry

theorem linear_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss density X ∂sampleLaw density n := by sorry

theorem oracle_tendsto {f : ℝ → ℝ} (h : H1Density f) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N, hN⟩ := ((oracle_upper h (half_pos hε)).and (oracle_lower h (half_pos hε))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem sharpC_nonneg : 0 ≤ sharpC := by sorry

theorem sharpC_pos : 0 < sharpC := by
  obtain ⟨c, hc, h⟩ := linear_lower
  have h1 := le_of_tendsto_of_tendsto tendsto_const_nhds (oracle_tendsto density_h1) h
  refine sharpC_nonneg.lt_of_ne fun h0 => ?_
  rw [← h0, zero_mul] at h1
  exact hc.not_ge h1

/-- **Sharp oracle risk.** -/
theorem sharp_oracle_risk : ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ, H1Density f →
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n) atTop
      (𝓝 (C * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) :=
  ⟨sharpC, sharpC_pos, fun _ h => oracle_tendsto h⟩

end OracleCount.SharpRisk
```

Notes on the statements.

* `node N m J i` is $z_i$. In `block_compare`, `N*T` is $1/U$, `n/(N^2*T)` is $nUH$ and `n/(N*T)^2` is $nU^2$.
* `block_limit` uses `⌊N x⌋₊`. Its value at $x=1$ is irrelevant.
* `weak_dominated` asks for upper bounds $b_n$ that converge, because the repository has only an upper bound for the variance of a bin count.
* `modelRisk_near` and `modelRisk_ge` are the only facts about `sharpC` used later, besides `sharpC_nonneg`.

## 5. The existing written proofs

I found no error that affects the theorem in [one-rule.md, section 2](one-rule.md#2-the-bandwidth) or in Appendix A of [histograms.tex](../note/histograms.tex). Four places are terse, and a formalization that followed them would have to supply more.

1. *Appendix A, "Optimization on a block".* The lower limit takes a nearly optimal partition for each outcome after a Skorokhod coupling and passes to a subsequence that depends on the outcome. This is correct, with Fatou's lemma for the expectation, but the text does not say so. Lemma 7 replaces it by an inequality for all partitions.
2. *Appendix A, "Boundary terms".* "The expectation is finite by reflection" needs $\sum_j\mathbb E(U_j-j)_+<\infty$, so a moment of $U_j$ above the second. Reflection gives all moments. The route here needs only a bound of order $\sqrt T$.
3. *One-rule, section 2, "The oracle on $[0,1]$".* The paragraph says that the paper's proof applies without its tail step. It does. The paper's blocks have length $hT_n$ with $T_n\to T$. On $[0,1]$ one takes $hT_n=1/N$, and since the blocks fill $[0,1]$ exactly, no snapping is needed.
4. *Appendix A, "Local limit".* The proof asks for common Lebesgue points of $f'$ and $f'^2$. For the bias in the local limit differentiability of $f$ at $x$ is enough. Points for $f'^2$ matter only for the domination.

The plan in [general-pilots-lean.md](general-pilots-lean.md) asks for convergence of the free and of the pinned local risks to a common constant. That is not needed with the route above.

**After the formalization.** Small differences: the bias half of Lemma 12 uses a pointwise bound instead of seminorms. Lemma 17 uses a lower bound for the indicator of $G$ by means only, with $\theta<\frac13$. The corollaries for pilots are `pilot_sharp_risk` and `data_driven_sharp` in [Pilot](../lean/SharpRisk/Pilot.lean).
