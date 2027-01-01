# Attainment: the count and the contents of a histogram fitted to a pilot

**Status.** Written proofs. **What Lean has** is the count and the contents on $[0,1]$, almost surely, for all pilots that satisfy (P$'$) and (D) along the sample path ([`pilot_count_ae`, `pilot_contents_ae`](../lean/AlmostSure/FinalMain.lean)), and for the cross-validated linear spline ([`data_driven_ae`](../lean/SplineSure/Rule.lean)). The bound on $\|g-f\|_2$ excludes wide bandwidths such as $cn^{-1/5}$, so the main theorem here is not covered. Theorems 3 to 5 are not in Lean either. Theorem 1 (sections 2 to 7) was refereed in [report A](../reviews/attainment-referee-a.md), Theorems 2 to 4 and section 10 in [report B](../reviews/attainment-referee-b.md). The repairs and the new Theorem 5 were reread in the second part of report B: correct, with six small corrections. These are now in the text and were not reread again. Section 12 lists what changed.
Inputs are in section 9, open points in section 10, points for a referee in section 11.
L = [limit-theorem.md](limit-theorem.md), GD = [general-densities.md](general-densities.md), TOL = [tolerance.md](tolerance.md), B = [borel-law.md](borel-law.md).

**Main theorem (on $[0,1]$).** Let $f\in H^1[0,1]$ be a density, not uniform, and $X_1,X_2,\dots$ iid from $f$. Let $g_b$ be the Gaussian kernel estimate from $X_1,\dots,X_n$, reflected at $0$ and $1$. Let $0<b_1\le b_2$ be deterministic sequences with $b_2\to0$ and $nb_1^3\to\infty$.
Among histograms on partitions of $[0,1]$ with empirical bin masses let $\hat H_b$ be any one with $\|\hat H_b-g_b\|_2^2\le\inf_H\|H-g_b\|_2^2+\tau_n$, $\tau_n=o(n^{-7/3})$. Let $m$ be its number of occupied bins, $D_k$ the number with $k$ observations.

1. *Count and contents.* Almost surely, uniformly over $b\in[b_1,b_2]$ and over all such $\hat H_b$,
$$
\frac m{n^{2/3}}\to\kappa\int_0^1(f|f'|)^{1/3},\qquad\sum_{k\ge1}\Bigl|\frac{D_k}m-\frac{e^{-k}k^{k-1}}{k!}\Bigr|\to0 .
$$
2. *Risk.* If $f\in H^s[0,1]$, $s>1$, and $b=n^{-1/3}\log(en)$, then also $n^{2/3}\,\mathbb E\|\hat H_b-f\|_2^2\to C\int_0^1(f|f'|)^{2/3}$, the constant of the oracle that knows $f$.
3. *Wide bandwidths.* Let $f\in H^2[0,1]$ with $f'(0)\ne0$ or $f'(1)\ne0$, and let $b\to0$, $nb^3\to\infty$ be deterministic. Then the limit in 2 holds **if and only if** $n^{2/9}b\to0$. So $b=cn^{-1/5}$ gives the oracle count and contents, but not the oracle risk.

Part 1 is Theorem 1 with Theorem 2(a), (b). Part 2 is Theorem 2(c). Part 3 is Theorem 3. The count needs exact minimization. A grid with many more than $n^2$ cells should be enough for it, but that is only a sketch here (end of section 8). The risk needs only many more than $n^{1/3}$ cells.
On the whole line a smooth $f$ ($s>\frac53$) allows $b=cn^{-1/5}$ for the risk. **This does not carry over to $[0,1]$.**

**Short answer.**

* On $[0,1]$ parts (ii) and (iii) of the target hold for **every** nonuniform $f\in H^1$ and **every** bandwidth with $b\to0$, $nb^3\to\infty$, almost surely. No $s>1$ and no rate for $\|g-f\|_2$ is needed. This includes $b=n^{-1/3}\log(en)$ and $b=cn^{-1/5}$.
* What matters is that $g'$ estimates $f'$ consistently in $L^2$, not that $g$ is close to $f$.
* Part (i) is more delicate. With the reflected pilot and $f'(0)\ne0$ it is **false** unless $b=o(n^{-2/9})$, in particular for $b=cn^{-1/5}$, because of the ends of $[0,1]$. For $b=n^{-1/3}\log(en)$ it is true. So all three parts hold together for the target bandwidth.
* On the whole line (ii) is **false** for the unrestricted rule with $b=n^{-1/3}\log(en)$ if $f$ has a tail $x^{-1-\alpha}$, $\alpha<1$, and also for the Cauchy density (Theorem 5). The lower half is always true. All three parts hold for a rule with fixed cells in the tails, if $\mathbb E|X|^\delta<\infty$ for some $\delta>0$.

## 1. Statements

$T=n^{1/3}$, $I_R(f)=\int_R(f|f'|)^{1/3}$, $I=I_{[0,1]}$, $p_k=e^{-k}k^{k-1}/k!$. $L_g(H)=\int(H-g)^2$. $f\in H^1[0,1]$ is a density, not uniform, so $0<I(f)<\infty$. All samples are the first $n$ terms of one sequence.
$g$ is a pilot. It may depend on the sample in any way. $e=g-f$. Fits $H$ have empirical bin masses. $m(H)$ counts occupied bins, $D_k(H)$ those with $k$ observations.
$\mathcal H_n=\{H:L_g(H)<\inf L_g+\tau_n\}$ with $\tau_n=o(n^{-7/3})$. This contains all limiting minimizers, so $m^\pm(H_g)$ are covered.

**Conditions.**
$$
\text{(P)}\quad \|g'-f'\|_{L^2(0,1)}\to0,\ g\text{ absolutely continuous},\qquad\qquad \text{(P}'\text{)}\quad \|g-f\|_{L^2(0,1)}=o(n^{-1/3}).
$$
$$
\text{(D)}\quad g\text{ absolutely continuous},\ |g'-f'|\le r_n+\nu_n,\quad r_n\ge0\text{ deterministic},\ \int_0^1r_n\to0,\quad \int_0^1\min\Bigl(1,\sup_{|y-x|\le n^{-1/3}}\nu_n(y)\Bigr)dx\to0 .
$$
In (D) $\nu_n\ge0$ may depend on the data. The error of the slope is a deterministic part, small in mean, plus a random part that is small **uniformly on most intervals of length $n^{-1/3}$**.

**Theorem 1.** The conditions are assumed almost surely (or in probability), and the conclusions hold in the same sense.

* (a) Under (P) or (P$'$): $\limsup\sup_{H\in\mathcal H_n}m(H)/n^{2/3}\le\kappa I(f)$ and $m^+(H_g)/n^{2/3}\to\kappa I(f)$.
* (b) Under [(P) or (P$'$)] and (D): $\displaystyle\sup_{H\in\mathcal H_n}\Bigl|\frac{m(H)}{n^{2/3}}-\kappa I(f)\Bigr|\to0$. So both $m^\pm(H_g)\sim\kappa I(f)n^{2/3}$.
* (c) Under (P) or (P$'$), for all $H_n\in\mathcal H_n$ with $m(H_n)/n^{2/3}\to\kappa I(f)$: $\sum_k|D_k(H_n)/m(H_n)-p_k|\to0$. Under (b) this is uniform over $\mathcal H_n$.

If $g$ is deterministic, (P) implies (D) with $\nu_n=0$. The same holds for independent $g$, after conditioning on $g$. For the almost sure version the whole sequence $(g_n)_n$ must be independent of the whole sequence $(X_i)_i$. Independence for each $n$ gives the version in probability only. For such $g$ this answers the open question at the end of TOL, section 6: $\|g'-f'\|_2\to0$ suffices.

Theorem 1 with (P) is for absolutely continuous $g$. The pilot *implemented* in [note-pilot.md](note-pilot.md) is a step density on a grid of order $\sqrt n$ cells. It is meant for the risk and is not covered here.

**Theorem 2 (kernel pilots).** Let $g_b$ be the Gaussian kernel estimate reflected at $0$ and $1$.

* (a) For each deterministic sequence $b=b_n$ with $b\to0$ and $nb^3\to\infty$, (P) and (D) hold almost surely, for every $f\in H^1[0,1]$. Hence almost surely $m^\pm(H_g)/n^{2/3}\to\kappa I(f)$ and the contents are Borel, uniformly over the minimizers.
* (b) For deterministic sequences $b_1\le b_2\to0$ with $nb_1^3\to\infty$, both hold **almost surely**, uniformly over $b\in[b_1,b_2]$. So the bandwidth may be chosen from the data in $[b_1,b_2]$, in any way. The null set depends on the sequences $b_1,b_2$.
* (c) For $f\in H^s$, $s>1$, and $b=n^{-1/3}\log(en)$ also $\mathbb E\|g-f\|_2^2=o(n^{-2/3})$, so (i), (ii) and (iii) hold at once.

**Theorem 3 (which bandwidths give the risk).** Let $b\to0$ and $nb^3\to\infty$, deterministic.

* (a) Let $f$ be $C^1$ near $0$ with $f'(0)\ne0$. There is $c_f>0$ with $\Pr\{\int_0^{0.15b}(H-f)^2\ge c_fb^3\text{ for all }H\in\mathcal H_n\}\to1$. The same holds at $1$.
* (b) Hence $\displaystyle\liminf_nn^{2/3}\,\mathbb E\inf_{\mathcal H_n}L_f(H)\ \ge\ C\int_0^1(f|f'|)^{2/3}+c_f\liminf_nn^{2/3}b^3$, also along subsequences.
* (c) If $f\in H^2[0,1]$ with $f'(0)\ne0$ or $f'(1)\ne0$, the sharp risk (i) holds if and only if $n^{2/9}b\to0$.

**Theorem 4 (whole line).** Let $f\in H^1(\mathbb R)$ and let $g$ be the ordinary Gaussian kernel estimate, $b\to0$, $nb^3\to\infty$.

* (a) $\liminf m^-(H_g)/n^{2/3}\ge\kappa I(f)$ almost surely, also if $I(f)=\infty$.
* (b) Let $b=n^{-1/3}\log(en)$, $f$ bounded with bounded derivative and $C^{-1}|x|^{-1-\alpha}\le f(x)\le C|x|^{-1-\alpha}$ for large $|x|$, $0<\alpha<1$. (For the count on the right tail the bound for $x\to\infty$ is enough. The oracle count needs both tails.) Then with probability tending to one
  $m^-(H_g)\ge n^{1-\frac{2\alpha}{3(1+\alpha)}}/(\log n)^{C}\gg n^{2/3}$, $C=C(\alpha)$. If the tails are monotone the oracle has $\sim\kappa I(f)n^{2/3}$ bins (theorems.md, Theorem 1). So (ii) fails.
* (c) *Rule with fixed tails.* **Let $\mathbb E|X|^\delta<\infty$ for some $\delta>0$.** For an integer $M$ force knots at $\pm M$. On $[-M,M]$ minimize $\int(H-g)^2$. Outside use cells of width about $n^{-1/3}$ up to $D=n^{1/6}$ and on $\pm[2^jD,2^{j+1}D)$, $j\ge0$, $\lceil\sqrt n/(j+1)^2\rceil$ equal cells.
  Then almost surely $m^\pm/n^{2/3}\to\kappa I_{[-M,M]}(f)$ and the contents are Borel if $f$ is not constant on $[-M,M]$. If $M=M_n\to\infty$ slowly enough, depending on $f$, then in probability $m^\pm/n^{2/3}\to\kappa I(f)$, where $\kappa I(f)=\infty$ is allowed. If $I(f)<\infty$, the contents are Borel.
  If moreover $f\in H^s(\mathbb R)$, $s>1$, has monotone tails and $b=n^{-1/3}\log(en)$, the risk is asymptotically the oracle risk (this part needs no moment).

Without the moment (c) is false for the count: see the remark after its proof, which also gives a version that needs no moment.

**Theorem 5 (tails $x^{-2}$).** Let $f\in H^1(\mathbb R)$ be bounded with bounded derivative, and $C^{-1}x^{-2}\le f(x)\le Cx^{-2}$, $|f'(x)|\le Cx^{-3}$ for large $x$. Let $b=n^{-1/3}(\log en)^a$, $a>0$, and $g$ as in Theorem 4. There is $c>0$ such that with probability tending to one
$$
\inf_{H\in\mathcal H_n}m(H)\ \ge\ c\,n^{2/3}(\log n)^{1-a/2}.
$$
So for the Cauchy density (ii) fails for $a=1$ (the target bandwidth), by a factor of at least $c\sqrt{\log n}$. For the Cauchy density it fails for all $0<a\le2$.

**What is not used.** The proof never compares $L_f(H_g)$ with $L_*$. That could not work under (P): by Theorem 3 the excess loss need not be $o(n^{-2/3})$.
Instead $H_g$ is an exact (or $\tau_n$-) minimizer **for $g$**, so it can be compared locally, between two of its knots. Therefore the packing argument needed for general fits with excess $o(n^{-2/3})$ (tolerance-extension-referee.md, issue 2) is not needed here, and the counterexample with bins escaping into the tails (issue 1 there) does not apply on $[0,1]$. On the line Theorem 4(b) shows that escape is real.

## 2. Two identities

**Comparison.** Let $H\in\mathcal H_n$, $p<q$ knots of $H$, and let $H'$ agree with $H$ off $[p,q)$, with knots at $p,q$. Both have the same mass on $[p,q)$. So for every constant $c$ $L_g(H)-L_g(H')=L_f(H)-L_f(H')-2\int_p^q(H-H')(e-c)$, and
$$
\|H-f\|_{L^2(p,q)}\le\|H'-f\|_{L^2(p,q)}+2\|e-c\|_{L^2(p,q)}+\sqrt{\tau_n}. \tag{2.1}
$$
*Proof.* $H$ is within $\tau_n$ of optimal for $g-c$ on $[p,q)$. Hence $\|H-f\|\le\|H-(g-c)\|+\|e-c\|\le\|H'-(g-c)\|+\sqrt{\tau_n}+\|e-c\|$. $\square$
The same holds on a union of disjoint intervals of this kind, with one $c$ for each. **Only the oscillation of $e$ between knots matters.** With $c$ the mean of $e$,
$$
\|e-c\|_{L^2(p,q)}\le(q-p)\,\|e'\|_{L^2(p,q)}. \tag{2.2}
$$
This is why no rate for $e$ is needed under (P).

**Split.** Splitting a bin $[l,r)$ at $x$, with $a=x-l$, $b'=r-x$, $w=a+b'$, $z=A(x)-P_n[0,x)$, lowers $L_g$ by exactly
$$
2z\Delta_g-\frac{z^2w}{ab'},\qquad \Delta_g=\bar g_{[x,r)}-\bar g_{[l,x)}=\Delta_f+\Delta_e,\qquad|\Delta_e|\le\int_l^r|e'| . \tag{2.3}
$$
The last bound: $\Delta_e=\int e'k$ with $0\le k\le1$.

## 3. The good set and the blocks

All statements "almost surely" below concern the sample alone and hold for all curves or fits at once. The conditions on $g$ are then used along the given path. In the version in probability, the lemmas hold almost surely for the full sequence and are read along subsequences on which the conditions hold almost surely. $r_n$ and the sets $E_n$ below do not change with the subsequence. "In probability" for suprema means outer probability.

Take $G$, $f_0,g_0,e(h),h_1$ as in L, section 2 (one piece, $S_1=[0,1]$). So $G\subset(0,1)$ is compact, $f$ and $|f'|$ are bounded above and below on $G$, (2.1) of L holds uniformly on $G$, and $I_{[0,1]\setminus G}(f)$ is as small as we like.
$V_h$ is the closed $2h$-neighbourhood of $G$, and $V_0=V_{h_1}\subset(0,1)$. There $f_0/2\le f\le2/f_0$. $t=TF(x)$, $X=Z-u$ as in L, on all of $[0,1]$. Constants $C_G$ do not depend on $n,h,A$.

**Lemma 1 (short bins).** For fixed $h\le h_1$ almost surely for large $n$ every $H\in\mathcal H_n$ has knots in $[x+\frac h2,x+\frac{3h}2]$ and $[x-\frac{3h}2,x-\frac h2]$ for all $x\in G$. So bins that meet $G$ have length at most $3h$.

*Proof.* As Lemma 1 of L. The competitor there lowers $L_f$ by at least $cg_0^2h^3-C_h\|P_n-F\|_\infty^2$. All bins involved have length at least $h/20$, so $|H-H'|\le20/h$. By section 2 with $c=\bar e$ the change of $L_g$ differs by at most $\frac{40}h\|e-\bar e\|_2$. This tends to zero under (P) by (2.2), and under (P$'$). $\square$

So for a bin, or a part $P$ of a bin, that contains a point $x\in G$, (6.1) of L holds: for every cut of $P$, with $w=|P|$,
$$
\tfrac{g_0w}4\le|\Delta_f|\le C_Gw,\quad\text{with the sign of }f'(x). \tag{3.1}
$$

**Lemma 2 (gaps between knots).** Assume (P). Let $\gamma=g_0/32$, $\mathcal M$ the uncentred maximal function on $[0,1]$, $\mathcal B_n=\{\mathcal M|e'|>\gamma\}$. Then $|\mathcal B_n|\le C\|e'\|_1/\gamma\to0$. Almost surely, for every $r\ge1$ from a countable set,
$$
\limsup_n\sup_{H\in\mathcal H_n}\tfrac1T\bigl|\{t_0\in TF(G\setminus\mathcal B_n):\text{no knot in }(t_0,t_0+r]\text{ or none in }[t_0-r,t_0)\}\bigr|\le\pi(r)\le C_Gr^{-4}.
$$
*Proof.* Let $B=[l,r')$ be the bin of such a point $x_0$, $w=|B|\le3h_1$ and $\varsigma=(P_n-F)[l,\mathrm{mid})-\frac12(P_n-F)(B)$. At the midpoint $z=\frac{w\Delta_f}4-\varsigma$, so by (2.3) the gain is
$$
2\Bigl(\frac{w\Delta_f}4-\varsigma\Bigr)\Bigl(\Delta_g-\frac{\Delta_f}2+\frac{2\varsigma}w\Bigr).
$$
Since $x_0\notin\mathcal B_n$, $|\Delta_g-\Delta_f|\le\gamma w\le|\Delta_f|/8$. If $|\varsigma|\le w|\Delta_f|/32$ the gain is at least $2\cdot\frac7{32}\cdot\frac5{16}w\Delta_f^2\ge cg_0^2w^3$. As $w\ge c_G/T$ this exceeds $\tau_n$. So $|\varsigma|>g_0w^2/128$. In $t$ units, with $s$ the $t$-length of $B$,
$\operatorname{osc}_BZ\ge c_Gs^2$, $s\ge r$. So for some dyadic $2^k\ge r$ the oscillation of $Z$ on $[t_0-2^k,t_0+2^k]$ is at least $c_G4^k$. By the Poisson maximal inequality this has probability at most $C\exp\{-c_G\min(8^k,T4^k)\}$.
For $2^k\ge(\log n)^{2/5}$ it never happens, with summable failure (union over unit cells). For smaller $k$ the frequency in $t_0$ is within $2^{-4k}$ of its mean, by Hoeffding for $O(2^k)$ colours, with summable failure. Sum over $2^k\ge r$. $\square$

Under (P$'$) use instead Lemma 2 of L: by (2.1) with $c=0$ and $n\|e\|_2^2=o(T)$ the energy between the first and last knot in a component of $V_0$ is at most $\Lambda T$. As in step 3 of Proposition 5 of L, this gives the same bound with $\pi(r)=C_Gr^{-2}$, which suffices below. (Then put $\mathcal B_n=\emptyset$.)

**Roots and blocks.** Cut the components of $TF(V_0)$ into equal roots of length in $[\frac12,1]$. Let $A\ge16$ be a square. Group $A$ consecutive roots to a **block** (the last one of each component has up to $2A-1$). Its first and last $\sqrt A$ roots are its *end parts*.
A block is **good** for $H$ if both end parts contain a knot. Its *span* runs from its first to its last knot. Define $\bar u=u$ on the span, continued as a constant to the rest of the block, and $\bar u=0$ on other blocks. $\bar u$ may jump at ends of blocks.

**Lemma 3 (energy).** There is $\Lambda=\Lambda_G$, **independent of $A$**, with $\int_{TF(V_0)}(\bar u')^2dt\le\Lambda T$ almost surely for $n\ge n(A)$ and all $H\in\mathcal H_n$.

*Proof.* On a span compare with the partition formed by the root ends at $t$-distance at least $\frac12$ from both ends of the span. As $\sqrt A\ge4$ and good blocks have middle parts, spans have $t$-length at least $4$, so all new bins have $t$-length between $\frac12$ and $3$. The new cost times $n$ is at most $C_G\sum_J(T\int_J|f'|^2+\operatorname{osc}_J^2Z)$ over the roots near $J$. Summed over all roots this is at most $C_GT$ with summable failure.
By (2.1), (2.2), summed over spans, the rest is at most $Cn(C_GA/T)^2\|e'\|_2^2+Cn\tau_n=C_GA^2T\|e'\|_2^2+o(1)=o(T)$ (one comparison on the union of the spans), or $Cn\|e\|_2^2+o(1)=o(T)$ under (P$'$). Finally $\int(u')^2dt=n\int(H-f)^2/f$. $\square$

**Lemma 4 (most blocks are good).** Split the blocks as follows. $\mathcal K_1$: $G$ fills less than half of the outer half of one of the end parts. $\mathcal K_2$: not in $\mathcal K_1$, and $\mathcal B_n$ fills more than a quarter of one of these outer halves. $\mathcal K_3$: the other blocks that are not good. Then for fixed $A$, almost surely and uniformly in $H\in\mathcal H_n$:

* $\mathcal K_1$ is deterministic (it depends on $n,G,A$ only), $|G\cap\bigcup\mathcal K_1|\to0$, and the blocks of $\mathcal K_1$ inside $V_h$ have total length at most $C_G\sqrt A\,|V_h\setminus G|$,
* $\mathcal K_2$ has $o(T)$ roots, and $\mathcal K_3$ has at most $C_G\sqrt A\,\pi(\sqrt A/4)\,T+o(T)\le C_GA^{-1/2}T+o(T)$ roots.

*Proof.* The outer half has $t$-length at least $\sqrt A/4$. $\mathcal K_1$: for $x\in G$ in such a block, a set of proportion at least $c_A$ in the ball of radius $C_GA/T$ around $x$ lies outside $G$. The integral over $G$ of the average of $\mathbf 1_{G^c}$ on this ball tends to $\int_G\mathbf 1_{G^c}=0$. The last claim is clear, since each such block has at least $c\sqrt A$ of its at most $2A$ units outside $G$.
$\mathcal K_2$: $|\mathcal B_n|\to0$. $\mathcal K_3$: if the left end part has no knot, the points of $G\setminus\mathcal B_n$ in its outer half have no knot within $\sqrt A/4$ to the right, and they have measure at least $\sqrt A/16$. So Lemma 2 bounds the number of these blocks by $CT\pi(\sqrt A/4)/\sqrt A$. The right side is the same. With $\pi(r)\le Cr^{-2}$ the product is $CA^{-1/2}$. $\square$

## 4. Counting jumps in the tube

Let $\mathcal U_n$ be the curves on $TF(V_0)$ that are absolutely continuous on each root, **possibly with jumps at root ends**, with $\int(u')^2\le\Lambda T$. $\varepsilon=1/T$. $S_E(u)$ counts observations in $E$ with $-\varepsilon\le Z_--u_-\le0$, and $S^\beta_E$ those of them that are not $\beta$-robust.

**Lemma 5.** Almost surely, uniformly over $\mathcal U_n$, for rational $a,\beta$ and countably many sets:

1. $\limsup|T^{-2}S_V(u)-\frac1T\int_{TF(V)}\rho_a(Z-u)dt|\le C_\Lambda a^{1/14}$ for finite unions $V\subset V_0$ of intervals. $\limsup T^{-2}S^\beta_{V_0}(u)\le C_\Lambda\beta$.
2. $\limsup T^{-2}S_E(u)\le\Omega_G(|E|)$ for Borel $E\subset V_0$, $\Omega_G(0+)=0$. **If $E_n$ are deterministic Borel sets with $|E_n|\to0$, then $T^{-2}\sup_{\mathcal U_n}S_{E_n}(u)\to0$.** The null set depends on the sequence $(E_n)$. It is used for the sequences $G\cap\bigcup\mathcal K_1$ and $\{\mathcal Mr_n>g_0/16\}$, which depend on $(G,A)$ and on $G$, so for countably many. It would be false for sets chosen after the data.
3. $|\{y\in nF(V_0):|N(y)-y-Tu|\le r\}|\le C_\Lambda T^2r$ for all $r\ge1$, for large $n$ ($y=T^2t$).
4. For every rational $\delta>0$: $\limsup_nT^{-2}\sup S_{\bigcup\mathcal F}(u)\le C_\Lambda\delta^{3/8}$, the supremum over $\mathcal U_n$ and over **all** families $\mathcal F$ of at most $\delta T$ roots. $\mathcal F$ may depend on the data and on $u$.

*Proof.* Lemmas 3 and 4 of L are sums over the leaves of each root separately. Continuity across root ends is never used. This gives 1 and 3, and 2 for fixed $E$. In 1 the at most $C_V$ roots that contain an end of $V$ are negligible by 4.
*2 for $E_n$.* In the proof of Lemma 4(2) of L use Proposition 9 of L: on a cell $J$ of energy at most one $K_J=R_J\max(|D_J|,\varepsilon_J^2)^{1/13}$, $D_J$ the rescaled part of $TF(E_n)$. At fixed depth $j$, by Jensen, $n_j^{-1}\sum_J\mathbb EK_J^8\le C(C_G|E_n|+\varepsilon_j^2)^{8/13}\to0$. So all $\vartheta_j=0$ in Lemma 3 of L.
*Second proof, without Proposition 9.* Fix a rational $\delta>0$. For large $n$ $|E_n|\le\delta$, so by Markov at most $C_G\sqrt\delta\,n_j$ cells of depth $j$, a deterministic set of cells, have $|D_J|>\sqrt\delta$. On the others estimate (2) of compact-h1-counts.md applies, with the supremum over all sets $D$ of measure at most $\sqrt\delta$ outside the expectation. This is enough, since each $D_J$ is one deterministic set. So $\vartheta_j^8\le C_G\sqrt\delta+\varpi(\sqrt\delta)$ for every $\delta$, hence $\vartheta_j=0$.
*4.* Bisect the roots of $\mathcal F$ until the energy is at most one or the length is below $2T^{-2}$. At depth $j$ at most $C_\Lambda T\min(\delta2^j,1)$ leaves occur, each with at most $CT2^{-j/2}K_J$ counted jumps, and $\sum_JK_J^8\le CT2^j$ over all candidates, for all $j$ at once. By Hölder
$$
T^{-2}S\le C_\Lambda\sum_j2^{-j/2}\min(\delta2^j,1)^{7/8}2^{j/8}\le C_\Lambda\delta^{3/8}.\qquad\square
$$

**Proposition 6 (local limit).** Almost surely, for every sequence $H_n\in\mathcal H_n$ and rational $a$, with $\lambda_a(G)$ as in Proposition 5 of L and $X=Z-u$ (not $\bar u$),
$$
\frac1T\int_{TF(G)}\rho_a(X)\,dt\to\lambda_a(G),\qquad\lim_{a\to0}\lambda_a(G)=\kappa I_G(f).
$$
*Proof.* Follow L, with $x_0$ random of law $P(\cdot|G)$, $t_0=TF(x_0)$ and the path fixed. Steps 1 and 2 there concern the sample and $f$ only.

*Step 3.* Fix $R,r$. $\Pr(t_0+R\in TF(G\setminus\mathcal B_n))\to1$, by continuity of translations in $L^1$ and $|\mathcal B_n|\to0$. By Lemma 2 there is a knot $q\in[R,R+r]$ (relative to $t_0$) with probability at least $1-C_G\pi(r)-o(1)$, and also $p\in[-R-r,-R]$. Put $R'=R+r$ and
$$
\zeta=n\inf_c\|e-c\|^2_{L^2(\text{window of radius }R'\text{ around }x_0)}.
$$
Its mean over $x_0$ is at most $C_Gn(R'/T)^2\cdot\frac{R'}T\|e'\|_2^2=C_GR'^3\|e'\|_2^2\to0$ by (2.2), or at most $C_GR'n\|e\|_2^2/T\to0$ under (P$'$). So $\zeta\to0$ in probability.
By (2.1), with bins of $t$-length between one and two as competitor, the energy of $u$ on $[p,q]$ is bounded by $C_{G,R'}(1+\operatorname{osc}^2Z)+C_G(\zeta+n\tau_n)$. So $u^\circ$ is tight, locally uniformly and weakly in $H^1_{loc}$, and limit points of the set of knots are unbounded on both sides.

*Step 4.* Represent $(x_0,\gamma,Z^\circ,u^\circ,K^\circ,(\zeta_{R'})_{R'\in\mathbb N})$ along a subsequence with almost sure convergence. All $\zeta$ tend to $0$. The comparison with a finite partition $\pi$ becomes
$$
\bigl(nL_{f,[p_n,q_n]}(H_n)\bigr)^{1/2}\le\Bigl(n\sum_{\text{new }B}\Bigl\{\int_B(f-\bar f_B)^2+\frac{(P_n(B)-P(B))^2}{|B|}\Bigr\}\Bigr)^{1/2}+2\sqrt\zeta+\sqrt{n\tau_n}.
$$
The limit is the inequality of L. The rest of step 4 and step 5 are unchanged. $\square$

**Corollary 7.** Almost surely $\displaystyle\limsup_n\sup_{\mathcal H_n}|T^{-2}S_G(\bar u)-\kappa I_G(f)|\le\epsilon(A)$ with $\epsilon(A)\to0$ as $A\to\infty$.

*Proof.* $\bar u=u$ at $t_0$ unless $x_0$ lies in an end part or in a block that is not good. This has probability at most $C_GA^{-1/2}+o(1)$ by Lemma 4. As $0\le\rho_a\le C/a$, $\frac1T\int_{TF(G)}\rho_a(Z-\bar u)$ is within $C_GA^{-1/2}/a+o(1)$ of $\lambda_a(G)$.
By Lemma 5, for every $h$, $S_G=S_{V_h}-S_{V_h\setminus G}$ gives $\limsup|T^{-2}S_G(\bar u)-\frac1T\int_{TF(G)}\rho_a(Z-\bar u)|\le C_Ga^{1/14}+\Omega_G(|V_h\setminus G|)+C_G|V_h\setminus G|/a$. Let $h\to0$. Then take $a=A^{-1/4}$ (rounded to a rational). $\Lambda$ does not depend on $A$. $\square$

## 5. The number of bins outside the good part

$m_R$ counts occupied bins with first observation in $R$.

**Lemma 8.** Assume (P) or (P$'$).

* (a) For every fixed interval $R\subset[0,1]$ almost surely $\limsup_nn^{-2/3}\sup_{\mathcal H_n}m_R\le C_*I_R(f)$, $C_*$ absolute.
* (b) Almost surely for every rational $\delta>0$: $\limsup_nT^{-2}\sup m_{\bigcup\mathcal F}\le\omega_G(\delta)$, the supremum over $\mathcal H_n$ and all families $\mathcal F$ of at most $\delta T$ roots, $\omega_G(0+)=0$.

*Proof. One cell.* Let $J$ be an interval, $\lambda=nP(J)$, $v=P(J)/|J|$, $V_J=\operatorname{Var}_Jf$, and
$$
\Xi=\min_c\|e-c\|_{L^2(J)}+\sqrt{\tau_n}.
$$
*Claim.* If $\lambda>4$ and $n|J|V_J^2\le v$, then
$$
m_J\le Y_J+K_J\,n\sqrt{|J|}\;\Xi,\qquad \|Y_J\|_p\le C_p\sqrt\lambda,\quad\|K_J\|_p\le C_p, \tag{5.1}
$$
with $Y_J,K_J$ functions of the Poisson increments in $J$.

At most two bins cross the ends of $J$. The others lie between the first and last knot $p<q$ in $J$. There $v/2\le f\le2v$. Compare with one bin on $[p,q)$. In $z=nF$ let the span have length $s_0$, $W=N-z$, $u=nA-z$. By (2.1)
$$
\int(u')^2dz\le\frac{2n}v\int_p^q(H-f)^2\le C\Bigl(1+\frac{(\Delta W)^2}{s_0}+\frac{n\Xi^2}v\Bigr)=:E .
$$
On a window $U$ of length $s\ge1$ bisect cells of energy above one, down to length below two. At depth $i$ at most $C\min(2^i,1+E)$ leaves occur, each with at most $\sqrt{s2^{-i}}K$ occupied bins. By Hölder with fourth powers and the $2^i$ candidates the count is at most
$C\sum_i\sqrt{s2^{-i}}\min(2^i,1+E)^{3/4}2^{i/4}\Theta_U\le C\sqrt{s(1+E)}\,\Theta_U$, where $\Theta_U^4=\sup_i2^{-i}\sum K^4$ has all moments bounded, because the centered averages have $p$-norm $O(2^{-i/2})$.
Spans with $s_0\in(s/2,s]$, $s=\lambda2^{-j}\ge1$, lie in one of at most $2^j$ windows of length at most $2s$. The maximum of $\Theta_U$ over them has $p$-norm at most $C2^{j/p}$. Since $\sum_j2^{-j/2+j/p}<\infty$ for $p>2$, the part of $E$ without $\Xi$ gives $Y_J$, and the part with $\Xi$ gives $K_J\sqrt{\lambda n/v}\,\Xi=K_Jn\sqrt{|J|}\,\Xi$.
Spans with $s_0<1$ hold at most the maximal number of observations in two adjacent unit cells, of $p$-norm $C(1+\lambda)^{1/p}$. This proves (5.1).

*(a)* Let $A'\ge1$. Divide $R$ into $r$ equal parts $S$, with $q=P(S)$, $w=|S|$, $V=\operatorname{Var}_Sf$. Divide $S$ into $M_S=\max(\lceil(nw^2V^2/q)^{1/3}\rceil,\lceil wT/A'\rceil)$ equal pieces and bisect as in compact-h1-counts.md, section 1, until $\lambda_J\le4$ or $n|J|V_J^2\le v_J$. (Skip $q=0$.) The computation there gives
$$
\sum_J\sqrt{\lambda_J}\le C\bigl[\sqrt{M_Snq}+nwV/M_S\bigr]\le C\bigl[\sqrt{nq}+n^{2/3}(wqV)^{1/3}+n^{2/3}\sqrt{qw/A'}\bigr].
$$
Bound $m_J$ by $N(J)$ if $\lambda_J\le4$. The sum of these $N(J)$ and of the $Y_J$ is within $o(n^{2/3})$ of its Poisson mean, by Rosenthal as in Lemma 7 of L. As $\sum_S\sqrt{qw}\le1$, the last terms sum to at most $Cn^{2/3}/\sqrt{A'}$.
All cells have $|J|\le A'/T$, so $\sum_J|J|K_J^2\le C$ for large $n$ (Rosenthal, summable). Hence the terms with $\Xi$ contribute at most
$$
n\Bigl(\sum_J|J|K_J^2\Bigr)^{1/2}\Bigl(2\sum_J\min_c\|e-c\|_{L^2(J)}^2+\tfrac n2\tau_n\Bigr)^{1/2}\le Cn\cdot\frac{A'}T\|e'\|_2+Cn^{3/2}\sqrt{\tau_n}=o(n^{2/3})
$$
for fixed $A'$, and at most $Cn\|e\|_2+o(n^{2/3})=o(n^{2/3})$ under (P$'$). Let $n\to\infty$, then $A'\to\infty$, then $r\to\infty$ as in Lemma 7 of L.

*(b)* On a root $J\subset V_0$ $f$ is bounded above and below, and $|J|\le C_G/T$. The proof of the claim applies with the energy bound
$$
E\le C_G\Bigl(1+\tfrac{(\Delta W)^2}{s_0}+T\int_J|f'|^2+T\int_J|e'|^2+n\tau_n\Bigr)
$$
(with $n\|e\|^2_{L^2(J)}$ in place of $T\int_J|e'|^2$ under (P$'$)). It gives $m_J\le TK_J\bigl(1+T\int_J|f'|^2+T\int_J|e'|^2+n\tau_n\bigr)^{1/2}$ with $\|K_J\|_p\le C_{G,p}$.
By Cauchy–Schwarz over $\mathcal F$
$$
m_{\bigcup\mathcal F}\le T\Bigl(\sum_{\rm all}K_J^2\Bigr)^{1/2}C_G\Bigl(\delta T+T\!\int_{\bigcup\mathcal F}|f'|^2+o(T)\Bigr)^{1/2}\le C_GT^2\Bigl(\delta+\sup_{|D|\le C_G\delta}\int_D|f'|^2+o(1)\Bigr)^{1/2}.\qquad\square
$$

## 6. Proof of Theorem 1(a), (b)

**Upper bound.** Fix $A$ and $h\le h_1$. In a good block the occupied bins inside the span number at most $S(\bar u)$ of the span, since $m\le S$ bin by bin (mean-constant.md, section 2). At most two more start in the block. So
$$
m\le S_{V_h}(\bar u)+C\,T+m_{\bigcup\{\text{blocks in }V_h\text{ not good}\}}+m_{\text{rest}},
$$
where the rest is $[0,1]\setminus V_h$ and at most $C_h$ blocks at the ends of $V_h$. By Corollary 7, Lemmas 5, 4 and 8
$$
\limsup_n\sup_{\mathcal H_n}\frac m{T^2}\le\kappa I_G+\epsilon(A)+\Omega_G(|V_h\setminus G|)+\omega_G\bigl(C_G\sqrt A|V_h\setminus G|+C_GA^{-1/2}\bigr)+C_*I_{[0,1]\setminus G}(f).
$$
Let $h\to0$, then $A\to\infty$, then $I_{[0,1]\setminus G}\to0$.

**Robust crossings.** Let $\mathcal C$ be the set of observations at points of $G$, in spans of good blocks, that are $\beta$-robust crossings of $X=Z-u$ and lie in bins of height at most $C_0=4/f_0+2$. Then
$$
\liminf_n\inf_{\mathcal H_n}T^{-2}\#\mathcal C\ \ge\ \kappa I_G-\epsilon'(A)-C_G\beta,\qquad\epsilon'(A)\to0. \tag{6.1}
$$
Indeed start from $S_G(\bar u)$. Subtract the jumps in $G\cap\bigcup\mathcal K_1$, a deterministic set of measure $\to0$ (Lemma 5(2)). Subtract those in $\mathcal K_2$, $\mathcal K_3$ and all end parts, at most $C_GA^{-1/2}T+o(T)$ roots (Lemma 5(4)). Subtract $S^\beta_{V_0}(\bar u)$.
Bins of height above $C_0$ in spans hold $O_G(T)$ observations, by Lemma 3 as in L, section 6.

**$m^+$.** Between two robust crossings in one bin $X$ falls continuously through zero. A knot there leaves $H$ unchanged as a function. Insert such knots until each bin has at most one element of $\mathcal C$. The result is in $\mathcal H_n$ and has at least $\#\mathcal C$ occupied bins. With (6.1), $\beta\to0$, $A\to\infty$, $G\uparrow$ this proves (a).

**$m^-$ under (D).** Let $H\in\mathcal H_n$ and let a bin contain $\rho\ge2$ elements $x_1<\dots<x_\rho$ of $\mathcal C$. Take zeros $p_i\in(x_i,x_{i+1})$ of $X$ and insert $p_2,p_4,\dots,p_{2(\lfloor\rho/2\rfloor-1)}$ at no cost (nothing for $\rho\le3$), so that $\lfloor\rho/2\rfloor$ **pieces** $P$ arise, each containing $x_{2i+1},x_{2i+2}$ strictly inside. The last piece ends at the end of the bin.
As in mean-constant.md, section 2, there is a point in $P$ between these two crossings with $|z|=\kappa_0n^{-2}$, $z$ of the sign of $f'(x_{2i+1})$, and $a,b'\ge\beta/(2C_0n)$. Let $\kappa_0=g_0\beta^2/(32C_0^2)$. By (3.1) and (2.3), if $|\Delta_e|\le g_0w/8$ the split gains at least
$$
|z|w\Bigl(\frac{g_0}4-\frac{|z|}{ab'}\Bigr)\ge\frac{g_0}8|z|w\ge c_G\beta^3n^{-3}.
$$
Gains in different pieces add up. So at most $C_G\beta^{-3}n^3\tau_n=o(T^2)$ pieces are of this kind. Every other piece has $\int_P|e'|\ge|\Delta_e|>g_0w/8$. By (D) it is of one of three kinds.

1. $|P|\ge n^{-1/3}$. At most $T$ pieces.
2. $\int_Pr_n>g_0w/16$. Then $P\subset E_n=\{\mathcal Mr_n>g_0/16\}$, a **deterministic** set with $|E_n|\le C\int r_n/g_0\to0$. $P$ contains a jump counted in $S_{E_n\cap V_0}(\bar u)$, so by Lemma 5(2) there are $o(T^2)$ of them.
3. $|P|<n^{-1/3}$ and $\int_P\nu_n>g_0w/16$. Then some $y\in P$ has $\nu_n(y)>g_0/16$, so $P\subset B_n=\bigcup\{[y-n^{-1/3},y+n^{-1/3}]\cap[0,1]:\nu_n(y)>g_0/16\}$. By (D) $|B_n|\to0$. $B_n$ depends on the data, but it is a union of intervals of length at least $n^{-1/3}$. So it meets at most $C_GT|B_n|=o(T)$ roots. By Lemma 5(4) there are $o(T^2)$ such pieces.

Hence $\sum_{\rm bins}(\rho-1)_+\le2\,\#\{\text{pieces}\}=o(T^2)$ and $m\ge\#\mathcal C-o(T^2)$. Use (6.1), then $\beta\to0$, $A\to\infty$, $G\uparrow$. $\blacksquare$

## 7. Proof of Theorem 1(c)

Use L, section 7, inside the spans of the good blocks in $V_h$. $B(y)=y+Tu$, $b_0=\lceil(\log n)^8\rceil$, $\delta=1/b_0$. Cut $nF(V_h)$ into small blocks of length $b_0$. $m^\circ,D_k^\circ$ count occupied bins with both ends in the same span. $S^\circ\le S_{V_h}(\bar u)$ counts observations in spans with $-1\le N_--B\le0$.

* *Bad* small blocks, $\operatorname{osc}(Tu)>\delta$ inside a span: at most $\Lambda Tb_0/\delta^2$ by Lemma 3. *End* small blocks, those that contain an end of a span: at most $CT$. All of these hold at most $Cb_0$ counts each.
* *Active* small blocks number at most $j_n=CT+C_GT^2(\log n)^{-7/2}$ by Lemma 5(3).
* On an active block compare the set of counts at knots with the deterministic list $R_{J,\theta}$. Lemma 3 of B applies except for forced contact. So the difference is at most $2+\Delta_n$ per block, $\Delta_n=C(b_0\delta+\log n)$, plus **failures**: places $y^*$ without observation in the interior of a bin between two knots of one span, where $B(y^*)=N(y^*)=c$ and $B$ is strictly increasing.

**Failures number at most $S^\circ-m^\circ$.** The bin of a failure is occupied, since $B$ rises on it. Let an occupied bin have $q$ interior contacts. $N-B$ is zero at the left end, decreases strictly between observations and tends to zero from above at the right end.
It is negative just after a contact and positive just before one. So each of the $q+1$ intervals between contacts contains an observation that takes $N-B$ from a value in $(-1,0]$ to a positive one. Hence the bin has at least $q+1$ jumps in $S^\circ$. $B$ is nondecreasing on a span, so failures with different $c$, or in different blocks, have different contacts. **No optimality is used.** $\square$

So, exactly as (7.2) of B and the end of section 7 of L, uniformly in $k\le n$,
$$
|D_k^\circ-p_km^\circ|\le C\Bigl\{\frac{\Lambda Tb_0^2}{\delta^2}+Tb_0+j_n(1+\Delta_n)+\sqrt{j_n\log n\,(S^\circ+j_n(1+\Delta_n))}+(S^\circ-m^\circ)\Bigr\}.
$$
All terms but the last are $o(T^2)$. Let $m/T^2\to\kappa I$. As in section 6, $\limsup T^{-2}(m-m^\circ)\le\eta:=\omega_G(\cdot)+C_*I_{[0,1]\setminus G}$, with the same argument of $\omega_G$, and $\limsup T^{-2}S^\circ\le\kappa I_G+\epsilon(A)+\Omega_G(|V_h\setminus G|)$. So
$$
\limsup_nT^{-2}(S^\circ-m^\circ)\le\kappa I_G-\kappa I+\epsilon(A)+\Omega_G(|V_h\setminus G|)+\eta .
$$
The right side tends to a limit $\le0$ as $h\to0$, $A\to\infty$, $G\uparrow$. Total variation follows by (7.3) of B. $\blacksquare$

The same proof gives independence of consecutive bins, as in L.

## 8. Proofs of Theorems 2 to 5

**Theorem 2.** Let $\varphi_b$ be the $N(0,b^2)$ density and $\tilde f$ the even, $2$-periodic extension of $f$. Then $g(y)=\frac1n\sum_ik_b(y,X_i)$, $k_b(y,x)=\sum_j[\varphi_b(y-x-2j)+\varphi_b(y+x-2j)]$, $\int g=1$ and $\mathbb Eg=\varphi_b*\tilde f$.

*Bias.* $\tilde f$ is locally in $H^1$, so $(\mathbb Eg)'=\varphi_b*\tilde f'$. Let $r_n=\sup_{b'\le b_2}|\varphi_{b'}*\tilde f'-f'|$ on $[0,1]$. For continuous periodic $\psi$, $r_n\le C\mathcal M(\tilde f'-\psi)+|\tilde f'-\psi|+\sup_{b'\le b_2}|\varphi_{b'}*\psi-\psi|$. $\mathcal M$ is bounded on $L^2$ and $\psi$ can be taken close to $\tilde f'$ in $L^2$. So $\|r_n\|_2\to0$.
The wrong slope in the strips of width $b$ at the ends is contained in $r_n$.

*Noise.* $\nu_b=g_b'-(\mathbb Eg_b)'$. For $D\in\{1,b\partial_y,b\partial_b,b^2\partial_y\partial_b\}$, $\mathbb E(D\nu_b(y))^2\le C\|f\|_\infty/(nb^3)$. The Sobolev inequality on rectangles $I\times[b',2b']$, $|I|=b'$, summed over dyadic $b'$, gives
$$
\mathbb E\int_0^1\sup_{b\in[b_1,b_2]}\sup_{|y-x|\le b_1}\nu_b(y)^2dx\le\frac{C\|f\|_\infty}{nb_1^3}\to0 . \tag{8.1}
$$
As $b_1\ge n^{-1/3}$ for large $n$, this proves (P) and (D) in probability, uniformly in $b$, with $\nu_n=\sup_b|\nu_b|$ and the same $r_n$ for all $b$. Theorem 1 allows $g$ to depend on the data in any way, so it covers every choice of $b$.

*Almost surely, uniformly over $[b_1,b_2]$.* (For (a) take $b_1=b_2=b$.) The means tend to zero by (8.1), so only deviations by a *fixed* $t>0$ must be excluded.

(D): Let $\Theta=\int_0^1\min(1,\sup_b\sup_{|y-x|\le n^{-1/3}}|\nu_b(y)|)dx$. As $|\varphi_b'(d)|\le C\min(b^{-2},d^{-2})$, $\sup_{b\ge b_1}|\partial_yk_b(y,x)|\le C\min(b_1^{-2},d^{-2})$ at distance $d$ from $x$ or its nearest image. Its integral over $y$, also after the supremum over windows of length $n^{-1/3}\le b_1$, is at most $C/b_1$. So one observation changes $\Theta$ by at most $C/(nb_1)$. McDiarmid's inequality gives $\Pr(\Theta>\mathbb E\Theta+t)\le\exp(-ct^2nb_1^2)\le\exp(-ct^2n^{1/3})$.

(P): $\sup_b\|\nu_b\|_2$ is the supremum of $(P_n-P)\,x\mapsto\int h(y)\partial_yk_b(y,x)dy$ over $b\in[b_1,b_2]$ and $\|h\|_2\le1$. By continuity a countable set of $(h,b)$ suffices. The variances are at most $\sigma^2=C\|f\|_\infty b_1^{-2}$ (Young, $\|\varphi_b'\|_1\le C/b$), the envelope is $U=Cb_1^{-3/2}$, and the mean is $E\le C(nb_1^3)^{-1/2}$ by (8.1).
In Bousquet's inequality the variance proxy is $\sigma^2+2UE$. Here $UE\le Cb_1^{-3/2}(nb_1^3)^{-1/2}\le Cb_1^{-2}$, so
$$
\Pr\bigl(\sup_b\|\nu_b\|_2>E+t\bigr)\le\exp\{-c_f\min(nb_1^2t^2,\ nb_1^{3/2}t)\}\le\exp(-c_{f,t}n^{1/3}).
$$
Both are summable, also when $nb_1^3$ grows more slowly than $\log n$. This is (a) and (b).

*(c)* $f'\in H^\alpha(0,1)$ with $0<\alpha<\min(s-1,\frac12)$. The odd extension is bounded on $H^\alpha$ for $\alpha<\frac12$. So $\|\varphi_b*\tilde f-\tilde f\|_2\le Cb^{1+\alpha}$ and $\mathbb E\|g-f\|_2^2\le C(b^{2+2\alpha}+\frac1{nb})=o(n^{-2/3})$. By the triangle inequality $\sqrt{L_f(H)}\le\sqrt{L_*}+2\|g-f\|_2+\sqrt{\tau_n}$ for $H\in\mathcal H_n$, over all partitions as well as on a grid. This gives (i) ([note-pilot.md](note-pilot.md), refereed for the reflected case in [main-referee.md](../reviews/main-referee.md), Part 2). $\blacksquare$

**Theorem 3(a).** Let $c_0=f'(0)>0$ (the other sign is the same), $\eta=0.15$. On $[0,\eta b]$ $(\mathbb Eg)'\le c_0(2\Phi(\eta)-1)+o(1)<c_0/8$, since $2\Phi(0.15)-1=0.1192$. The noise satisfies $\int_0^{\eta b}|\nu|=O_P(b(nb^3)^{-1/2})=o_P(b)$.
Let $H\in\mathcal H_n$ and let $p$ be its last knot in $[0,\eta b]$. Suppose $p>0$ and merge $[0,p)$ to one bin. Write $H-\bar H=\Phi_c+\xi_c$ on $[0,p)$, $\Phi_c$ the centered step function of bin means of $f$, $\xi_c$ the centered noise. The loss $L_g$ changes by
$$
-\|H-\bar H\|^2+2\langle H-\bar H,g\rangle\le-\|\Phi_c\|^2+2\langle\Phi_c,g\rangle+2\langle\xi_c,g-\Phi_c\rangle .
$$

* $\Psi(x)=-\int_0^x\Phi_c\ge0$, as $\Phi_c$ increases. $\langle\Phi_c,g\rangle=\int\Psi g'$ and $\|\Phi_c\|^2=\langle\Phi_c,f\rangle=\int\Psi f'\ge(1-o(1))c_0\int\Psi$. $\Psi\le Cb^2$. So $2\langle\Phi_c,g\rangle\le(\frac14+o(1))\|\Phi_c\|^2+o_P(b^3)$.
* The primitive of $\xi_c$ is at most $2\sup_{[0,\eta b]}|P_n-F|=O_P(\sqrt{b/n})$, and $g$ and $\Phi_c$ have variation $O_P(b)$. So the last term is $O_P(b\sqrt{b/n})=o_P(b^3)$, as $nb^3\to\infty$.

The change is at least $-\tau_n$, so $\|\Phi_c\|^2=o_P(b^3)$ and $\int_0^p(H-f)^2\ge\int_0^p(f-\bar f)^2-\|\Phi_c\|^2\ge\frac{c_0^2p^3}{13}-o_P(b^3)$. The next bin covers $[p,\eta b)$ and costs at least $\frac{c_0^2}{13}(\eta b-p)^3$. The sum is at least $c_fb^3$. All bounds are uniform in $H$. Only $b\to0$ and $nb^3\to\infty$ were used ($\tau_n=o(b^3)$ too, as $b^3\gg n^{-1}$). $\square$

**Theorem 3(b).** Fix $\delta\in(0,1)$. For large $n$, $0.15b<\delta$. On $[\delta,1]$ tile by blocks of length $An^{-1/3}$ and cut every bin at the block ends. The sum of the *free* block optima of [sharp-honest-oracle.md](sharp-honest-oracle.md), section 1, is a lower bound for $\int_\delta^1(H-f)^2$ for **every** histogram with empirical masses, whatever its bins do at $\delta$. So
$$
\liminf_nn^{2/3}\,\mathbb E\inf_H\int_\delta^1(H-f)^2\ge C\int_\delta^1(f|f'|)^{2/3},
$$
by the lower half of the oracle theorem (for $f\in H^1$: main-referee.md, Part 2). Add $n^{2/3}\mathbb E\inf_{\mathcal H_n}\int_0^{0.15b}(H-f)^2\ge(1-o(1))c_fn^{2/3}b^3$ from (a), and let $\delta\to0$. $\square$

**Theorem 3(c).** If $n^{2/9}b\not\to0$, then $n^{2/3}b^3$ stays above a positive constant along a subsequence, and (b) along it contradicts (i).

Conversely let $b=o(n^{-2/9})$. Let $q$ be a quadratic polynomial with $q'=f'$ at $0$ and $1$. $f-q$ has a periodic even extension in $H^2$, with bias $O(b^2)$ in $L^2$. $\tilde q$ is Lipschitz and piecewise quadratic with kinks at the integers, so its bias is at most $C(b^2+be^{-d^2/4b^2})$ at distance $d$ from the ends, with $L^2$ norm $O(b^2+b^{3/2})$. So $\mathbb E\|g-f\|_2^2\le C(b^3+\frac1{nb})=o(n^{-2/3})$, and (i) follows as in Theorem 2(c). $\blacksquare$

**What the fit looks like near the end.** With probability tending to one a bin of length at least $\frac\eta4b$ starts in $[0,\frac\eta3b)$, for every $H\in\mathcal H_n$.
*Proof.* Let $p$ be as in the proof of (a). If $p<\frac\eta3b$, the next bin covers $[p,\eta b)$. If $p\ge\frac\eta3b$, let $w_i$ be the bin lengths in $[0,p)$. Then $\frac{c_0^2}{12}(p^3-\sum w_i^3)\le\|\Phi_c\|^2+o_P(b^3)=o_P(b^3)$, so one bin fills $[0,p)$ up to $o_P(b)$. $\square$
It costs a multiple of $b^3$ in loss, which is $n^{-3/5}$ for $b=cn^{-1/5}$. The share of bins lost is only $O(b)$. A pilot with the correct slope at the ends removes the problem.

**It is in general not the first bin.** If $f(0)>0$, then for every $\varepsilon>0$ the first bin is shorter than $\varepsilon b$ with probability tending to one, for all $H\in\mathcal H_n$ at once.
*Proof.* Let $f'(0)>0$ and let the first bin be $[0,r)$, $r\ge\varepsilon b$. By Lemma 1 $r\to0$. For $x\asymp1/n$ the bias part of $\Delta_g$ is at least $c\min(r^2/b,r)\ge c\varepsilon r$. The noise part is at most $\int_0^r|\nu|$. This is $o_P(r)$, uniformly in $r\ge\varepsilon b$: on $[0,2^jb]$ the average of $\nu^2$ has mean $O(1/(nb^3))$ and variance $O(2^{-j}(nb^3)^{-2})$, so Chebyshev can be summed over $j$. So $\Delta_g\ge c_\varepsilon b$. Also $\Delta_g\to0$, as $r\to0$.
The slope $H_0$ of $A$ is $(1+o_P(1))f(0)$, uniformly in $r$. So $nz(y/n)$, $z=A-P_n[0,\cdot)$, is close to $f(0)y$ minus a Poisson process of rate $f(0)$, which is recurrent. With probability close to one it passes continuously from negative to positive at some $y_0\in[1/K,K]$. Just to the right of $x_0=y_0/n$ the split gain (2.3) is about $2z\Delta_g-z^2/x_0$. At $z=\Delta_gx_0$ it is about $\Delta_g^2x_0\ge c_{\varepsilon,K}\,b^2/n\gg n^{-5/3}$.
This $z$ is reached within a distance $O(\Delta_g/n)=o(1/n)$, with probability tending to one before the next observation. So the gain exceeds $\tau_n$, a contradiction. If $f'(0)<0$, use the points just left of $x_0$, where $z<0$. $\square$
So there are a few very short bins first, then the long one.

**Theorem 4(a).** Take $G$ compact with $I_G(f)$ close to $I(f)$ (or large). Lemmas 1 to 5, Proposition 6, Corollary 7 and the last two parts of section 6 are local: $V_0$ is bounded and (2.1) is used between knots at $O(1)$ distance.
In Lemma 1 the bin that is cut may be long or unbounded. Then $\|H-H'\|_{L^2(\mathbb R)}\le C_h$ still holds, and $\|e\|_{L^2(\mathbb R)}\to0$ almost surely: $\|\varphi_b*f-f\|_2\to0$, $\mathbb E\|g-\mathbb Eg\|_2\le C(nb)^{-1/2}$, one observation changes $\|g-\mathbb Eg\|_2$ by at most $C/(n\sqrt b)$, and McDiarmid gives $\exp(-ct^2nb)$. Lemma 8 is not needed for the lower bound. $(\mathbb Eg)'=\varphi_b*f'\to f'$ in $L^2(\mathbb R)$. The noise is treated as above on a bounded interval. $\square$

**Theorem 4(b).** Let $\varrho=b\sqrt{8\log n}$. A $N(0,b^2)$ variable exceeds $\varrho$ in absolute value with probability at most $2n^{-4}$. Let $x_n=(n\varrho)^{1/(1+\alpha)}(\log n)^5$ and $q=\lceil(\log n)^2\rceil$. Call an observation *isolated* if no other one is within $4\varrho$.
With probability tending to one:

* The number $N_*$ of observations beyond $2x_n$ is at least $cnx_n^{-\alpha}=n^{1-\frac{2\alpha}{3(1+\alpha)}}/(\log n)^C$.
* Beyond $x_n$ an observation is not isolated with probability at most $Cnf\varrho\le C(\log n)^{-5}$, and a window of length $2\varrho$ there holds at most $\log n$ observations. Divide the observations beyond $2x_n$, in order, into groups of $q$. By Markov at least half of the groups consist of isolated observations.
* $\sup_x|P_n(-\infty,x]-\int_{-\infty}^xg|\le C\sqrt{\varrho\log n/n}+Cb^2\le n^{-2/3}(\log n)^C$.

*Claim: no bin $B=[l,r)$ of a fit in $\mathcal H_n$ (only $\tau_n=o(1/(n^2\varrho))$ is needed, which is weaker than $o(n^{-7/3})$) contains a whole group of isolated observations.* Then each such group has two neighbours in different bins, so $m\ge cN_*/q$.

*Proof.* Let $H_0$ be the height of $B$. For the middle third of the group cut out the bins $J_i=[X_i-\varrho,X_i+\varrho)$ and the empty bins $E_i$ between them, $|E_i|\ge2\varrho$. $B_1,B_2$ are the remaining parts of $B$ on the left and on the right. On a new bin $J$ of height $H_J$ the loss $L_g$ changes by exactly
$$
-|J|(H_J-H_0)^2+2(H_J-H_0)\Bigl(P_n(J)-\int_Jg\Bigr).
$$
For $J_i,E_i$ the last factor is $O(n^{-4})$, since all ends are at distance at least $\varrho$ from every observation. $J_i$ and $E_i$ together give at most $-2\varrho[(H_J-H_0)^2+H_0^2]\le-\varrho H_J^2=-\frac1{4n^2\varrho}$, up to a negligible error. The sum is at most $-\frac q{13n^2\varrho}$.
$B_1$ gives at most $\delta_l^2/|B_1|$ with $\delta_l=|P_n(B_1)-\int_{B_1}g|$. Only the end $l$ contributes to $\delta_l$.

* If $l\ge x_n$ then $\delta_l\le2\log n/n$ and $|B_1|\ge\frac q3\cdot4\varrho-O(\varrho)$, so the cost is at most $C/(n^2\varrho)$.
* If $l<x_n$ then $\delta_l\le n^{-2/3}(\log n)^C$ and $|B_1|\ge x_n$. The cost is at most $n^{-\frac43-\frac2{3(1+\alpha)}}(\log n)^C$. This is $o(n^{-5/3-\epsilon})$ for some $\epsilon>0$, because $\alpha<1$, while $1/(n^2\varrho)=n^{-5/3}(\log n)^{-C}$.

$B_2$ is like the first case. ($r\ge x_n$, and it may lie beyond all observations.) As $q\to\infty$ the total is below $-\tau_n$. Contradiction. $\square$

*Meaning.* In the far tail the kernel estimate is a sum of separate bumps, and the rule gives each its own bin. This happens where $nfb\lesssim1$, and there are $n^{1-2\alpha/(3(1+\alpha))}$ such observations up to logarithms. The risk is not affected, by the triangle inequality.

**Theorem 4(c).** On $[-M,M]$ the proof of Theorem 1 applies: knots at $\pm M$ are given, fits have equal masses between them, $f$ restricted to $[-M,M]$ is $H^1$, and all probability is done in the Poisson model in $nF$. That $\int_{-M}^Mf<1$ plays no role. (P) and (D) hold on $[-M,M]$ as in (a).
Outside, the cells up to $D$ number at most $2n^{1/2}+2$. For $C_1>1/\delta$ we have $\sum_n\Pr(|X_n|>n^{C_1})\le\mathbb E|X|^\delta\sum_nn^{-C_1\delta}<\infty$, so almost surely $\max_{i\le n}|X_i|\le n^{C_1}$ for large $n$. So only $O(\log n)$ shells are occupied, with at most $C\sqrt n+O(\log n)$ cells. In all this is $O(\sqrt n)=o(n^{2/3})$ occupied cells. This gives both limits for fixed $M$. Let $N(M)$ be such that for $n\ge N(M)$ all errors are below $1/M$ with probability at least $1-1/M$, and take $M_n=\max\{M\le n^{1/12}:N(M)\le n\}$. Also $I_{[-M,M]}\to I(f)$.

*Risk.* On $[-M,M]$ the triangle inequality and $\mathbb E\|g-f\|_2^2=o(n^{-2/3})$ give the sharp constant for $[-M,M]$. Cells of width $n^{-1/3}$ cost at most $Cn^{-2/3}\int_{|x|>M}(|f'|^2+f)$. In a shell $S_j$ of length $\ell_j=2^jD$ with $N_j$ cells monotonicity gives $f\le2P(S_{j-1})/\ell_j$ ($S_{-1}$ is the interval of length $D/2$ before the first shell), so
$$
\text{bias}\le\frac{\ell_j}{N_j}\Bigl(\frac{2P(S_{j-1})}{\ell_j}\Bigr)^2\le\frac{4P(S_{j-1})^2(j+1)^2}{2^jD\sqrt n},\qquad\text{noise}\le\frac{N_jP(S_j)}{n\ell_j}\le\frac{2P(S_j)}{2^jD\sqrt n}.
$$
As $D\sqrt n=n^{2/3}$ and $P(|X|>D/2)\to0$, the sum is $o(n^{-2/3})$. The lower bound is the oracle risk. No moment is used for the risk. $\blacksquare$

**Remark 1 (the moment is needed, and how to avoid it).** The shells go on for all $j$, and from $j\approx n^{1/4}$ on each has one cell. If $f=c/(x\log^px)$ far out, $1<p<\frac32$, then $P(S_j)\asymp j^{-p}$ for large $j$, and about $n^{1/p}\gg n^{2/3}$ shells are occupied. The same happens for the densities of GD, Proposition 4, where $I(f)<\infty$.
*Version without a moment.* Let $J=\lceil\log_2n\rceil$. Use the shells for $j<J$, and then on each side **one** cell from $2^JD\ge n$ to beyond $\max|X_i|$, at least $2^JD$ long. Now there are $O(\sqrt n)$ outer cells for every sample. The last cells have $H\le1/n$, so $\int H^2\le1/n$ there. For monotone tails $f(x)\le C/|x|$, so $\int_{|x|\ge n}f^2\le C/n$. The extra loss is $O(1/n)$.
So with this rule Theorem 4(c) holds for all $f\in H^1(\mathbb R)$ with $0<I(f)<\infty$, and its last sentence for all of them with monotone tails.

**Remark 2 (can $M_n$ be universal?).** Not for the rule of Remark 1 without a moment. *For every fixed sequence $M_n\to\infty$ there is $f\in H^1(\mathbb R)$ with monotone tails and $I(f)<\infty$ such that $m^-/n^{2/3}$ is unbounded in probability.*
*Proof* (report B, section 3, checked). Let $f_0$ have tails $c/(x\log^px)$, $1<p<\frac32$, so $I(f_0)=\infty$. Let $f^{(1)}=f_0$, $J_1$ large. Given $f^{(k)}$, equal to $f_0$ beyond $2^{J_k}$, we have $I(f^{(k)})=\infty$. The bound 4(a), which is local, on $[-R,R]$ for each $R$, gives $n_k$ with $m^-\ge kn_k^{2/3}$ with probability at least $1-\frac1k$ under $f^{(k)}$.
Then choose $J_{k+1}>J_k$ and replace $f_0$ between $2^{J_k}$ and $2^{J_{k+1}}$ by a smooth decreasing staircase with the same mass in each shell and total steep length $2^{-j/2}$ in shell $j$. The height drops there by at most $C2^{-j}$, so the shell costs $I\le C(2^{-j/2})^{2/3}(2^{-2j})^{1/3}=C2^{-j}$ and $\int|f'|^2\le C2^{-3j/2}$, **whatever the number of steps**.
With enough steps in this and all later stages the limit $f$ has $\|f-f^{(k)}\|_1\le1/(kn_k)$ for all $k$. The rule sees only the data, so the probability at $n_k$ changes by at most $1/k$. $\square$
The proof uses of the rule only that it depends on the data alone and that $m/n^{2/3}\to\infty$ in probability when $I=\infty$. So no data-only rule has $m/n^{2/3}\to\kappa I(f)$ in probability for all these $f$, with $I=\infty$ allowed.
Under $\mathbb E|X|^\delta<\infty$ this example does not apply, because $I(f)<\infty$ for all monotone tails. A universal $M_n$ is then open (section 10).

**Theorem 5.** *Idea.* Where $b$ is far below the local bin length, the slope of $g$ is noise of size $\gamma$ below. This looks like an oracle problem whose own bin length is $b$, so there are about $\sqrt{nfb}$ bins per length $b$.
$g$ depends on the sample. To separate the two, tilt $f$ by a large multiple of the noise. This changes probabilities by a bounded factor only. Under the tilted law the slope of $g$ is essentially deterministic.

*Setting.* Let $x\in[n^{0.01},n^{0.3}]$, $f_0=f(x)$, $N=nf_0b\ge n^{0.05}$ and $\gamma=(f_0/(nb^3))^{1/2}$, so $\gamma b/f_0=N^{-1/2}$. For large $n$ $|f'|\le Cx^{-3}=o(\gamma)$ near $x$, since $\gamma\ge cx^{-1}(\log en)^{-3a/2}$. For the local events use the Poisson model (sample size Poisson$(n)$). They are combined by a Chernoff bound with failure probability $\exp(-n^c)$, so going back to the sample costs a harmless factor $C\sqrt n$. The global bounds on $\zeta$ below are for the sample itself.
In $g$ drop kernel values at distance above $\varrho=b\sqrt{20\log n}$. Normalize the truncated kernel to mass one, so that $\zeta$ is local. The error is at most $n^{-8}$, also in $g'$.

*Tilt.* Let $\lambda$ be a large constant, $K=\lambda$, and $\theta$ odd with $\theta(s)=s$ on $[0,K]$, $2K-s$ on $[K,2K]$, $0$ beyond. Put $f^\lambda=f+\lambda\gamma b\,\theta((\cdot-x)/b)$. It is positive, since $\lambda K\gamma b=o(f_0)$, and has the same mass. With $\Pr_\lambda$ for the law under $f^\lambda$
$$
\mathbb E\Bigl(\frac{d\Pr_\lambda}{d\Pr}\Bigr)^2=\exp\Bigl(n\int\frac{(f^\lambda-f)^2}f\Bigr)\le\exp(C\lambda^2K^3),\qquad\text{since }n\gamma^2b^3/f_0=1 .
$$
By Cauchy–Schwarz $\Pr_\lambda(\mathcal E)\ge\frac12$ implies $\Pr(\mathcal E)\ge p_\lambda>0$, with $p_\lambda$ independent of $n$ and $x$.

*The pilot under $\Pr_\lambda$.* Let $J=[x-b,x+b]$. The mean of $g'$ on $J$ is $\lambda\gamma(1+O(e^{-cK^2}))+o(\gamma)$. The noise of $g$ and $g'$ has variance at most $C\gamma^2b^2$ and $C\gamma^2$. So there is $B$, **independent of $\lambda$**, such that with probability at least $0.99$
$$
|g'-\lambda\gamma|\le B\gamma,\qquad|g-f^\lambda|\le B\gamma b\quad\text{on }J. \tag{8.2}
$$
Let $\zeta(y)=P_n(-\infty,y)-\int_{-\infty}^yg$. Enlarging $B$, also with probability at least $0.99$
$$
|\zeta(y)+\tfrac12\lambda\gamma b^2|\le\sqrt{f_0b/n}\,\bigl[B(1+\log_2^+\tfrac{|y-x|}b)+C\lambda\mathbf 1_{\{|y-x|\ge Kb/2\}}\bigr]\quad\text{for }|y-x|\le b\log^2n, \tag{8.3}
$$
since $\zeta$ is a difference of values of $P_n-P$ averaged at distance $b$, plus the bias of the tilt. With $\Theta=\int\theta$ this bias is $\lambda\gamma b^2(\Theta-\varphi_1*\Theta)$, at most $C\lambda\gamma b^2=C\lambda\sqrt{f_0b/n}$. For $|y-x|<Kb/2$ it equals $-\frac12\lambda\gamma b^2$ up to an exponentially small term, because $\Theta(s)=\frac{s^2}2+$ const there. Below only increments $\zeta(R)$ enter, so the constant cancels if both ends of $R$ are that close to $x$. Otherwise $|R|\ge(\frac K2-1)b$, and the term with $C\lambda$ covers it.
Moreover, with probability tending to one for all $x$ at once: $\zeta(y)^2\le Cf_0b\log n/n$ for all $y\ge x/2$, and $\zeta(y)^2\le C(b\log n/n+b^4)$ for all $y$. This is used under the original law only.

*Step 1: bins meeting the middle half $J'$ of $J$ stay inside $J$.* Otherwise $[l,r)$ contains an interval $Q\subset J$ of length at least $b/8$ at distance at least $b/8$ from $l$ and $r$, or with one end at a knot. Cut out $Q$ and divide it into a fixed number of equal bins. By (2) of GD, for $g$ and $\zeta$ in place of $f$ and $P_n-F$, $nL_g$ falls by at least
$$
f_0\bigl\{c\lambda^2-CB^2\bigr\}-n\sum_{\text{remaining parts }R}\zeta(R)^2/|R| .
$$
For $|R|\le b\log^2n$ (8.3) gives at most $f_0(CB^2+C\lambda^2/K)$ for a part. For longer $R$ with ends beyond $x/2$ it is $Cf_0/\log n$. If $l<x/2$, then $|R|\ge x/3$ and the term is at most $C(b\log n+nb^4)/x=o(x^{-2})=o(f_0)$, because $x(b\log n+nb^4)\le n^{0.3}\cdot n^{-1/3}(\log en)^{C}\to0$.
For large $\lambda$ the total gain is at least $f_0/n\gg\tau_n$. Contradiction. No property of $g$ outside $J$ was used except the bounds on $\zeta$.

*Steps 2 to 4: blocks.* Use the units of GD, section 3, with $g_0=\lambda\gamma$: $\ell=(f_0/(n\lambda^2\gamma^2))^{1/3}=\lambda^{-2/3}b$ and $N_0=nf_0\ell=\lambda^{-2/3}N\to\infty$. $J'$ has length $\lambda^{2/3}$ in units of $\ell$. The loss $L_g$ of a bin in $J$ satisfies (3) of GD with $g$ for $f$, $\zeta$ for $P_n-F$ and $u=n(A-\int g)/\sqrt{N_0}$. Now
$$
\frac{n\zeta}{\sqrt{N_0}}=Z+\text{drift},\qquad Z=\frac{n(P_n-F^\lambda)}{\sqrt{N_0}},\qquad|\text{drift}'|\le\frac{n\ell}{\sqrt{N_0}}B\gamma b=B\sqrt{\ell/b}=B\lambda^{-1/3}\text{ per unit of }\ell .
$$
$Z$ is the compensated Poisson process of GD. The constants $B_0,B_1,L_0,d,\rho,\gamma_*$ of its local event (there $\gamma$) are absolute. Take $\lambda$ large after all of them. Then on a block the drift is below $\gamma_*/10$ in sup norm and energy, and can be counted with $u$. In the guards it adds at most $\frac12s$ at distance $s$.
So steps 2 to 4 of GD hold for $L_g$. Each of the $c\lambda^{1/3}$ blocks in $J'$ at mutual distance $\lambda^{1/3}$ is good with probability at least $p_0/2$, independently up to guard events of total probability at most $\lambda\exp(-c\lambda^{1/3})$. For large $\lambda$ at least one is good with probability at least $0.9$. It has a knot in each buffer and at least $\beta\sqrt{N_0d}$ observations that take $nP_n-nA$ from below $-\beta$ to above $\beta$.

*Step 5: they lie in different bins, up to few exceptions.* As in GD the bins there have height at most $4f_0$. If one bin holds $\rho\ge2$ of these observations, insert knots at zeros of $A-P_n$, as in section 6, to get $\lfloor\rho/2\rfloor$ pieces. Each piece has a split with gain at least $cg_0^2f_0^{-3}n^{-3}=c\lambda^2n^{-3}f_0^{-2}(nb^3)^{-1}\ge n^{-3+0.03}$, as $f_0^{-2}\ge cx^4\ge cn^{0.04}$.
(The condition $g_0\beta^2/(nf_0^2)\to0$ of GD holds, since $x^3/n\to0$.) Gains add up over all pieces and all $x$. So there are at most $n^{2.97}\tau_n=o(n^{0.64})$ pieces.

*Sum.* Let $\mathcal E_x$ be the event (8.2), (8.3) and the good block. It has $\Pr_\lambda(\mathcal E_x)\ge\frac12$, so $\Pr(\mathcal E_x)\ge p_\lambda$, and it depends on the data within $2b\log^2n$ of $x$ only. In each dyadic interval $[X,2X]\subset[n^{0.01},n^{0.3}]$ take points $x$ with spacing $4Kb$. Split them into $C\log^2n$ classes of independent events. By Chernoff at least $\frac{p_\lambda}2\cdot\frac X{4Kb}$ of the events occur, except with probability $\exp(-n^{c})$.
Each gives at least $c_\lambda\sqrt{nf_0b}\ge c_\lambda\sqrt{nb}/X$ crossings. So $[X,2X]$ has at least $c_\lambda\sqrt{n/b}$ of them. There are at least $c\log n$ such intervals, and
$$
m\ \ge\ c\sqrt{n/b}\,\log n-o(n^{0.64})\ \ge\ c'n^{2/3}(\log n)^{1-a/2}.
$$
For $a<2$ this is $\gg n^{2/3}$. For $a=2$ these $c'n^{2/3}$ bins lie beyond $n^{0.01}-1$, and by the proof of 4(a) there are at least $(\kappa I(f)-\epsilon)n^{2/3}$ others in a bounded interval, if $I(f)<\infty$, as for the Cauchy. So $\Pr\{m^-\ge(\kappa I(f)+\frac{c'}2)n^{2/3}\}\to1$. $\blacksquare$

**Grids (sketch).** Let $H_g$ minimize $L_g$ on a uniform grid of $G_n$ cells.

* If $G_n/n^{1/3}\to\infty$: snapping the competitors of sections 3 to 5 to the grid changes nothing in the limit. So $S_G(\bar u)/T^2\to\kappa I_G$ and $\limsup m/T^2\le\kappa I$.
* If $G_n/n^2\to\infty$: a bin with two elements of $\mathcal C$ has a grid split with gain $c_G\beta^3n^{-3}$, unless $\int_B|e'|>g_0|B|/8$ for the **whole** bin $B$. Such $B$ of length at least $n^{-1/3}$ have total length at most $C\|e'\|_1\to0$, so they meet $o(T)$ roots.
  Shorter ones lie in $E_n$ or $B_n$. So the crossings in all these bins number $o(T^2)$, and Theorem 1(b), (c) holds.
* Order $n^2$ is necessary already for $g=f=\frac12+x$ (TOL, Theorem 3). The sharp risk needs only $G_n/n^{1/3}\to\infty$. So a fast version of the rule attains the risk but not the count.

## 9. What is quoted

| Input | Source | Status there |
|---|---|---|
| Tube lemma, $m\le S$, robust crossings, comparison with fixed width, uniqueness, $\kappa$ | [mean-constant.md](mean-constant.md) through L | refereed |
| Good set, leaf sums (Lemmas 3, 4), steps 1, 2, 5 of Proposition 5, Lemma 7, Proposition 9 | L | refereed |
| Subdivision into cells | [compact-h1-counts.md](compact-h1-counts.md), section 1 | refereed |
| Small blocks, levels, renewal counts: (3.3), Lemma 3, (6.1), (7.1), (7.3) | B | refereed |
| Oracle count under (T), oracle risk constant | [theorems.md](theorems.md), [note](../note/histograms.tex) | refereed; written, being refereed |
| Local event, cutting and forcing steps 1 to 5 (for Theorem 5) | [general-densities.md](general-densities.md), section 3 | refereed for the oracle, transfer to $g$ is new |
| Free block bound (for Theorem 3(b)), reflected risk case | [sharp-honest-oracle.md](sharp-honest-oracle.md), [main-referee.md](../reviews/main-referee.md) Part 2 | refereed |
| Rosenthal, McDiarmid, Bousquet, maximal function, extensions in $H^\alpha$ | standard | |

(5.1) and the bound on failures are close to sections 3 and 4 of tolerance-extension.md, which has since been [refereed](../reviews/tolerance-extension-referee.md). Both are proved here again. New are (2.1) with a free constant, Lemmas 2 to 4, Lemma 5(4), the use of (D), and section 8.

## 10. Heuristic, simulated and open

**Why a normal density gave 20% more bins** ([count-law.md](count-law.md)). By Theorem 4(a) there is no asymptotic deficit. That the excess vanishes for the normal with the unrestricted rule is **not proved** here (Theorem 4(c) covers the rule with fixed tails).
The local bin length of the problem is $\ell(x)=(f/(nf'^2))^{1/3}$. The limit needs $b\gg\ell$. Where $b\lesssim\ell$ the pilot follows the sample inside a bin and more bins result. For $b=cn^{-1/5}$ the ratio $\ell/b$ falls only like $n^{-2/15}$. Near the mode $\ell=\infty$. The region $\ell>b$ there has a share of order $(nb^3)^{-2/3}=n^{-4/15}$ of $I(f)$.
**The cause is confirmed, the rate is not.** Report B fitted the same samples to a pilot from an *independent* sample. The ratio to the oracle then drops from $1.16\,(0.02)$ to $0.95\,(0.02)$ at $n=10^3$ and from $1.19\,(0.04)$ to $1.02\,(0.04)$ at $3\cdot10^3$ (normal folded at $0$). So the excess comes from the pilot following the sample it is compared with.
A decay like $n^{-4/15}$ would mean a factor $0.54$ from $10^3$ to $10^4$. The data show none: $0.21\,(0.02)$ and $0.18\,(0.03)$ below, and $0.14\,(0.05)$ at $10^4$, $0.19\,(0.06)$ at $3\cdot10^4$ in report B. The rate is an asymptotic heuristic that the simulated sizes do not support.

*Simulation* (modified copy of sim/countlaw/countlaw.cpp, two threads, ratios of means over paired samples, standard errors in brackets).

Normal, $b=1.06n^{-1/5}$, bins by location (oracle / pilot):

| $n$ (samples) | $\lvert x\rvert<0.5$ | $0.5$ to $2$ | $>2$ | ratio |
|---|---|---|---|---|
| 1000 (100) | 20.6 / 33.7 | 79.2 / 88.5 | 17.9 / 20.4 | 1.21 (0.02) |
| 10000 (24) | 92 / 135 | 316 / 348 | 82 / 96 | 1.18 (0.03) |

About half of the extra bins lie near the mode, as the heuristic says.

$f=\frac12+x$, reflected pilot **with its deterministic bias removed**, so only the noise acts. Ratio to the oracle:

| $bn^{1/3}$ | 1.5 | 2.5 | 4 | 7 |
|---|---|---|---|---|
| $n=1000$ (100 samples) | 1.22 (0.03) | 1.12 (0.02) | 1.06 (0.02) | |
| $n=10000$ (40 samples) | 1.24 (0.03) | 1.09 (0.03) | 1.03 (0.02) | 1.01 (0.02) |

The excess depends on $bn^{1/3}$ and not visibly on $n$, and tends to zero as $bn^{1/3}$ grows. This agrees with Theorem 2 and suggests that $nb^3\to\infty$ is also necessary.

The plain reflected pilot, same density, $n=10^4$, 30 samples: for $b=0.070,0.116,0.186$ the ratios are $1.18,0.88,0.60$ (0.04 each). The longest bin starting in $[0,b)$ has mean length $0.055,0.098,0.169$, close to $b$, as in the remark after Theorem 3. The first bin itself is short: report B finds mean lengths $0.17b$, $0.09b$, $0.009b$ at $n=10^3,10^4,3\cdot10^4$ for $b=\frac12n^{-1/5}$.
Report B also finds the extra risk: for $f=\frac12+x$ its noise-free limit predicts $n^{2/3}\mathbb EL_f(H_g)\approx0.22+0.1875\,n^{2/3}b^3$. At $n=10^5$, $b=2n^{-1/5}$ this is $3.45$ against $3.34\,(0.30)$ simulated, at $n=10^6$, $b=\frac12n^{-1/5}$ it is $0.28$ against $0.28\,(0.02)$.
At these sizes the strips at the ends are not small: $n^{-1/3}\log(en)=0.79$ at $n=1000$ and $0.47$ at $n=10^4$. **So for the target bandwidth the limit is out of reach at practical sizes**, and near $b=0.6n^{-1/5}$ the two errors cancel by accident (ratios $1.02$ and $1.01$).

**Open.**

1. Is (D) needed, or does (P) alone give $m^-$ for data-dependent $g$? I expect not. A pilot may be flat on the cells of length $M^2/n$ around the knots of the fit. These have total length $O(Mn^{-1/3})$, so $\|g'-f'\|_2\to0$. By TOL, section 4 ("Sharpness") this should cost a fixed share of the bins, but $H_g$ may move its knots, and I have no proof. For kernel pilots the question does not arise.
2. Whole line, unrestricted rule. My earlier criterion, $nP\{f(X)\le1/(nb)\}=o(n^{2/3})$, was **wrong**. It misses the region where $nfb\gg1$ but $b\ll\ell$. The predicted excess is
$$
c\sqrt{\frac nb}\int_{\{\ell>b,\ nfb>1\}}\sqrt f\,dx+nP\{nfb\le1\},\qquad\sqrt{n/b}=n^{2/3}(nb^3)^{-1/6}. \tag{10.1}
$$
   The proof of Theorem 5 gives the first term as a lower bound for tails $x^{-2}$. As an upper bound (10.1) is a heuristic. For tails $x^{-1-\alpha}$ and $b=n^{-1/3}\log(en)$:

   | Tail | Excess by (10.1) | (ii) |
   |---|---|---|
   | $\alpha<1$ | exponent of Theorem 4(b) | fails, proved and refereed |
   | $\alpha=1$, Cauchy | $n^{2/3}\sqrt{\log n}$ | fails, by Theorem 5 (refereed) |
   | $\alpha>1$, normal | $o(n^{2/3})$ | expected to hold, **open** |

   For the Cauchy $b=n^{-1/3}(\log en)^a$ with $a>2$ should work, open. For $b=cn^{-1/5}$ the threshold is $\alpha=5/7$ by (10.1).
   *Simulation of report B* (Cauchy folded at $0$, $b=n^{-1/3}\log(en)$): ratio pilot to oracle $0.82,0.95,1.15,1.32$ (errors $0.02,0.03,0.06,0.13$) at $n=10^3,3\cdot10^3,10^4,3\cdot10^4$, and for $x>4$ alone $1.5,1.7,2.0,2.2$. This agrees in direction with Theorem 5.
3. A universal $M_n$ in Theorem 4(c), under a moment and $s>1$. Without a moment it does not exist (section 8, Remark 2). By (10.1) and Cauchy–Schwarz the excess on $[-M_n,M_n]$ is at most $Cn^{2/3}(nb^3)^{-1/6}M_n^{1/2}$, so $M_n=(nb^3)^{1/3-\epsilon}$ should do. Heuristic.
4. Necessity of $nb^3\to\infty$. A rate of convergence.
5. Densities under (T) that are not $H^1$. (P$'$) alone still makes sense there, and the proof of part (a) should go through with Lemma 2 of L. Not written.

## 11. What a referee should check first

1. Lemma 5: that the leaf sums of L allow jumps of $u$ at root ends, and item 4, where the family of roots depends on the data.
2. Section 6, kinds 2 and 3: $E_n$ is deterministic and changes with $n$, $B_n$ is random but made of long intervals. This is the only place where (D) enters.
3. Lemma 2: the midpoint gain with $|\Delta_g-\Delta_f|\le|\Delta_f|/8$, and that it covers bins of any length up to $3h_1$.
4. $\Lambda$ in Lemma 3 does not depend on $A$. The order of limits is $n\to\infty$, $h\to0$, $A\to\infty$ (with $a=A^{-1/4}$), $\beta\to0$, $G\uparrow$.
5. (2.1) with the constant $c$: both fits have the same mass between the two knots.
6. Lemma 8(a): cells of length at most $A'/T$ cost only $Cn^{2/3}/\sqrt{A'}$ and make the pilot term $o(n^{2/3})$.
7. Section 7: contacts are counted within one span, and there are $O(T)$ spans, not $O(1)$.
8. Theorem 3: the sign and size of $\langle\Phi_c,g\rangle$. Theorem 4(b): the case $l<x_n$, where $\alpha<1$ is used.
9. Theorem 5. That $B$ in (8.2), (8.3) does not depend on $\lambda$. Step 1: the parts $R$ outside $J$, in particular those that reach the centre. That the local event of GD survives the drift $B\lambda^{-1/3}$. That $\mathcal E_x$ is local, so that the classes are independent.

*Checked numerically:* the exact identities behind (2.1), the midpoint gain and the change on a new bin in Theorem 4(b), on 3000 random step functions, to $10^{-14}$.

## 12. What changed after the two reports

| Where | Change | Report |
|---|---|---|
| Top | Main theorem for $[0,1]$ added | B, section 7 |
| 1, after Theorem 1 | Independent pilots: condition on $g$, whole sequences. Sentence on step pilots | A2, B11 |
| 1, Theorem 2(b), and 8 | **Almost sure**, uniformly over $[b_1,b_2]$. Bousquet with the right variance proxy | B4, B10 |
| 1, Theorem 3, and 8 | **If and only if**, for all $nb^3\to\infty$. New part (b) | B3 |
| 8, after Theorem 3 | "First bin has length of order $b$" was **false**. Replaced by two statements with proofs | B2 |
| 1, Theorem 4(c), and 8 | Count and contents were **false without a moment**. Moment added. Remark 1: version without it. Remark 2: no universal $M_n$ without it | B1, B section 3 |
| 1, Theorem 4(b), and 8 | Both tails, $C(\alpha)$, tolerance | B6 |
| 1 and 8, Theorem 5 | **New:** (ii) fails for the Cauchy with $b=n^{-1/3}\log(en)$ | answers B5 |
| 8, Theorem 2(c), 4(a) | Citation for the risk. Line on $\lVert e\rVert_{L^2(\mathbb R)}$ | B7, B8 |
| 3 | Null sets and subsequences. Lemma 2: letter $s$. Lemma 3: tolerance term, length of spans | A4, A6, A7 |
| 4, Lemma 5 | (2): which sequences, second proof without Proposition 9. (4): order of quantifiers | A3, A5, A6 |
| 5, Lemma 8(b) | Order of quantifiers | A3 |
| 6 | Where the insertions stop. Definition of $B_n$ with strict inequality | A1, A7 |
| 10 | Cause of the 20% confirmed, rate $n^{-4/15}$ not supported. Open point 2: criterion corrected. Open point 3 | B5, B9 |

**After the second reading.** (8.3) stated for $\zeta+\frac12\lambda\gamma b^2$, truncated kernel normalized, wording at $a=2$, $\kappa I(f)=\infty$ allowed in Theorem 4(c), supremum outside the expectation in Lemma 5(2), the sentence on grids marked as a sketch.

**Where I differ from the reports.**

* *B2.* The repair suggested there, "a bin of length at least $\frac\eta3b$ starts within $o_P(b)$ of $0$", does not follow from the proof. If the last knot $p$ before $\eta b$ is, say, $\frac\eta4b$, the bin that starts near $0$ has only this length, and the longer one starts at $p$. I prove the version with "starts in $[0,\frac\eta3b)$". The noise-free limit in report B suggests that the stronger form is true.
* *B5.* The report gives the Cauchy case as a prediction. Theorem 5 proves the lower bound.
