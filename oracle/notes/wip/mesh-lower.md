# The lower bound φ(r) − C ≥ c r^(-1/2): route for Lean

**Status.** Complete proof on paper, written for formalization. Checked line by line once by its author, and numerically as described in section 7. A second agent read all steps and recomputed the numbers, and found them correct. No human has read it. All of sections 1 to 6 is proved in Lean, in `oracle/lean/MeshExcess/Lower*.lean`.

**Goal.** `mesh_excess_lower : ∃ c > 0, ∀ r ≥ 1, c/√r ≤ phi r - sharpC`.

**Sources.** The geometry follows Proposition 3 of [score-knots.md](../score-knots.md), not section 5 of [mesh-excess.md](../mesh-excess.md). Two things are new here.

* The probability bound (section 5) uses no reflection principle for paths and no continuous time. A comparison function is pushed through the mesh one step at a time. This works for any step widths.
* The event has no upper bound for the path near $e$, and the proof that knots exist near $e$ needs no chord (step (a) of section 3).

**Unequal spacing.** Sections 1 to 5 are for any mesh with small gaps. Equal spacing enters only in section 6.

## 1. Set-up

A mesh is $p_0<p_1<\dots<p_M$ with all gaps at most $\mu$. The path is $W_0=0$, $W_{l+1}-W_l=\sqrt{p_{l+1}-p_l}\,g_l$ with independent standard normal $g_l$. A bin from $i$ to $j$ costs
$$c(i,j)=\frac{(p_j-p_i)^3}{12}+\frac{(W_j-W_i)^2}{p_j-p_i}.$$
A partition is a finite set $\pi\ni0,M$ of indices, and $\mathrm{tot}(\pi)$ is the sum over its bins.

A *centre* is an index $e$ with $p_{e+1}-p_e=p_e-p_{e-1}=:r_e$ and $20\le p_e-p_0$, $20\le p_M-p_e$. Let $E$ be a set of centres. For a centre put $t_l=p_l-p_e$ and $w_l=W_l-W_e$, and write $w(t)$ for the height at the mesh point $t$.

**Constants.** $\theta=\frac15$, $B=40$, $\varrho=10^{-3}$, $\lambda=\frac1{200}$, $\eta=10^{-6}$. The gap bound $\mu\le10^{-10}$ is chosen last, in section 5. So $\sqrt{r_e}\le10^{-5}$ and $Br_e\le\frac14\sqrt{r_e}$.

**The event $A_e$.** For the mesh points $t$ on both sides of $e$, with $r=r_e$:

1. $\sqrt r\le w(\pm r)\le2\sqrt r$, and $w(t)\ge\frac12\sqrt r+B|t|$ for $0<|t|\le\varrho$.
2. $w(t)\ge5$ for $\varrho<|t|<1-\varrho$, and $w(t)\ge-\theta-\eta$ for $1-\varrho\le|t|\le1$.
3. $|w(t)+\theta|\le\eta+(|t|-20)^+$ for $|t|\ge1$.

## 2. The pathwise statement

**Proposition 1.** Fix a path. Let $S\subset E$ be the set of centres $e\in E$ for which $A_e$ holds. Let $\pi$ be a partition with $\pi\cap S=\emptyset$. Then
$$\mathrm{tot}(\pi)\ \ge\ \min_{\pi'}\mathrm{tot}(\pi')+\frac1{25}\sum_{e\in S}\sqrt{r_e},$$
where the minimum is over all partitions.

**Lemma 2 (centres in $S$ are far apart).** If $e<e'$ are in $S$, then $s:=p_{e'}-p_e>19.4$.

*Proof.* If $s<1-\varrho$, then $W_{e'}>W_e$ by $A_e$ and $W_e>W_{e'}$ by $A_{e'}$. Let $1-\varrho\le s\le19.4$. Take a mesh point $q$ with $p_q-p_{e'}\in[\frac12,\frac12+\mu]$. Then $W_q\ge W_{e'}+5$ by $A_{e'}$, $W_{e'}\ge W_e-\theta-\eta$ by $A_e$, and $W_q\le W_e-\theta+\eta$ by $A_e$, since $1\le p_q-p_e\le20$. So $5\le2\eta$, a contradiction. $\square$

**Lemma 3 (one centre).** Let $\pi$ be least among the partitions that avoid $S$, and $e\in S$. Then $\pi$ has knots $u<e<v$ and at least one knot between $u$ and $v$, with $p_e-p_u\le1.9$ and $p_v-p_e\le1.9$, and
$$c(u,e)+c(e,v)\le\sum_{\text{bins of }\pi\text{ from }u\text{ to }v}c-\tfrac1{25}\sqrt{r_e}.$$

*Proof of Proposition 1.* There are finitely many partitions, so we may take $\pi$ least among those that avoid $S$. For each $e\in S$ replace the knots of $\pi$ strictly between $u_e$ and $v_e$ by $e$. By Lemma 2 the intervals $[u_e,v_e]$ are disjoint. So the changes add up. (Lean: induction over subsets of $S$. The new partition agrees with $\pi$ outside the intervals already treated.) $\square$

## 3. Proof of Lemma 3

Fix $e\in S$, put $p_e=0$, $r=r_e$. The following is used all the time: if $\sigma$ avoids $S$ and has knots $A<B$ that are also knots of $\pi$, then $\mathrm{tot}(\pi;A,B)\le\mathrm{tot}(\sigma;A,B)$. By Lemma 2 no other centre of $S$ is within $19.4$ of $0$. "Cauchy" is $\sum D_i^2/L_i\ge(\sum D_i)^2/\sum L_i$.

Let $a_-$ be the last mesh point $\le-1$ and $a_+$ the first $\ge1$. Let $A$ be the last knot of $\pi$ with $A\le a_-$ and $A'$ the first with $A'\ge a_+$. They exist, since $p_0$ and $p_M$ are knots. Write $A=-1-x$ and $A'=1+x'$. Let $\Gamma$ be the cost of $\pi$ from $A$ to $A'$.

**Flat pieces.** Let $a<b$ be mesh points with $b-a\ge\lambda$, and $|w+\theta|\le\eta$ at all mesh points of $[a,b]$. *There is a partition of $[a,b]$ with cost at most $\varepsilon_1(b-a)$, $\varepsilon_1=\lambda^2+4\eta^2/\lambda^2\le3\cdot10^{-5}$.* By induction on $b$: if $b-a<3\lambda$ use one bin, with cost at most $\frac{9\lambda^2}{12}(b-a)+\frac{4\eta^2}{\lambda^2}(b-a)$. Otherwise cut off a bin with length in $[\lambda,\frac32\lambda]$ at the left end. The rest has length at least $\frac32\lambda$.

**(a) $x,x'\le15$.** *An upper bound for $\Gamma$, for any $x,x'\ge0$.* Use a partition with the knot $e+1$, which is at $t=r$ with height in $[\sqrt r,2\sqrt r]$. On the left side:

* If $x<\lambda$, use the bin $[A,r]$.
* If $\lambda\le x\le15$, use a flat partition of $[A,a_-]$ and the bin $[a_-,r]$. (If $a_--A<\lambda$, which can happen only for $x<\lambda+\mu$, use $[A,r]$ as before.)
* If $x>15$, let $q$ be the last mesh point $\le-15$. Use the bin $[A,q]$, a flat partition of $[q,a_-]$ and $[a_-,r]$. The first of these has length in $[x-14-\mu,x-14]$ and costs at most $\frac{(x-14)^3}{12}+(x-13)$, since $|w(q)-w(A)|\le2\eta+(x-19)^+$.

Do the same on the right. The two bins at $r$ cost together at most $2\bigl(\frac{(1+\lambda+3\mu)^3}{12}+\frac{(\theta+\eta+2\sqrt r)^2}{1-r}\bigr)\le0.2494$, and the flat pieces at most $30\varepsilon_1\le0.0009$. So for $x,x'\le15$
$$\Gamma\le U:=0.2506 .\tag{3.1}$$
For $x>15$ add $\frac{(x-14)^3}{12}+x$ for the left side, and the same for the right.

*A lower bound.* The bin of $\pi$ that starts at $A$ ends to the right of $a_-$. So it is at least $x-\mu$ long. The bin that ends at $A'$ is at least $x'-\mu$ long. If they are the same bin, its length is $2+x+x'$. So $\Gamma\ge\frac{((x-\mu)^+)^3+((x'-\mu)^+)^3}{12}$. For $x>15$, $\frac{(x-\mu)^3-(x-14)^3}{12}-x>200$. So $x>15$ or $x'>15$ contradicts the upper bound.

**(b) No knot of $\pi$ has $\varrho<|t|<1-\varrho$.** Such a knot, say with $t<0$, has height at least $5$. The first bin is at least $x-\mu$ long, and by Cauchy the squares from $A$ to the knot are at least $\frac{5^2}{1+x}$. So $\Gamma\ge\frac{((x-\mu)^+)^3}{12}+\frac{25}{1+x}>1$, against (3.1): use the second term for $x\le10$ and the first one for $x\ge10$.

**(c) $\pi$ has a knot with $|t|\le\varrho$.** If not, by (b) one bin covers $[-1+\varrho,1-\varrho]$. It costs at least $\frac{8(1-\varrho)^3}{12}>0.66>U$.

Let $p\le p'$ be the first and the last knot with $|t|\le\varrho$. They are not $e$, because $e\in S$. So $|p|,|p'|\ge r$. Let $u$ be the knot before $p$ and $v$ the knot after $p'$. By (b), $u=A$ or $u\in(-1,-1+\varrho]$, and $v=A'$ or $v\in[1-\varrho,1)$. In all cases $A\le u$, $v\le A'$.

**(d) The neighbours are low.** *Lower bound.* Let $\Gamma_-$ be the cost from $A$ to $p$.

* If $u\ne A$, the first bin is at least $x-\mu$ long and the bin $[u,p]$ at least $1-2\varrho$. If $u=A$, the bin $[A,p]$ has length at least $1+x-\varrho$, and $(x+1-\varrho)^3\ge x^3+(1-\varrho)^3$.
* By Cauchy the squares are at least $\frac{(\theta-\eta)^2}{1+x+\varrho}$, because $w(p)>0$.

So
$$\Gamma_-\ge\frac{x^3}{12}+\frac1{12}+\frac{\theta^2}{1+x}-0.0006\ge0.1156,\tag{3.2}$$
since $\frac{x^3}{12}+\frac{\theta^2}{1+x}\ge0.0330$ for $x\ge0$ (the least value is at $x(1+x)=2\theta$). The part $\Gamma_+$ from $p'$ to $A'$ has the same bound. By (3.1)
$$\Gamma_-\le0.2506-0.1156=0.1350.\tag{3.3}$$

*Consequences.* (3.2) and (3.3) give $\frac{x^3}{12}+\frac{0.04}{1+x}\le0.0523$, so $x\le0.8$. Let $h_u=w(u)$. If $u=A$, then $h_u\le-\theta+\eta\le-0.05$. Let $u\ne A$ and suppose $h_u>-0.05$. By Cauchy the squares from $A$ to $u$ are at least $\frac{(0.15-\eta)^2}{x+\varrho}$. So
$$\Gamma_-\ge\frac{x^3}{12}+\frac1{12}+\frac{0.0224}{x+\varrho}-0.0006\ge0.1370,$$
because $\frac{x^3}{12}+\frac{0.0224}{x+\varrho}\ge0.0544$ for $x\ge0$. This contradicts (3.3). So
$$-\theta-\eta\le h_u\le-0.05,\qquad1-\varrho\le|u|\le1.8,\tag{3.4}$$
and the same for $v$.

**(e) Replacement.** Replace the knots from $p$ to $p'$ by $0$. Bins between $p$ and $p'$ disappear. Consider the left side. The bin $[u,p]$ has length $\alpha\in[1-2\varrho,1.9]$, and $[u,0]$ has length $\alpha-p$ ($p$ may have either sign). Let $h=w(p)\ge\frac12\sqrt r+B|p|$.

* The cube part grows by at most $\frac{(\alpha+|p|)^3-\alpha^3}{12}\le|p|$.
* The square changes by $\frac{h_u^2}{\alpha-p}-\frac{(h-h_u)^2}\alpha\le h_u^2\Bigl(\frac1{\alpha-p}-\frac1\alpha\Bigr)-\frac{2h|h_u|}\alpha\le0.05|p|-\frac{0.1}{1.9}h$.

Together at most $1.05|p|-0.052\bigl(\frac12\sqrt r+40|p|\bigr)\le-0.026\sqrt r$. The right side is the same, with $p'$ and $v$. The sum is below $-\frac1{25}\sqrt r$. $\square$

*The margin.* The narrowest place is $0.1350$ against $0.1370$ in (d).

## 4. One-step comparison

Let $a_0,a_1,\dots\ge0$ be step sizes, $S_0=x$, $S_{k+1}=S_k+a_kg_k$, $D_0,\dots,D_n\subset\mathbb R$.

**Lemma 4.** Let $v_0,\dots,v_n$ be bounded measurable functions, or of exponential growth, with

* $v_n\le1$ on $D_n$,
* $v_k(y)\le\mathbb E\bigl[v_{k+1}(y+a_kg)1\{y+a_kg\in D_{k+1}\}\bigr]$ for $y\in D_k$, $k<n$.

Then $\mathbb P_x(S_k\in D_k\text{ for }k\le n)\ge v_0(x)$ for $x\in D_0$.

*Proof.* Induction on $n$, conditioning on the first step. $\square$

The second condition holds if $v_{k+1}\le0$ outside $D_{k+1}$ and $v_k(y)\le\mathbb E v_{k+1}(y+a_kg)$. Three examples. Let $t_k=\sum_{j<k}a_j^2$ and $\tau=t_n$.

**Lemma 5 (short time).** $\mathbb P_x(|S_k-x|\le\rho\text{ for }k\le n)\ge1-\tau/\rho^2$. *Proof.* $v_k(y)=1-\frac{(y-x)^2+\tau-t_k}{\rho^2}$. $\square$

**Lemma 6 (cone).** $\mathbb P_0(|S_k|\le1+t_k\text{ for }k\le n)\ge1-\frac2{\mathrm e}\ge\frac14$. *Proof.* $v_k(y)=1-\frac2{\mathrm e}e^{-t_k/2}\cosh y$. We have $\mathbb E\cosh(y+ag)=e^{a^2/2}\cosh y$. For $|y|\ge1+t$, $e^{-t/2}\cosh y\ge\frac12e^{1+t/2}\ge\frac{\mathrm e}2$, so $v_k\le0$ there. $\square$

**Lemma 7 (staying above a line).** Let $b\ge0$, $Y_k=S_k-bt_k$ and $0<y=Y_0\le\sqrt\tau$. Then
$$\mathbb P\bigl(Y_k>0\text{ for }k\le n,\ Y_n\in[\sqrt\tau,2\sqrt\tau]\bigr)\ge0.2\,e^{-2b\sqrt\tau-b^2\tau/2}\,\frac y{\sqrt\tau}.$$

*Proof.* Put $J=[\sqrt\tau,2\sqrt\tau]$. For $Y$ the sets of Lemma 4 are $D_k=(0,\infty)$ for $k<n$ and $D_n=J$. Put $H_k(z)=\mathbb P(z+\sqrt{\tau-t_k}\,g\in J)-\mathbb P(z+\sqrt{\tau-t_k}\,g\in-J)$. $H_k$ is odd, and $H_k\ge0$ on $(0,\infty)$, since the density is larger at the nearer point. So $H_k\le0$ on $(-\infty,0]$. Also $H_k(z)=\mathbb EH_{k+1}(z+a_kg)$. Take for the walk $Y$
$$v_k(z)=e^{-2b\sqrt\tau-b^2\tau/2}\;e^{bz+b^2t_k/2}H_k(z).$$
With $s=a_k^2$ and $\mathbb E[e^{b\sqrt sg}F(g)]=e^{b^2s/2}\mathbb EF(g+b\sqrt s)$,
$$\mathbb E\bigl[e^{b(z-bs+\sqrt sg)+b^2(t_k+s)/2}H_{k+1}(z-bs+\sqrt sg)\bigr]=e^{bz+b^2t_k/2}\,\mathbb EH_{k+1}(z+\sqrt sg)=e^{bz+b^2t_k/2}H_k(z).$$
At $k=n$, $v_n\le1$ on $J$, $v_n=0$ on $(0,\infty)\setminus J$, and $v_n\le0$ on $(-\infty,0]$. So $v_n\le0$ outside $D_n$. So Lemma 4 gives the bound $v_0(y)\ge e^{-2b\sqrt\tau-b^2\tau/2}H_0(y)$. With $\xi=y/\sqrt\tau\le1$
$$H_0(y)=\int_1^2\sqrt{\tfrac2\pi}\,e^{-(\xi^2+z^2)/2}\sinh(\xi z)\,dz\ge\xi\sqrt{\tfrac2\pi}\,e^{-1/2}\int_1^2ze^{-z^2/2}dz\ge0.2\,\xi .\quad\square$$

*Why this suffices.* At a mesh point the walk may already be far below zero. That only helps, since $H_{k+1}\le0$ there. So no overshoot has to be estimated.

**Lemma 8 (tube).** Let $\Lambda,T>0$ and $0<\rho\le1$. There are $\mu_0,c>0$ such that for steps with $a_k^2\le\mu_0$, $t_n\le T$, and every $f$ with $|f(t_j)-f(t_k)|\le\Lambda|t_j-t_k|$ and $|x-f(0)|\le\frac\rho2$
$$\mathbb P_x\bigl(|S_k-f(t_k)|\le\rho\text{ for }k\le n\bigr)\ge c .$$

*Proof.* Let $\tau_0\le\frac{\rho^2}{400}$, $\Lambda\sqrt{\tau_0}\le\frac1{20}$ and $\mu_0=\tau_0$. Cut the steps into blocks with durations $s\in[\tau_0,2\tau_0]$, and a last block of duration below $\tau_0$. Claim: from $|x-f|\le\frac\rho2$ a full block keeps $|S-f|\le\rho$ and ends with $|S-f|\le\frac\rho2$ with probability at least $\frac14$. By symmetry let $x-f\ge0$ at its start. In the block $f$ moves by at most $\Lambda s\le\frac{\sqrt s}{10}$ (as $\Lambda\sqrt s\le\frac{\sqrt2}{20}$), which is at most $\frac\rho4$. By Lemma 5 $|S-x|\le\frac\rho4$ in the block, except with probability $\frac{16\cdot2\tau_0}{\rho^2}\le0.08$. With this, and if the sum of the steps is at most $-\frac{\sqrt s}{10}$, the end is good: $S-f$ is at most $\frac\rho2$ and at least $-\frac\rho4-\frac\rho4$. The sum is at most $-\frac{\sqrt s}{10}$ with probability at least $0.45$. So the block is good with probability at least $0.37$. The last block needs only Lemma 5. There are at most $T/\tau_0+1$ blocks, and $c=4^{-T/\tau_0-1}$. $\square$

## 5. The probability of the event

**Proposition 9.** There are $c_0>0$ and $\mu\le10^{-10}$ such that $\mathbb P(A_e)\ge c_0r_e$ for every mesh with gaps at most $\mu$ and every centre $e$.

*Proof.* The conditions on the right use $g_e,g_{e+1},\dots$, those on the left $g_{e-1},g_{e-2},\dots$ with the opposite sign. So they are independent, and it is enough to bound one side below by $c\sqrt r$. (Lean: $g_l=u_{l-e}$ for $l\ge e$ and $g_l=-u'_{e-1-l}$ for $l<e$, with independent sequences $u,u'$.) If the mesh ends, it may be continued with steps of width $\mu$. This only adds conditions.

Fix $\tau\in(0,\varrho/8]$ with $3\sqrt{2\tau}+2B\tau\le1$, then $\rho=\min(\sqrt\tau,\eta)$. All later constants depend on these only.

*Stage 1.* The first step has $w(r)\in[\sqrt r,2\sqrt r]$ with probability $\mathbb P(1\le g\le2)$. Then $Y(t):=w(t)-\frac12\sqrt r-Bt$ starts at time $r$ with $\frac14\sqrt r\le Y\le2\sqrt r$.

*Stage 2.* Let $t_*$ be the first mesh point with $t_*-r\ge\tau$. By Lemma 7 with $b=B$ and duration $\tau_*=t_*-r\in[\tau,2\tau]$ (as $\mu\le\tau$), so $t_*\le r+2\tau$, and with $y=Y(r)\le2\sqrt r\le\sqrt\tau\le\sqrt{\tau_*}$ (as $4\mu\le\tau$), $Y>0$ up to $t_*$ and $Y(t_*)\in[1,2]\sqrt{\tau_*}$, with probability at least $c\sqrt r$. This is condition 1 up to $t_*$. The height $h=w(t_*)$ is at least $\frac12\sqrt r+Bt_*+\sqrt\tau$ and at most $1$.

*Stage 3.* Let $f$ start at $t_*$ with $f=h$, rise linearly to $6$ at $\varrho$, stay at $6$ until $1-\varrho$, fall linearly to $-\theta$ at $1$, and stay there. Its slopes are at most $\Lambda=16/\varrho$, whatever $h$ is, since $\varrho-t_*\ge\frac\varrho2$. The slope of the first piece is at least $5/\varrho\ge B$. Let $t_{**}$ be the first mesh point $\ge21$. By Lemma 8 with $T=22$ the path stays within $\rho$ of $f$ from $t_*$ to $t_{**}$ with probability at least $c$, for $\mu\le\mu_0$. Then on $[t_*,\varrho]$, $w\ge h-\rho+B(t-t_*)\ge\frac12\sqrt r+Bt$. On $(\varrho,1-\varrho)$, $w\ge5$. On $[1-\varrho,1]$, $w\ge-\theta-\eta$. On $[1,t_{**}]$, $|w+\theta|\le\eta$.

*Stage 4.* By Lemma 6 $|w(t)-w(t_{**})|\le1+(t-t_{**})$ for $t\ge t_{**}$ with probability at least $\frac14$. Then $|w+\theta|\le\rho+1+t-21\le\eta+t-20$.

The stages use disjoint steps, and the bounds hold for every state at the end of the stage before. So the probabilities multiply. $\square$

**Corollary 10 (any spacing).** For a mesh with gaps at most $\mu$ and any set $E$ of centres
$$\mathbb E\min\{\mathrm{tot}(\pi):\pi\cap E=\emptyset\}\ \ge\ \mathbb E\min_\pi\mathrm{tot}(\pi)+\frac{c_0}{25}\sum_{e\in E}r_e^{3/2}.$$
*Proof.* Take means in Proposition 1. A partition that avoids $E$ avoids $S$. $\square$

## 6. Equal spacing

Let $\delta=\frac1r$ with $\frac\delta2\le\mu$, and $p_l=l\frac\delta2$ for $l\le2m$. Let $E$ be the odd $l$ with $20\le p_l\le m\delta-20$. The partitions into cells of width $\delta$ have even knots only, so they avoid $E$. Corollary 10 gives
$$\texttt{modelRisk 1 1 }\delta\ m\ \ge\ \texttt{modelRisk 1 1 }(\delta/2)\,(2m)+\tfrac{c_0}{25}\bigl(\tfrac\delta2\bigr)^{3/2}|E|,\qquad|E|\ge m-\tfrac{40}\delta-2 .$$
The first term on the right is at least $C\,m\delta$ (`sharpC_mul_le`). Divide by $m\delta$ and let $m\to\infty$ (`gridC_tendsto`): $\varphi(r)-C\ge c\,\delta^{1/2}=cr^{-1/2}$ for $r\ge r_0:=\max(1,\frac1{2\mu})$.

For $1\le r<r_0$ let $q=\lceil r_0\rceil$. By `phi_refine` $\varphi(r)-C\ge\varphi(qr)-C\ge c(qr)^{-1/2}$. So the theorem holds with $cq^{-1/2}$. No compactness and no `phi_double` is needed. $\square$

## 7. Numerical checks

They prove nothing.

* The numbers in section 3 were recomputed on a grid of $x$: $U=0.2497$, least $\Gamma_-$ $0.1158$, so $\Gamma_-\le0.1339$, against $0.1375$ if the neighbour is higher than $-0.05$. The bounds in the text are rounded in the safe direction. Step (e): the largest change per side in 400 000 random cases is $-0.0288\sqrt r$.
* An exact dynamic program on 240 random paths with conditions 1 to 3, for three sizes of the small constants. There was always a knot with $|t|\le\varrho$, both neighbours were lower than $-0.09$ and at distance at most $1$. The least gain was $0.33\sqrt{r_e}$.
* Sections 4 and 5 were not simulated.

## 8. Lean

| File | Content |
|---|---|
| `LowerWalk.lean` | `stay`: probability that a walk stays in given sets. `barrier` (Lemma 4) |
| `LowerHalf.lean` | `stay_line` (Lemma 7) |
| `LowerTube.lean` | `stay_block`, `stay_cone`, `stay_tube` (Lemmas 5, 6, 8) |
| `LowerCost.lean` | Mesh, costs, the event `Good`, Cauchy, flat pieces, least partitions |
| `LowerSide.lean` | `side_prob`: one side of the peak, stages 1 to 4 |
| `LowerEvent.lean` | `peak_prob` (Proposition 9) |
| `LowerScalar.lean` | Inequalities between numbers in section 3 |
| `LowerLocal.lean` | Section 3, (a) to (c) |
| `LowerGain.lean` | Section 3, (d) and (e): `Site.gain` (Lemma 3) |
| `LowerSwap.lean` | `peaks_apart` (Lemma 2), `swap_all` (Proposition 1) |
| `LowerMean.lean` | `mean_excess` (Corollary 10) |
| `LowerMain.lean` | Section 6 and `mesh_excess_lower` |

**Differences from the text.** In Lean a mesh is an infinite sequence with all gaps in $(0,\mu]$, and only the first $M$ cells are used. A finite mesh can be continued. The event `Good` leaves out $\sqrt r\le w(\pm r)$ and $w(-r)\le2\sqrt r$, which the proof does not use. The barrier for one block of Lemma 8 contains Lemma 5. The upper bound (3.1) is $0.2503$.

**What M7 (any fixed pattern) still needs.** Corollary 10 is the main part. Missing: the choice of the intervals and centres from a pattern, with extra mesh points where gaps are long, and $\mathbb E\min_\pi\mathrm{tot}(\pi)\ge C\ell$ on an uneven mesh, which needs continuity in the positions of the points.
