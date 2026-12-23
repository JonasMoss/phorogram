# The excess of a mesh over the free optimum

**Status.** Complete proofs on paper. Theorem 1 is verified in Lean (`phi_double`, `sharpC_lt_phi` in `GridGeneral/BestStrict.lean`), without the explicit constant. The upper half of Theorem 2 is verified in Lean (`mesh_excess_upper` in `MeshExcess/UpperMain.lean`), by a shorter proof than section 4: [mesh-upper.md](wip/mesh-upper.md). The lower half too (`mesh_excess_lower`), by the route in [mesh-lower.md](wip/mesh-lower.md). Another agent read sections 1 and 3 to 5 as [a referee](../reviews/mesh-excess-referee.md) and found the proof correct. Its ten points of presentation (P1 to P10) are repaired here, see the table. No human has read the proof. Lemma 0 was added after the report and has no second reader.

* *Theorem 1:* $\varphi(r)>\varphi(2r)\ge C$ for every real $r>0$. Section 2. Short, explicit and independent of the rest.
* *Theorem 2:* $c_1r^{-1/2}\le\varphi(r)-C\le c_2r^{-1/2}$ for all real $r\ge1$. Section 4 has the upper half, section 5 the lower half. The constants are not computed.
* *Lemma 0:* $C$ is the constant for free partitions.
* *Later:* $r^{1/2}(\varphi(r)-C)$ converges to a positive constant, see [phi-law-finite.md](phi-law-finite.md).

| Repair | Place | Done |
|---|---|---|
| P1: $\lambda_c$ is defined for all paths, as a sum over the knots in $c$ | 4.4, Steps 1 and 7 | yes |
| P2: $E\subset[0,\ell]$ is a condition on the pair $(c,m)$ | 4.4, end of Step 1, Step 6 | yes |
| P3: the bound for $B_1$ needs $\lvert\Delta_D\rvert\le n\sqrt{w_D}$ | 4.4, Step 4 | yes |
| P4: the left end of $D$ is a free place for the knot | 4.4, Step 4 | yes |
| P5: the bad events for $X$, summed over $m$ | 4.4, Step 6 | yes |
| P6: source of $\varphi(r)\le\mathbb EV_r(\ell)/\ell$, and $\varphi(r)=C(1/r)$ | 1, (A1) | yes |
| P7: order of $K_1$ and $r_0$ | 4.2, Lemma 7 | yes |
| P8: the conditioning of $X$ is dropped first | 4.4, Step 5 (iii) | yes |
| P9: conditions 1 and 2 at $t=\sigma$ | 5.1 | yes |
| P10: choice of the point $g$ | 5.2, Lemma 9 (c) | yes |
| $C$ is the constant of [brownian-constant.md](brownian-constant.md) | 1, Lemma 0 | yes |

## 1. Statements

$W$ is a Brownian motion. A partition $P$ of $[0,\ell]$ has knots $0=k_0<\dots<k_m=\ell$, bins of length $L_i=k_i-k_{i-1}$, increments $D_i=W(k_i)-W(k_{i-1})$ and slopes $s_i=D_i/L_i$. For $\varepsilon\ge0$
$$F_\varepsilon(P,W)=\sum_i\Bigl(\frac{L_i^3}{12}+\frac{D_i^2+\varepsilon}{L_i}\Bigr),\qquad F=F_0 .$$
For $\ell\in\frac1r\mathbb N$ let $V_r(\ell)$ be the minimum of $F$ over partitions with knots in $\frac1r\mathbb Z$. Let $\varphi(r)=\lim_\ell\mathbb EV_r(\ell)/\ell$ and $C=\inf_{r>0}\varphi(r)$.

These facts are used. They are Lemma A1 of [grid-general.md](grid-general.md), where $\varphi(r)$ is called $C(\frac1r)$, and are in Lean (`GridGeneral/BestPhi.lean`, `GridConstant.lean`).

* (A1) The limit exists, and $\varphi(r)\le\mathbb EV_r(\ell)/\ell$ for every $\ell$. Both follow from subadditivity by Fekete's lemma, since the limit is the infimum (`gridC_tendsto`, `gridC_le`).
* (A2) $\mathbb EV_r(\ell)\le K_r\ell$ with $K_r=\frac1{12r^2}+r$ (one cell per bin).
* (A3) $\varphi(r)\ge C$, $\varphi(qr)\le\varphi(r)$ for integers $q\ge1$, and $\varphi(r)\to C$ as $r\to\infty$.

**Lemma 0.** $C$ is the constant for free partitions, $\lim_TA(T)/T=\inf_TA(T)/T$ with $A(T)=\mathbb E\inf_PF(P,W)$ over all finite partitions $P$ of $[0,T]$ ([brownian-constant.md](brownian-constant.md), section 1).

*Proof.* A partition on a mesh is a free partition, so $\mathbb EV_r(\ell)\ge A(\ell)$ and $\varphi(r)\ge\inf_TA(T)/T$. For the converse let $T\in\mathbb N$. The minima $V_{2^j}(T)$ fall as $j$ grows. Round the knots of a fixed finite partition $P$ to $2^{-j}\mathbb Z$. Its bins have positive length and $W$ is continuous, so the cost tends to $F(P,W)$. Hence $V_{2^j}(T)\downarrow\inf_PF(P,W)$ for every path. $V_1(T)$ is integrable, so $\mathbb EV_{2^j}(T)\to A(T)$, and by (A1) $C\le A(T)/T$. Let $T\to\infty$. $\square$

**Split identity.** Cut a bin of length $w=\alpha+\beta$ at distance $\alpha$ from its left end. Let $D$ be $W$ minus the chord at that point. Then the cost $F$ falls by
$$\frac{\alpha\beta w}4-\frac{D^2w}{\alpha\beta}=\frac w{\alpha\beta}\Bigl(\frac{\alpha^2\beta^2}4-D^2\Bigr).\tag{1.1}$$

**Theorem 1.** $\varphi(r)>\varphi(2r)$ for every $r>0$. So $\varphi(r)>C$ for every $r>0$.

**Theorem 2.** There are $0<c_1\le c_2<\infty$ with $c_1r^{-1/2}\le\varphi(r)-C\le c_2r^{-1/2}$ for $r\ge1$.

## 2. The strict inequality

The idea: halve every cell. Given the path on the old mesh, the new midpoint of a cell is random with a Gaussian density. So with positive probability it is so close to the chord of its bin that a cut there pays. It is enough to try one midpoint per bin.

*Proof of Theorem 1.* Let $h=\frac1r$, $\ell=Mh$ and $K=K_r$. Let $P$ be an optimal partition for $V_r(\ell)$. It depends on $W$ on the mesh $h\mathbb Z$ only.

*Step 1: one cut.* Take a bin with left end $k$, length $L$, increment $D$ and slope $s=D/L$. Let $\Delta=W(k+h)-W(k)$ be the increment over its first cell. For the midpoint of this cell
$$W(k+\tfrac h2)=W(k)+\tfrac12\Delta+\tfrac12\sqrt h\,g,\qquad g\sim N(0,1),$$
and $g$ is independent of $W$ on $h\mathbb Z$. The distance to the chord of the bin is
$$c+\tfrac12\sqrt h\,g,\qquad c=\tfrac12(\Delta-sh).$$
Here $\alpha=\frac h2$ and $\beta=L-\frac h2\ge\frac h2$, so $\alpha\beta\ge\frac{h^2}4$ and $\frac w{\alpha\beta}\ge\frac1\alpha=\frac2h$. If the distance is at most $\frac{h^2}{16}$, then by (1.1) a cut lowers the cost by at least
$$\frac2h\Bigl(\frac{h^4}{64}-\frac{h^4}{256}\Bigr)=\frac{3h^3}{128}.$$
Let $\Gamma\ge0$ be the mean over $g$ of the positive part of the gain of this cut. For $R>0$ put
$$p=\min_{|c|\le R}\mathbb P\bigl(|c+\tfrac12\sqrt h\,g|\le\tfrac{h^2}{16}\bigr)\ge\frac{h^{3/2}}{4\sqrt{2\pi}}\exp\Bigl(-\frac{(2R+h^2/8)^2}{2h}\Bigr)>0,\qquad\kappa=\frac{3h^3}{128}\,p .$$
Then $\Gamma\ge\kappa$ if $|c|\le R$. In all cases
$$\Gamma\ge\kappa\Bigl(1-\frac{c^2}{R^2}\Bigr).\tag{2.1}$$

*Step 2: a linear bound per bin.* First $c^2\le\frac12\Delta^2+\frac12s^2h^2$, and $s^2h^2=\frac{D^2}L\cdot\frac{h^2}L\le h\frac{D^2}L$, since $L\ge h$. Second, for $A>0$ the inequality $L\le\frac23A+\frac{L^3}{3A^2}$ holds, by the arithmetic and geometric mean of $A,A,L^3/A^2$. So $1\ge\frac{3L}{2A}-\frac{L^3}{2A^3}$. Put both in (2.1):
$$\Gamma\ge\kappa\Bigl(\frac{3}{2A}L-\frac6{A^3}\cdot\frac{L^3}{12}-\frac h{2R^2}\cdot\frac{D^2}L-\frac{\Delta^2}{2R^2}\Bigr).$$

*Step 3: sum.* Cut each bin where that pays. The cuts are in different bins, so the gains add. The sum of $\Delta^2$ over the bins is at most the sum over all cells. So for every path on $h\mathbb Z$
$$\mathbb E\bigl[V_{2r}(\ell)\mid W|_{h\mathbb Z}\bigr]\le V_r(\ell)-\kappa\Bigl(\frac{3\ell}{2A}-\Bigl(\frac6{A^3}+\frac h{2R^2}\Bigr)V_r(\ell)-\frac1{2R^2}\sum_{j=1}^M\bigl(W(jh)-W((j-1)h)\bigr)^2\Bigr).\tag{2.2}$$
Take the mean. The last sum has mean $\ell$, and $\mathbb EV_r(\ell)\le K\ell$. Choose
$$A=\sqrt{8K},\qquad R^2=\tfrac43A(1+hK).$$
Then $\frac{6K}{A^3}=\frac3{4A}$ and $\frac{hK+1}{2R^2}=\frac3{8A}$. Hence
$$\mathbb EV_{2r}(\ell)\le\mathbb EV_r(\ell)-\frac{3\kappa}{8A}\,\ell .$$
Divide by $\ell$ and let $\ell\to\infty$:
$$\varphi(2r)\le\varphi(r)-\frac{3\kappa}{8A}<\varphi(r).\qquad\square$$

**What the proof uses.** (A1), (A2), $\varphi(2r)\ge C$, the split identity, and the law of the halved cells. For the last: if $g,g'$ are independent standard sequences, the half cells $\frac{g_j+g_j'}{\sqrt2},\frac{g_j-g_j'}{\sqrt2}$ are again independent standard, and their sums give back $\sqrt2g_j$. It uses only second moments and a lower bound for a Gaussian density on an interval. No limit theorem for paths, no localization and no ergodic theorem is used. Bound (2.2) holds for each path, and its right side does not mention the chosen partition. So no measurable choice of an optimal partition is needed.

**The general constant.** With coefficients $a,b>0$ the strict inequality $c(a,b,\delta)>C(ab)^{2/3}$ follows by scaling (`gridC_scale`).

**What it gives.** $\varphi$ is continuous, so $\varphi-C$ is bounded below by a positive number on each compact subset of $(0,\infty)$. This is what the existence of the best placement needs ([placement.md](placement.md), section 1): the minimizer $R(t)$ tends to infinity with $t$.

This agrees with the plan in [wip/best-placement.md](wip/best-placement.md), which has the same cut. The difference is the explicit linear bound in step 2.

## 3. Deterministic lemmas

$K$ is from now on a constant that may change from line to line. It does not depend on $r$, $q$, $\ell$ or $\theta$. For an interior knot put $\kappa_i=s_{i+1}-s_i$ and $\lambda_i=L_i+L_{i+1}$. Then $\sum_i\lambda_i\le2\ell$.

**Lemma 3 (optimal knots).** Let $P$ minimize $F_\varepsilon$, $\varepsilon>0$, over partitions with knots in a given finite set. At each interior knot, with $a=L_i$ and $b=L_{i+1}$,
$$|\kappa_i|\le\tfrac12\lambda_i,\qquad ab\ge\sqrt{2\varepsilon},\qquad\frac1a+\frac1b\le\frac{\lambda_i}{\sqrt{2\varepsilon}}.$$

*Proof.* The partition without this knot is allowed. Here $D=\pm\kappa_i\frac{ab}{a+b}$ in (1.1). So
$$0\le\frac{ab(a+b)}4-\kappa_i^2\frac{ab}{a+b}-\varepsilon\Bigl(\frac1a+\frac1b-\frac1{a+b}\Bigr).$$
The bracket is positive, which gives the first claim. If $a\le b$, the bracket is at least $\frac1a$ and $\frac{ab(a+b)}4\le\frac{ab^2}2$. So $2\varepsilon\le a^2b^2$. The third claim is $\frac{a+b}{ab}\le\frac{a+b}{\sqrt{2\varepsilon}}$. $\square$

**Lemma 4 (the price of the penalty).** If $\ell\ge\varepsilon^{1/4}$, then $\min F\le\min F_\varepsilon\le\min F+K\sqrt\varepsilon\,\ell$ over partitions of $[0,\ell]$ with knots in the same finite set.

*Proof.* Take an optimal partition for $F$ and merge bins. By the inequality of Cauchy and Schwarz merging does not raise $\sum D_i^2/L_i$. It remains to bound the growth of $\sum L_i^3/12$ plus the new $\sum\varepsilon/L_i$. Let $s=\varepsilon^{1/4}$. A bin is big if $L\ge s$. Take a maximal run of small bins, of total length $a$.

* If $a\ge s$, cut the run into groups of length $w\in[s,3s)$: collect bins until the length is at least $s$, and add a remainder shorter than $s$ to the last group. A group costs at most $\frac{w^3}{12}+\frac\varepsilon w\le\frac34s^2w+s^3\le2s^2w$.
* If $a<s$, the run touches a big bin, because $\ell\ge s$. Give it to the big bin $L$ on its left, or on its right if there is none on the left. A big bin gets at most two runs. If $aL\ge s^2$, make the run one bin. It costs at most $\frac{a^3}{12}+\frac\varepsilon a\le s^2a+s^2L$. If $aL<s^2$, merge the run into the big bin.

A big bin that takes in runs gets a length $\hat L\le L+2s\le3L$, and $\frac{\hat L^3-L^3}{12}\le\frac{\hat L^2(\hat L-L)}4\le\frac94L^2(\hat L-L)\le\frac92s^2L$. Also $\frac\varepsilon{\hat L}\le s^3\le s^2L$. Add up: at most $Ks^2\ell$. $\square$

**Lemma 5 (blocks).** Let $u\mathbb Z\subset\frac1N\mathbb Z$ with $1\le u<2$, and $\ell\in u\mathbb N$. Then $\mathbb EV_N(\ell)\le\ell\varphi(N)+K$.

*Proof.* We show $\mathbb EV_N(\ell_1)+\mathbb EV_N(\ell_2)\le\mathbb EV_N(\ell_1+\ell_2)+K$ for $\ell_1,\ell_2\in u\mathbb N$, both positive. Then $n\mapsto\mathbb EV_N(nu)-K$ is superadditive, and each value is at most $nu$ times the limit $\varphi(N)$.

Let $z=\ell_1$, and take an optimal partition of $[0,\ell_1+\ell_2]$. Let $p$ be its last knot $\le z-u$, and $p'$ its first knot $\ge z+u$. Put $t=z-u-p$ and $t'=p'-z-u$. The bins between $p$ and $p'$ cost at least $\frac{t^3+t'^3}{12}$: either one bin covers $[p,p']$, or the first of them is longer than $t$ and the last one longer than $t'$. Keep all knots up to $p$ and from $p'$ on. Drop those in between, and add $z$. Now join $p$ to $z$. Let $O(v)=\sup_{|y|\le v}|W(z+y)-W(z)|$.

* If $t<\frac u2$, use the bin $[p,z]$. It costs at most $K+KO(4)^2$.
* If $\frac u2\le t<8u$, use $[p,z-u]$ and $[z-u,z]$. They cost at most $\frac{t^3}{12}+K+KO(20)^2$.
* If $t\ge8u$, use also a point of $u\mathbb Z$ within $\frac u2$ of the middle of $[p,z-u]$. The two pieces are at most $\frac9{16}t$ long, so their cubes add up to at most $(\frac9{16})^2t^3<0.32\,t^3$. All bins have length at least $1$. So the cost is at most $\frac{t^3}{12}-\frac{t^3}{18}+K+KO(2t)^2$.

So the join costs at most $\frac{t^3}{12}+Y$ with $Y=K+KO(20)^2+\sup_{v\ge8}(KO(2v)^2-\frac{v^3}{18})^+$. The mean of the last term is at most a sum over $v=2^j$ of $\mathbb E(KO(4v)^2-\frac{v^3}{18})^+\le K\,\mathbb EO(4v)^4/v^3\le K/v$. So $\mathbb EY\le K$. The other side is the same. $\square$

## 4. Upper bound

### 4.1 Set-up

Let $r\ge r_0$ and $q\ge2$ an integer. For $1\le r<r_0$ use $\varphi(r)\le K_r\le r_0+1$. Put
$$u=\frac{\lceil r\rceil}r\in[1,2),\qquad\ell=u\lceil\sqrt r\rceil\in[\sqrt r,4\sqrt r],\qquad\varepsilon=\frac1{2r},\qquad\sqrt{2\varepsilon}=r^{-1/2}.$$
The coarse mesh is $\frac1r\mathbb Z$. It contains $u\mathbb Z$. The fine mesh is $\frac1{qr}\mathbb Z$. A *cell* is an interval of length $\frac1r$ of the coarse mesh in $[0,\ell]$. There are at most $4r^{3/2}$.

For a set $S$ of cells a point is *allowed* if it is in the coarse mesh, or a fine point inside a cell of $S$. Let $V(W;S)$ be the minimum of $F_\varepsilon$ over partitions of $[0,\ell]$ with allowed knots, and $P(W;S)$ the minimizer, the first one in a fixed order. We write $\kappa_i(W;S)$ and $\lambda_i(W;S)$ for its kinks and lengths.

Let every cell be in $S_\theta$ with probability $\theta$, independently of each other and of $W$. Put $f(\theta)=\mathbb EV(W;S_\theta)$, a polynomial in $\theta$. Then
$$-f'(\theta)=\sum_c\mathbb E\,G_c,\qquad G_c=V(W;S_\theta\setminus c)-V(W;S_\theta\cup c)\ge0 .$$

**Proposition 6.** $f(0)-f(1)\le K\ell r^{-1/2}$.

*Proof of the upper half of Theorem 2.* $f(0)$ belongs to the coarse mesh and $f(1)$ to the fine mesh. By (A1), Proposition 6, Lemma 4 and Lemma 5
$$\ell\varphi(r)\le\mathbb EV_r(\ell)\le f(0)\le f(1)+K\ell r^{-1/2}\le\mathbb EV_{qr}(\ell)+K\ell r^{-1/2}\le\ell\varphi(qr)+K+K\ell r^{-1/2}.$$
Divide by $\ell\ge\sqrt r$ and let $q\to\infty$. $\square$

### 4.2 A good event

*Scales.* Let $n_m=2^{m+1}$ for $m\ge0$. Let $\rho_0=1$, and let $\rho_{m+1}$ be an odd integer with
$$10^4n_m^4\le\frac{\rho_{m+1}}{\rho_m}\le2\cdot10^4n_m^4 .$$
Put $w_m=\rho_m/r$. For a cell $c$ let $C_m(c)$ be $c$ with $\frac{\rho_m-1}2$ cells added on each side, so $C_0(c)=c$ and $C_m(c)$ has length $w_m$. Let $W$ be defined on the whole line. The *level* is
$$\mathrm{lev}_m(c)=w_m^{-1/2}\sup_{t\in C_m(c)}|W(t)-W(\text{left end of }C_m(c))| .$$
Let $M$ be the first index with $n_M^2\ge K_1\log r$. Then $M\le K\log\log r$ and $\rho_{M+1}\le(Kn_M^4)^{M+1}\le e^{K(\log\log r)^2}\le r^{1/32}$.

*The event.* $\mathcal G$ is the event that

* (G1) $|W(t)-W(s)|\le r^{1/32}|t-s|^{1/2}$ for all $s,t\in[0,\ell]$ with $|t-s|\ge\frac1r$;
* (G2) for every $S$, all bins of $P(W;S)$ are at most $r^{1/8}$ long;
* (G3) $\mathrm{lev}_M(c)<n_M$ and $\mathrm{lev}_{M+1}(c)<n_{M+1}$ for all $c$.

**Lemma 7.** (a) $\mathbb P(\mathcal G^c)\le Kr^{-20}$ if $K_1\ge43$ and $r\ge r_0$. Here $K_1$ is fixed first, and then $r_0$. The bound does not depend on $q$. (b) On (G1) and (G2), for every $S$, the bins and slopes of $P(W;S)$ satisfy
$$L_i\ge r^{-5/8},\qquad|s_i|\le r^{11/32}.\tag{4.1}$$

*Proof.* (G1). For $0\le i<j\le r\ell$ the oscillation of $W$ on $[\frac ir,\frac jr]$ exceeds $\frac12r^{1/32}(\frac{j-i}r)^{1/2}$ with probability at most $4e^{-r^{1/16}/32}$. There are at most $Kr^3$ pairs. Two points with $|t-s|\ge\frac1r$ lie in such an interval of length at most $|t-s|+\frac2r\le3|t-s|$, and $\frac{\sqrt3}2<1$.

(G2). Let $[s,t]$ be a bin of $P(W;S)$ with $L=t-s\ge13$. The points $iu$ with $\lceil s/u\rceil+1\le i\le\lfloor t/u\rfloor-1$ are allowed for every $S$. They cut the bin into at most $L$ pieces, each of length in $[u,2u]$. A piece has $\frac{\text{length}^3}{12}\le6$ and penalty at most $\frac12$. Let $O_j$ be the oscillation of $W$ on $[ju,(j+1)u]$. Every piece lies in two neighbouring lattice intervals, and different pieces use different ones. So its squared increment is at most $2O_j^2+2O_{j+1}^2$. By optimality
$$\frac{L^3}{12}\le\frac{13}2L+2\sum_{j\in J}O_j^2,\qquad\text{so}\quad\sum_{j\in J}O_j^2\ge\frac{L^3}{48},$$
where $J$ is a run of $n$ lattice intervals with $\frac L2\le n\le2L$. Now $O_j$ is at most twice the supremum of a Brownian motion on $[0,2]$, so $\mathbb P(O_j^2\ge32y)\le4e^{-2y}$ and $\mathbb Ee^{O_j^2/32}\le5$. For a fixed run the probability is at most $5^ne^{-L^3/1536}\le5^ne^{-n^3/12288}$. If a bin is longer than $r^{1/8}$, then $n\ge\frac12r^{1/8}$. There are at most $Kr$ runs. The sum is less than $Kr^{-20}$.

(G3). $\mathbb P(\mathrm{lev}_m(c)\ge n)\le4e^{-n^2/2}$, and there are at most $4r^{3/2}$ cells. With $n^2\ge K_1\log r$ the sum is at most $32\,r^{3/2-K_1/2}\le32\,r^{-20}$.

(b) $\ell\ge\sqrt r>r^{1/8}$, so there is an interior knot, and every bin has a neighbour. By Lemma 3 $L_i\ge r^{-1/2}/r^{1/8}$. By (G1) $|s_i|\le r^{1/32}L_i^{-1/2}\le r^{1/32+5/16}$. $\square$

*The bad event.* For any path and any $S$ all minima are at most the cost of one bin,
$$Q(W)=\frac{\ell^3}{12}+\frac{W(\ell)^2+\varepsilon}\ell,\qquad(\mathbb EQ^2)^{1/2}\le Kr^{3/2}.\tag{4.2}$$
So an event of probability $Kr^{-20}$ contributes at most $Kr^{3/2-10}$ to the mean of one $G_c$, and at most $Kr^{-6}$ to the sum over the cells.

### 4.3 Moving knots

**Lemma 8.** Let (G1) and (G2) hold for the path $Y$, and $P=P(Y;S)$. Let $1\le\rho\le r^{1/32}$. Move the interior knots $k_i$, $i\in I$, to points $k_i+u_i$ with $|u_i|\le\rho/r$. Let $Y'$ be a path that agrees with $Y$ at the other knots, and let $x_i=Y'(k_i+u_i)-Y(k_i)$ with $|x_i|\le yr^{-1/2}$. Then the new partition $P'$ satisfies
$$F_\varepsilon(P',Y')\le V(Y;S)+K\sum_{i\in I}\lambda_i\bigl((y+y^2)r^{-1/2}+r^{-5/8}\bigr).$$

*Proof.* Put $u_i=x_i=0$ for $i\notin I$ and at the two ends. Let $v_i=u_i-u_{i-1}$ and $L_i'=L_i+v_i$. By (4.1) $|v_i|\le\frac{2\rho}r\le\frac12L_i$, so the order of the knots is kept. Let $z_i=x_i-x_{i-1}-s_iv_i$. Then $D_i'=s_iL_i'+z_i$ and
$$\frac{D_i'^2}{L_i'}-\frac{D_i^2}{L_i}=2s_i(x_i-x_{i-1})-s_i^2v_i+\frac{z_i^2}{L_i'} .$$
Sum by parts:
$$\sum_i\Bigl(\frac{D_i'^2}{L_i'}-\frac{D_i^2}{L_i}\Bigr)=-2\sum_{i\in I}\kappa_ix_i+\sum_{i\in I}\kappa_i(s_i+s_{i+1})u_i+\sum_i\frac{z_i^2}{L_i'} .$$
By Lemma 3 and (4.1), for each $i\in I$:

* $2|\kappa_ix_i|\le\lambda_iyr^{-1/2}$.
* $|\kappa_i(s_i+s_{i+1})u_i|\le\lambda_ir^{11/32}r^{1/32-1}=\lambda_ir^{-5/8}$.
* $z_i^2\le4(x_i^2+x_{i-1}^2+s_i^2u_i^2+s_i^2u_{i-1}^2)$ and $\frac1{L_i'}\le\frac2{L_i}$. So the third sum is at most $8\sum_{i\in I}(y^2r^{-1}+r^{-5/4})(\frac1{L_i}+\frac1{L_{i+1}})$, and the last factor is at most $\lambda_ir^{1/2}$. This gives $8\lambda_i(y^2r^{-1/2}+r^{-3/4})$.
* Cubes: $\frac{L_i'^3-L_i^3}{12}\le\frac12|v_i|L_i^2$. In total at most $\frac12|u_i|(L_i^2+L_{i+1}^2)\le\frac\rho rr^{1/8}\lambda_i\le\lambda_ir^{-27/32}$ per moved knot.
* Penalty: $\frac\varepsilon{L_i'}-\frac\varepsilon{L_i}\le\frac{2\varepsilon|v_i|}{L_i^2}\le\frac\varepsilon{L_i}\cdot4r^{1/32-1+5/8}$. In total at most $K\varepsilon\lambda_ir^{1/2}r^{-11/32}\le K\lambda_ir^{-27/32}$ per moved knot. $\square$

If $y=0$, only the term $r^{-5/8}$ is left. This is used below: a tent is added to the path so that the value at the new knot is exactly right. Then no large value has to be paid for.

### 4.4 Proof of Proposition 6

Fix $\theta$ and write $S=S_\theta$. Take a cell $c$. On $\mathcal G$ let $m=m(c)$ be the largest index in $\{0,\dots,M+1\}$ with $\mathrm{lev}_m(c)\ge n_m$, and $m=-1$ if there is none. By (G3) $m\le M-1$. Put
$$D=C_{m+1}(c),\qquad E=C_{m+2}(c),\qquad n=n_{m+1}.$$
So $\mathrm{lev}_{m+1}(c)<n$ and $\mathrm{lev}_{m+2}(c)<2n$. The lengths are $w_D=w_{m+1}$ and $w_E=w_{m+2}\ge10^4n^4w_D$, and both are at most $r^{1/32-1}<r^{-5/8}$.

**Step 1: the knot.** Let $\mathcal G$ hold and $G_c>0$. Then $P^+=P(W;S\cup c)$ has a knot $k$ inside $c$. By (4.1) it has no other knot in $E$, and $E\subset[0,\ell]$, because $0$ and $\ell$ are also knots.

*Definition of $\lambda_c$.* For every path let $\lambda_c$ be the sum of $\lambda_i(W;S\cup c)$ over all knots of $P(W;S\cup c)$ in the interior of $c$. In the case above it is the $\lambda$ of $k$.

*A fixed pair $(c,m)$.* The intervals $D$ and $E$ depend on $c$ and $m$ only, not on the path. From here to the end of Step 5 fix $c$ and $m\in\{-1,\dots,M-1\}$ with $E\subset[0,\ell]$. For all other pairs $G_c1_{\mathcal G}1_{m(c)=m}=0$, as just shown. The objects $X$, $\psi$, $G^0$, $\bar B_1$ and $\bar B_2$ below are defined for every path. Since $E\subset[0,\ell]$, the function $\psi$ is $0$ at $0$ and $\ell$, and $X=W$ there. The inequalities of Steps 3 and 4 up to (4.3) are claimed on $\mathcal G\cap\{m(c)=m\}\cap\{G_c>0\}$.

**Step 2: a typical path.** On $D$ the path is $W=\text{chord}+b$ with a Brownian bridge $b$ that is independent of $W$ outside the interior of $D$. Let $b'$ be a bridge on $D$, conditioned to $\sup|b'|\le2\sqrt{w_D}$, and independent of everything else. The condition has probability at least $1-2e^{-8}\ge\frac12$. Let $X$ be $W$ outside $D$ and $\text{chord}+b'$ on $D$.

**Step 3: a tent.** Let $\psi=1$ on $D$, $\psi=0$ outside $E$, and linear in between. Let $e$ be the left end of $c$, and $h^*=W(k)-X(e)$. Since $|W(k)-W(\text{left end of }D)|\le n\sqrt{w_D}$ and $|X(e)-W(\text{left end of }D)|\le(n+2)\sqrt{w_D}$,
$$|h^*|\le H:=3n\sqrt{w_D}.$$
The path $X+h^*\psi$ has the value $W(k)$ at $e$. It equals $W$ at the other knots of $P^+$, since none of them is in $E$. These knots are allowed for $S$, and so is $e$, a point of the coarse mesh. So Lemma 8 for $Y=W$, with $S\cup c$ and $x=0$, gives
$$V(X+h^*\psi;S)\le V(W;S\cup c)+K\lambda_cr^{-5/8}.$$

**Step 4: the comparison.** Let $G^0$ be the least $F_\varepsilon$ over partitions with knots allowed for $S$ and none inside $D$. It is the same for $W$ and for $X$. Such partitions are allowed for $S\setminus c$, so $V(W;S\setminus c)\le G^0$. Hence
$$G_c\le\underbrace{G^0-V(X;S)}_{B_1}+\underbrace{V(X;S)-V(X+h^*\psi;S)}_{B_2}+K\lambda_cr^{-5/8}.\tag{4.3}$$

*Bound for $B_2$.* The function $h\mapsto V(X+h\psi;S)$ is a minimum of finitely many polynomials. Where it is differentiable, its derivative is that of $F_\varepsilon(P,X+h\psi)$ for any minimizer $P$. By parts this is $-2\sum_i\kappa_i\psi(k_i)$. So
$$B_2\le\bar B_2:=\int_{-H}^H2\sum_{k_i\in E}|\kappa_i(X+h\psi;S)|\,dh .$$

*Bound for $B_1$.* Let $\Delta_D$ be the increment of $W$ over $D$, which is also that of $X$. Suppose $|\Delta_D|\le n\sqrt{w_D}$, and that (G1) and (G2) hold for $X$. The first condition holds on $\mathcal G\cap\{m(c)=m\}$. By (4.1) for $X$ the points $0$, $\ell$ and the knots of $P(X;S)$ are at least $r^{-5/8}>w_D$ apart. So $P(X;S)$ has at most one knot inside $D$. If there is none, $B_1=0$. If there is one, move it to the left end of $D$. This point is in the coarse mesh, it is not $0$, and it is not yet a knot, since it is closer than $w_D$ to the moved knot. The value changes by at most $|\Delta_D|+2\sqrt{w_D}\le(n+2)\sqrt{w_D}$, so $y=(n+2)\rho_{m+1}^{1/2}$ in Lemma 8, and
$$B_1\le\bar B_1:=Kn^2\rho_{m+1}r^{-1/2}\sum_{k_i\in D}\lambda_i(X;S).$$
If (G1) or (G2) fails for $X$, use $B_1\le Q(W)$, see (4.2). By (i) below the law of $X$ has a density at most $2$ with respect to that of $W$. So this event has probability at most $Kr^{-20}$, for each pair $(c,m)$.

**Step 5: the mean for one pair.** The following three facts are used. Let $\mathcal F$ be generated by $W$ outside the interior of $D$, by $S$ and by $b'$. Then $X$, $\Delta_D$, $\bar B_1$ and $\bar B_2$ are $\mathcal F$-measurable, and $b$ is independent of $\mathcal F$. The height $h^*$ depends on $b$, but $\bar B_2$ does not contain it. Let
$$\mathcal N=\Bigl\{\sup_{t\in E}|X(t)-X(\text{left end of }E)|\le3n\sqrt{w_E}\Bigr\}.$$
On $\mathcal G\cap\{m(c)=m\}$ we have $\mathrm{lev}_m(c)\ge n_m$ (if $m\ge0$), $|\Delta_D|\le n\sqrt{w_D}$, and $\mathcal N$. For $\mathcal N$: outside $D$ the bound is $2n\sqrt{w_E}$, and on $D$ the chord lies between two such values and $|b'|\le2\sqrt{w_D}$.

* (i) *Typical paths.* $\mathbb E\Phi(X,S)\le2\,\mathbb E\Phi(W,S)$ for $\Phi\ge0$, since $X$ is $W$ conditioned on an event of probability at least $\frac12$.
* (ii) *Rare levels.* If $|\Delta_D|\le n\sqrt{w_D}$, then $\mathbb P(\mathrm{lev}_m(c)\ge n_m\mid\mathcal F)\le p_m:=6e^{-n_m^2/32}$ for $m\ge0$. Put $p_{-1}=1$. *Proof.* Over $C_m\subset D$ the chord changes by at most
$$n\sqrt{w_D}\,\frac{w_m}{w_{m+1}}=2n_m\sqrt{w_m}\Bigl(\frac{\rho_m}{\rho_{m+1}}\Bigr)^{1/2}\le\frac{2n_m}{100n_m^2}\sqrt{w_m}\le\tfrac14n_m\sqrt{w_m}.$$
 So $b$ changes by at least $\frac34n_m\sqrt{w_m}$ from the left end of $C_m$. Write $b(t)=B(t)-\frac t{w_D}B(w_D)$ with a Brownian motion $B$. Then $B$ changes by $\frac12n_m\sqrt{w_m}$ on $C_m$, with probability at most $4e^{-n_m^2/8}$, or $|B(w_D)|\frac{w_m}{w_D}\ge\frac14n_m\sqrt{w_m}$, which implies $|B(w_D)|\ge\frac14n_m\sqrt{w_D}$ and has probability at most $2e^{-n_m^2/32}$.
* (iii) *Shifted paths.* For $\Phi\ge0$ and $|h|\le H$ we have $\mathbb E[\Phi(X+h\psi,S)1_{\mathcal N}(X)]\le K\,\mathbb E\Phi(W,S)$. *Proof.* By (i), applied to $w\mapsto\Phi(w+h\psi,S)1_{\mathcal N}(w)$, the left side is at most $2\,\mathbb E[\Phi(W+h\psi,S)1_{\mathcal N}(W)]$. By the Cameron and Martin formula this equals
$$2\,\mathbb E\bigl[\Phi(W,S)1_{\mathcal N}(W-h\psi)e^{N-\sigma^2/2}\bigr],\qquad N=h\int\psi'\,dW .$$
 The two legs of $\psi$ have length $\frac{w_E-w_D}2\ge\frac{w_E}4$. If the indicator is $1$, the increments of $W$ over the legs are at most $3n\sqrt{w_E}+|h|$ and $6n\sqrt{w_E}+|h|$. So
$$|N|\le\frac{4H}{w_E}\bigl(9n\sqrt{w_E}+2H\bigr)=108n^2\Bigl(\frac{w_D}{w_E}\Bigr)^{1/2}+72n^2\frac{w_D}{w_E}\le2 .$$

Use (4.3), then (ii) given $\mathcal F$, then (i) for $\bar B_1$ and (iii) for $\bar B_2$. Apart from the bad events,
$$\mathbb E\bigl[G_c1_{\mathcal G}1_{m(c)=m}\bigr]\le Kp_m\,\mathbb E\Bigl[n^2\rho_{m+1}r^{-1/2}\sum_{k_i\in D(c)}\lambda_i(W;S)+H\sum_{k_i\in E(c)}|\kappa_i(W;S)|\Bigr]+Kr^{-5/8}\,\mathbb E\bigl[\lambda_c1_{m(c)=m}1_{\mathcal G}\bigr].$$

**Step 6: the sum over the pairs.** Sum over the cells $c$ and over $-1\le m\le M-1$. Pairs with $E\not\subset[0,\ell]$ contribute nothing on $\mathcal G$. The bad event for $X$ contributes at most $Kr^{3/2-10}$ for each pair. There are at most $4r^{3/2}(M+1)\le Kr^{3/2}\log\log r$ pairs, so this is at most $Kr^{-6}$ in total. The event $\mathcal G^c$ also gives at most $Kr^{-6}$, by 4.2. All sums on the right are taken for the same partition $P(W;S)$. A knot lies in at most $2\rho_{m+2}$ of the intervals $E(c)$ and in at most $2\rho_{m+1}$ of the $D(c)$. For every path $\sum_i\lambda_i\le2\ell$, and $\sum_i|\kappa_i|\le\ell$ by Lemma 3. With $H=3n\rho_{m+1}^{1/2}r^{-1/2}$ and the bad events
$$-f'(\theta)\le K\ell r^{-1/2}\sum_{m\ge-1}p_m\,n_{m+1}^2\rho_{m+2}^2+Kr^{-5/8}\,\mathbb E\sum_c\lambda_c+Kr^{-5}.$$
Here $p_m=6e^{-4^{m+1}/32}$ and $\rho_{m+2}\le(K2^{4m})^{m+2}$ for $m\ge1$. So the series converges.

**Step 7: the bound for $\lambda_c$.** By its definition $\lambda_c$ is a function of $W$ and $S_\theta\cup c$, for every path. The event $c\in S_\theta$ is independent of $W$ and of the other cells, and on it $S_\theta\cup c=S_\theta$. So
$$\mathbb E\sum_c\lambda_c=\frac1\theta\,\mathbb E\sum_c\lambda_c1_{c\in S_\theta}\le\frac1\theta\,\mathbb E\sum_i\lambda_i(W;S_\theta)\le\frac{2\ell}\theta .$$
Therefore
$$-f'(\theta)\le K\ell r^{-1/2}+\frac{K\ell r^{-5/8}}\theta+Kr^{-5}.$$
Integrate over $[r^{-4},1]$. The second term gives $K\ell r^{-5/8}\log r\le K\ell r^{-1/2}$. For $\theta\le r^{-4}$ use $-f'\le4r^{3/2}\,\mathbb EQ\le Kr^3$. This part gives at most $Kr^{-1}$. $\square$

## 5. Lower bound

We show $\varphi(r)-\varphi(2r)\ge c\,r^{-1/2}$ for $r\ge r_0$ with some $c>0$. Then $\varphi(r)-C\ge cr^{-1/2}$ for these $r$. For $1\le r<r_0$ let $q=\lceil r_0\rceil$. Then $\varphi(r)-C\ge\varphi(qr)-C\ge c(qr)^{-1/2}$. Only $F=F_0$ is used in this section.

### 5.1 A local event

Fix $\theta=\frac15$, $T=20$, $c_0=\frac1{40}$ and $B=600$. Let $\varrho\le\frac1{120}$ be a small constant, chosen in Lemma 9. Then $B\varrho\le5$. Let $\sigma=\frac1r$ with $\sigma\le\varrho^2$ and $B\sigma\le\frac12\sigma^{1/2}$, which holds for $r\ge r_0(\varrho)$. By the second bound condition 2 below holds at $t=\pm\sigma$ whenever condition 1 does. For $e\in\sigma\mathbb Z$ let $\widetilde W(t)=W(e+t)-W(e)$. The event $A_e$ says for the mesh points $t\in\sigma\mathbb Z$, on both sides of $0$:

1. $\widetilde W(\pm\sigma)\in[\sigma^{1/2},2\sigma^{1/2}]$;
2. $\widetilde W(t)\ge B|t|$ for $0<|t|\le\varrho$;
3. $\widetilde W(t)\ge5$ for $\varrho\le|t|\le1-\varrho$, and $-1\le\widetilde W(t)\le7$ for $|t|\le1$;
4. $|\widetilde W(t)+\theta|\le\varrho$ for $1\le|t|\le T$, and $|\widetilde W(t)+\theta|\le\varrho+|t|-T$ for $|t|\ge T$;
5. $|\widetilde W(t+\sigma)-\widetilde W(t)|\le\varrho$ for $1-2\varrho\le|t|\le1+\varrho$.

So the path has an excursion on each side of $e$, touches down at $e$ at height $0$, and is flat at height $-\theta$ outside.

**Lemma 9a.** For fixed $\varrho$ there are $c>0$ and $r_0$ with $\mathbb P(A_e)\ge c\sigma$ for $r\ge r_0$.

*Proof.* The two sides are independent and have the same law. We show that one side, $t>0$, has probability at least $c\sigma^{1/2}$. Condition 1 has a fixed probability. Let $t_1\le\frac\varrho2$ be a small constant with $2Bt_1\le\min(\frac1{10}\sqrt{t_1},\frac1{10})$. Put
$$Y(v)=\widetilde W(\sigma+v)-B(\sigma+v),\qquad y_0=Y(0)\in[\tfrac12\sigma^{1/2},2\sigma^{1/2}].$$

*Near the touching point.* Consider first a Brownian motion $Y$ without drift from $y_0$. By reflection, with $x=y_0/\sqrt{t_1}\le1$, it stays positive on $[0,t_1]$ and ends in $[\sqrt{t_1},2\sqrt{t_1}]$ with probability
$$\int_1^2\sqrt{\tfrac2\pi}\,e^{-(x^2+y^2)/2}\sinh(xy)\,dy\ge x\sqrt{\tfrac2\pi}\,e^{-1/2}\int_1^2ye^{-y^2/2}dy\ge0.2\,x .$$
The probability that it stays positive and exceeds $6$ is at most $x$, the probability to reach $\sqrt{t_1}$ before $0$, times $4e^{-12/t_1}$. So with probability at least $0.1\,x$ it stays in $(0,6)$ and ends in $[\sqrt{t_1},2\sqrt{t_1}]$. The drift $-B$ changes the probability of this event by a factor of at least $e^{-2B\sqrt{t_1}-B^2t_1/2}$. So the event has probability at least $c\,\sigma^{1/2}$. On it, condition 2 holds up to time $\sigma+t_1$, and $\widetilde W\le7$ there.

*After that.* At time $v_1=\sigma+t_1$ the height is $h_1=Bv_1+Y(t_1)$ with $Y(t_1)\in[\sqrt{t_1},2\sqrt{t_1}]$. Take the piecewise linear curve from $(v_1,h_1)$ to $(\varrho,6)$, constant to $1-\varrho$, then linear to $(1-\frac\varrho2,-\theta)$ and constant to $T$. It is above $Bt+\min(\sqrt{t_1},1)$ on $[v_1,\varrho]$. By the Cameron and Martin formula and the small ball estimate, the path stays within $\delta=\min(\frac12\sqrt{t_1},\frac\varrho2)$ of the curve with a probability bounded below, uniformly in $h_1$. This gives conditions 2, 3 and the first part of 4. From $T$ on the path must stay in a cone with a fixed positive opening. This has a fixed positive probability, because $|B_v|-v$ stays below any given positive number with positive probability. Condition 5 fails with a probability that tends to $0$ as $r\to\infty$, also given the path up to $v_1$. So for large $r$ all conditions after $v_1$ hold together with a probability bounded below, given the past. $\square$

*The points are far apart.* Let $e<e'$ satisfy $A_e$ and $A_{e'}$ and $d=e'-e$. Then $d>19$. If $0<d\le\frac12$, conditions 2 and 3 give $W(e')>W(e)$ and $W(e)>W(e')$. If $\frac12<d\le19$, take mesh points $t$ just above $e'+\frac12$ and $t'$ just below $e-\frac12$. They are flat points for the other centre. So $W(e)-\theta+\varrho\ge W(t)\ge W(e')+5$ and $W(e')-\theta+\varrho\ge W(t')\ge W(e)+5$. The sum is a contradiction.

### 5.2 The optimal partition near $e$

**Lemma 9.** Let $\varrho$ be small enough and $r\ge r_0(\varrho)$. Let $A_e$ hold with $[e-T,e+T]\subset[0,\ell]$. Then every optimal partition for $V_r(\ell)$ has a knot at $e$. Its neighbours have distances $\alpha,\beta\in[\frac12,6]$ from $e$ and heights $a,b$ above $W(e)$ with
$$-a\ge c_0\alpha,\qquad-b\ge c_0\beta .$$

*Proof.* Put $e=0$ and write $W$ for $\widetilde W$. In this proof $K$ does not depend on $\varrho$ or $r$. By (1.1) a bin with a point at distance $|D|<\frac{\alpha\beta}2$ from the chord is not optimal.

**(a) There are knots in $[-T,-1]$ and in $[1,T]$.** Suppose there is none in $[-T,-1]$. Then a bin $[k,k']$ has $k<-T$ and $k'>-1$. Let $p$ be a mesh point next to $-10.5$, at distances $\alpha,\beta\ge9$ from $k,k'$. By condition 4 $|W(k)-W(p)|\le2\varrho+(|k|-T)\le\alpha$. By conditions 3 and 4 $|W(k')-W(p)|\le8+\beta$. So
$$|D|\le\frac{\beta\alpha+\alpha(8+\beta)}{\alpha+\beta}=\frac{2\alpha\beta}{\alpha+\beta}+\frac{8\alpha}{\alpha+\beta}\le\Bigl(\frac19+\frac8{162}\Bigr)\alpha\beta<\frac{\alpha\beta}2 ,$$
a contradiction. The other side is the same. Let $A^*$ be the last knot $\le-1$ and $B^*$ the first knot $\ge1$. Put $x=-1-A^*\ge0$ and $x'=B^*-1\ge0$. The heights at $A^*$ and $B^*$ are within $\varrho$ of $-\theta$.

**(b) $x,x'\le5$, and all knots between $A^*$ and $B^*$ are in $Z_-=(-1,-1+\varrho)$, $Z_0=(-\varrho,\varrho)$ or $Z_+=(1-\varrho,1)$.** Compare the section between $A^*$ and $B^*$ with the following one. It has the knot $0$. If $x>2$, it has also the last mesh point $\le-2$. If $x'>2$, it has the first mesh point $\ge2$. The left side costs at most $\frac{27}{12}+(\theta+\varrho)^2$ if $x\le2$, and at most $\frac{(x-1)^3}{12}+1$ if $x>2$. So the new section costs at most
$$\frac{((x-1)^+)^3+((x'-1)^+)^3}{12}+4.8 .$$
The old section costs at least $\frac{x^3+x'^3}{12}$ plus its squares $\sum D_i^2/L_i$. So $x^3-((x-1)^+)^3\le57.6$, which gives $x\le4.9$, and the same for $x'$. The squares are at most $4.8$. If a knot has height $y>0$, the squares are at least $(y+\theta-\varrho)^2\cdot\frac4{x+x'+2}\ge\frac13(y+\theta-\varrho)^2$. So $y<4$. By condition 3 no knot has $\varrho\le|t|\le1-\varrho$.

**(c) A good section.** Let
$$m(x)=\frac{x^3+1}{12}+\frac{\theta^2}{1+x}.$$
*There is a section with the same $A^*,B^*$, the knot $0$, and cost at most $m(x)+m(x')+K\sqrt\varrho$.* Consider the left side.

* Let $x\ge\sqrt\varrho$. Take a mesh point $g\in[-1-\sigma,-1+\varrho]$ whose height is within $\varrho$ of $-\frac\theta{1+x}$. To find it, start at the last mesh point $\le-1$. Its height is at most $-\theta+\varrho$. If this is more than $-\frac\theta{1+x}$, take $g$ there: then the height is within $\varrho$ of $-\frac\theta{1+x}\ge-\theta$. If not, let $g$ be the last mesh point before the first later one whose height is above $-\frac\theta{1+x}$. There is one, since the height is at least $5$ next to $-1+\varrho$. By condition 5 the step is at most $\varrho$, so the height at $g$ is within $\varrho$ of $-\frac\theta{1+x}$. Also $g>A^*$, since $A^*\le-1-\sqrt\varrho$. With the knots $A^*,g,0$ the squares are at most
$$\frac{(\theta-\frac\theta{1+x}+2\varrho)^2}{x-\sigma}+\frac{(\frac\theta{1+x}+\varrho)^2}{1-\varrho}\le\frac{\theta^2x}{(1+x)^2}+\frac{\theta^2}{(1+x)^2}+K\sqrt\varrho=\frac{\theta^2}{1+x}+K\sqrt\varrho .$$
 The cubes are at most $\frac{x^3+1}{12}+K\varrho$.
* Let $x<\sqrt\varrho$. With the knots $A^*,0$ the cost is at most $\frac{(1+x)^3}{12}+\frac{(\theta+\varrho)^2}{1+x}\le m(x)+K\sqrt\varrho$.

**(d) There is a knot in $Z_0$.** If not, one bin goes from a point $\le-1+\varrho$ to a point $\ge1-\varrho$. The cubes are at least $\frac{x^3+x'^3+8}{12}-K\varrho$. The section in (c) costs at most $\frac{x^3+x'^3+2}{12}+2\theta^2+K\sqrt\varrho$. This is less for small $\varrho$, since $2\theta^2=0.08<\frac12$. Let $k_1\le k_2$ be the first and the last knot in $Z_0$. By condition 2 their heights are at least $0$. Let $A^\circ$ be the knot before $k_1$ and $B^\circ$ the one after $k_2$.

**(e) The slopes.** Let $\zeta\ge0$ be the height of $k_1$ and $a_0$ that of $A^*$, so $|a_0+\theta|\le\varrho$. We bound the cost of the left part, from $A^*$ to $k_1$, from below.

* *Case 1: $A^\circ\in Z_-$, with height $a$.* Drop the other knots of $Z_-$. This does not raise the squares, and it raises the cubes by at most $\frac{(x+\varrho)^3-x^3}{12}\le K\varrho$. So the left part costs at least
$$\frac{x^3+1}{12}-K\varrho+\frac{(a-a_0)^2}{x+\varrho}+\frac{(\zeta-a)^2}{1+\varrho}
=\frac{x^3+1}{12}-K\varrho+\frac{(\zeta-a_0)^2}{1+x+2\varrho}+(a-y^*)^2\Bigl(\frac1{x+\varrho}+\frac1{1+\varrho}\Bigr),$$
$$y^*=\frac{(1+\varrho)a_0+(x+\varrho)\zeta}{1+x+2\varrho}.$$
* *Case 2: $A^\circ=A^*$.* The left part costs at least $\frac{(1+x-\varrho)^3}{12}+\frac{(\zeta-a_0)^2}{1+x+\varrho}$, and $(1+x)^3\ge1+x^3$.

Since $\zeta-a_0\ge\theta-\varrho$, both are at least $m(x)-K\varrho$. The right part costs at least $m(x')-K\varrho$ in the same way. The section is optimal, so by (c) the left part costs at most $m(x)+K\sqrt\varrho$. In case 1 this gives two things. First $(\zeta-a_0)^2\le\theta^2+K\sqrt\varrho$, so $\zeta\le K\sqrt\varrho$. Second $(a-y^*)^2\le K\sqrt\varrho$. Since $x\le5$,
$$a\le y^*+K\varrho^{1/4}\le-\frac\theta6+K\varrho^{1/4}\le-\frac\theta8 ,$$
and the distance $\alpha$ of $A^\circ$ from $0$ is at most $1$. In case 2 $-a\ge\theta-\varrho$ and $\alpha=1+x\le5.9$. So $-a\ge\frac\theta8\alpha=c_0\alpha$ in both cases. Also $|a|\le\frac14$ and $\alpha\ge1-\varrho$ for small $\varrho$. The right side is the same.

**(f) The only knot in $Z_0$ is $0$.** Let $d$ be the largest $|k|$ of a knot $k\in Z_0$, attained at $k^\circ$. Suppose $d>0$. Replace all knots of $Z_0$ by the knot $0$.

* *Cubes.* The old bins at the two ends of the group are at least $\alpha-d$ and $\beta-d$ long. So the cubes grow by at most $\frac{3d(\alpha^2+\beta^2)}{12}\le18d$.
* *Squares.* Dropping all knots of $Z_0$ but $k^\circ$ does not raise the old squares. The height of $k^\circ$ is at least $Bd$ by condition 2, and its distances to $A^\circ$, $B^\circ$ are at most $\alpha+d$ and $\beta+d$. For the left side
$$\frac{(Bd+|a|)^2}{\alpha+d}-\frac{a^2}\alpha\ge\frac{2Bd|a|}{\alpha+d}-\frac{a^2d}{\alpha^2}\ge d\bigl(1.9\,Bc_0-1\bigr)\ge27d .$$
 The right side is the same. So the squares fall by at least $54d$.

The cost falls, a contradiction. So $d=0$. $\square$

*Order of the constants.* $\theta,T,c_0,B$ are numbers. Then $\varrho$ is chosen small for (c) to (f). Then $t_1$ in Lemma 9a. Then $r_0$.

### 5.3 The gain from the midpoints

Let $P$ be optimal for $V_r(\ell)$. For each $e$ with $A_e$ and $[e-T,e+T]\subset[0,\ell]$ let $e_+=e+\frac1{2r}$. Then
$$W(e_+)-W(e)=\tfrac12\widetilde W(\sigma)+\tfrac12\sigma^{1/2}g,\qquad g\sim N(0,1),$$
with $g$ independent of $W$ on $\sigma\mathbb Z$, so of $P$ and of the events $A_e$. If $g\in[-5,-4]$, the left side is $\xi\sigma^{1/2}$ with $\xi\in[-2,-1]$. Move the knot $e$ to $e_+$ in that case, and not otherwise. By Lemma 9 the cost changes by at most
$$2\xi\sigma^{1/2}\Bigl(\frac{|a|}\alpha+\frac{|b|}\beta\Bigr)+K\sigma\le-4c_0\sigma^{1/2}+K\sigma\le-2c_0\sigma^{1/2}.$$
Different $e$ are more than $19$ apart, and the changed bins are within $6$ of $e$. So the gains add up. There are at least $r(\ell-2T)$ points $e$. By Lemma 9a
$$\mathbb EV_r(\ell)-\mathbb EV_{2r}(\ell)\ge r(\ell-2T)\cdot\frac cr\cdot\mathbb P(-5\le g\le-4)\cdot2c_0r^{-1/2}.$$
Divide by $\ell$ and let $\ell\to\infty$. $\square$

## 6. Numbers

These are checks, not proofs. The runs are small.

*Differences.* An earlier simulation on nested meshes gave $\varphi(r)-\varphi(2r)=0.0775,0.0468,0.0300,\dots,0.0018,0.0012$ for $r=2,4,8,\dots,1024,2048$. The local exponent goes from $0.73$ to about $0.55$. The value $\sqrt r(\varphi(r)-\varphi(2r))/(1-2^{-1/2})$ is $0.19$ at the end and still falls. This agrees with Theorem 2. It does not show a limit.

*The cut of section 2.* One path of 4000 cells for each $h$. "Cut" is the total gain per unit length from one midpoint per bin.

| $h=1/r$ | 4 | 2 | 1 | 0.5 | 0.25 |
|---|---|---|---|---|---|
| $\varphi(r)-\varphi(2r)$ | 0.784 | 0.232 | 0.134 | 0.075 | 0.043 |
| cut | 0.767 | 0.106 | 0.034 | 0.009 | 0.003 |

The cut gets much less than the difference for small $h$. So section 2 does not give the right order.

*Do the optimal knots choose bad cells?* The optimal partition for $\varepsilon=\frac1{2r}$ on a mesh of $8r$ points per unit. $\mathrm{osc}$ is the range of $\sqrt rW$ on the cell of the knot, and the sums are over knots inside cells, per unit length. If the cells were chosen with a large range, the last two rows would grow with $r$.

| $r$ | 4 | 16 | 64 | 256 |
|---|---|---|---|---|
| total length | 24000 | 6400 | 1600 | 160 |
| $\sum\lambda_i$ | 1.70 | 1.70 | 1.70 | 1.73 |
| $\sum\lambda_i\,\mathrm{osc}_i^2$ | 3.85 | 3.88 | 4.03 | 4.10 |
| $\sum\lambda_i$ over $\mathrm{osc}_i>2.5$ | 0.075 | 0.069 | 0.075 | 0.083 |

There is no clear growth. A growth like $\sqrt{\log r}$ is not excluded by so short a range. In the same runs $|\kappa_i|/(\frac12\lambda_i)\le0.96$ and $r^{-1/2}/(L_iL_{i+1})\le0.82$, in agreement with Lemma 3.

## 7. Remarks

*Why the exponent is $\frac12$.* The kinks satisfy $\sum_i|\kappa_i|\le\ell$ however many knots there are. So the many small knots do no harm. The second-order terms need $\sum_i\frac1{L_i}\le K\ell r^{1/2}$. The penalty $\varepsilon=\frac1{2r}$ gives this at a price of $r^{-1/2}$.

*What did not work.* Rounding each knot costs $|\kappa_i|$ times the range of the path on its cell. The knots are chosen after the path is seen, so the range could be large. The maximum over all cells gives only $r^{-1/2}\sqrt{\log r}$. Section 4.4 removes the logarithm. Gaussian integration by parts on the cells bounds $\sum\kappa_iB(k_i)$ from the wrong side.

*The limit.* Open. Theorem 2 gives $0<\liminf r^{1/2}(\varphi(r)-C)\le\limsup r^{1/2}(\varphi(r)-C)<\infty$. A proof would need the joint limit of the kinks of order one and of the path near them, and that small bins do not contribute.

*Monotonicity.* It is not known that $\varphi$ is monotone. Theorem 1 gives $\varphi(2r)<\varphi(r)$ only.

## 8. What suits Lean

* Section 2 is done: `GridGeneral/BestStrict.lean` has $\varphi(2r)<\varphi(r)$ (`phi_double`) and `sharpC < gridC 1 1 d` for $d>0$ (`sharpC_lt_gridC`).
* Lemmas 3 and 4 and the identity in Lemma 8 are finite and deterministic.
* Lemma 5 is close to the block lemmas for `gridC`.
* Section 5: Lemma 9 is elementary but long. Lemma 9a needs the reflection principle.
* Section 4.4 is the hardest. On the fine mesh it is about finitely many Gaussian variables, a conditioned bridge and a shift.
