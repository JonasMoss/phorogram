# The constant in the mean bin count

This settles conjecture 1 of [count-law.md](count-law.md) for the linear density and,
more generally, for piecewise $C^1$ densities with $\inf f>0$ and $f'\ne0$ almost everywhere.

**Status.** Written proof. Two separate referee passes by other agents have checked it
([A](../reviews/mean-referee-a.md): sections 1, 2, 3, 7, [B](../reviews/mean-referee-b.md): sections 4, 5, 6). Both found it correct after
small repairs. The repairs are made below, and both referees reread them
and found them correct.
**What Lean has.** The limit $m/n^{2/3}\to\kappa I(f)$, almost surely and for all partitions within $o(n^{-7/3})$ of the infimum, for every density in $H^1[0,1]$: [`oracle_count_ae`](../lean/AlmostSure/FinalMain.lean), and in mean ([`oracle_sharp_count_mean`](../lean/SharpCount/SharpMean.lean)), by the proof in [sharp-count-lean.md](sharp-count-lean.md). *Not in Lean:* densities in $\mathcal F$ with jumps, the grids in part 1, part 2, and the description of $\kappa$ by the ground state on $\mathbb R$.
It uses the tube lemma and the leaf sums of the [bin-count draft](../note/count-growth.tex) ([audit](../note/count-audit.tex)).
Section 8 lists what is quoted, what is sketched and what is open.

## 1. Result

$T=n^{1/3}$. $L^*$ is the infimum of $L=\int(H-f)^2$ over interval partitions, $m$ the number of
occupied bins, $I(f)=\int(f|f'|)^{1/3}$. **Class $\mathcal F$:** densities on a bounded interval,
$C^1$ on finitely many closed pieces, $\inf f>0$, $f'\ne0$ a.e.
It contains $1/2+x$. Expectations of suprema are outer expectations.

**Theorem 1.** There is a universal $\kappa\in(0,\infty)$ such that for $f\in\mathcal F$:

1. *(Minimizers.)* If $\eta_n\to0$,
$$\mathbb E\sup\Bigl\{\Bigl|\frac{m(H)}{n^{2/3}}-\kappa I(f)\Bigr|:\ L(H)\le L^*+\eta_n n^{-3}\Bigr\}\to0 .$$
   This includes all limiting minimizers (knots at observations with either adjacent count) and all ties.
   If $D_n\to\infty$, the same holds on uniform grids, with the supremum over $G$ **inside** the expectation:
$$\mathbb E\sup_{G\ge D_nn^2}\ \sup\Bigl\{\Bigl|\frac{m(H)}{n^{2/3}}-\kappa I(f)\Bigr|:\ H\text{ minimizes }L\text{ on the grid with }G\text{ cells}\Bigr\}\to0 .$$
2. *(Asymptotically optimal risk.)* If only $\mathbb E(L(H_n)-L^*)=o(n^{-2/3})$, then
   $\mathbb E\bigl(m(H_n)/n^{2/3}-\kappa I(f)\bigr)_+\to0$.

So $m/n^{2/3}\to\kappa I(f)$ **in $L^1$ and in probability**, and $\mathbb E\,m^\pm\sim\kappa I(f)n^{2/3}$.
By part 2, $\kappa I(f)$ is also the largest scaled count any histogram with
asymptotically optimal risk can have.

**Description of $\kappa$.** Let $W$ be two-sided Brownian motion and $u^*$ the unique optimal curve on
$\mathbb R$ (Theorem 3). $X=W-u^*$ is stationary, and $\kappa$ is the density of $X(0)$ at zero:
$$
\kappa=\lim_{a\to0}\mathbb E\,\rho_a(X(0)),\qquad \rho_a(x)=a^{-1}\rho(x/a),
$$
for any fixed smooth symmetric probability density $\rho$ on $[-1,1]$.

**Plan.** (2) Bound the count by the jumps in a tube one observation wide. (3) Compare this with tube mass at a fixed
width $a$, uniformly over curves. No renewal blocks are needed. (4–5) Show that the optimal
curve on $\mathbb R$ is unique. (6) Look at the sample near a uniformly random place. Then
$\mathbb E\frac1T\int_0^T\rho_a(Z-u)$ is an expectation at one point, so no subadditivity is needed.

## 2. Count and crossings

Coordinates as in the draft: $t=TF(x)$, $\varepsilon=1/T$, $Z=(N-T^2t)/T$, $u=(nA-T^2t)/T$, $X=Z-u$, and
$$
nL=\int_0^T f\,(u')^2dt,\qquad u'=T(H-f)/f. \tag{1}
$$
$X$ jumps by $\varepsilon$ and between jumps $X'=-(1/\varepsilon+u')\le0$. Put
$$
S(u)=\#\{\text{jumps with } -\varepsilon\le X_-\le0\}.
$$

**Upper bound. $m\le S$ for every histogram.** In an occupied bin $[l,r)$ we have $X(l-)=X(r-)=0$ and $X$
decreases strictly between jumps. So $X>0$ just before $r$, while $X_-\le0$ at the first
observation. Some jump goes from $X_-\le0$ to $X>0$. (With knots at observations and either count,
one jump with $X_-\in[-\varepsilon,0]$ can still be assigned to each occupied bin.)

**Lower bound.** Call a crossing *$\beta$-robust* if $X_-<-\beta\varepsilon$ and $X>\beta\varepsilon$. Fix $c>0$.
For a bin on which $f$ is $C^1$ with $|f'|\ge c$ and with height $H_0\le C_0$, splitting at $x$
changes $L$ by
$$
-\bigl(2z\Delta-z^2w/(ab)\bigr),\qquad z=A(x)-P_n[0,x),\quad \Delta=\bar f_{[x,r)}-\bar f_{[l,x)},\quad |\Delta|\ge cw/2 .
$$
($f=1/2+x$ gives $\Delta=w/2$, the draft's formula.) Let two robust crossings lie in this bin. Between them
$X$ hits zero from above. If $f'>0$ use the *last* zero $x_0$ and a point at distance
$[\kappa_0,2\kappa_0]/(n^2H_0)$ to its right. If $f'<0$ use the *first* zero and a point to its left.
A jump between $x_0$ and this point would force a later zero in the first case and an earlier one in the second. So $|z|\in[\kappa_0,2\kappa_0]/n^2$ with
the profitable sign, and $a,b\ge\beta/(2C_0n)$. With $\kappa_0=c_1\beta^2$ the gain is at least
$c_2\beta^3n^{-3}$, where $c_1,c_2$ depend on $c,C_0$. Hence, if $\eta_n\le c_2\beta^3$, or if $G\ge C(c,C_0)\beta^{-2}n^2$ on
a grid, **such a bin has at most one robust crossing**. This gives $m\ge S-E_1-E_2-E_3$, where

* $E_1$ counts the jumps in the tube that are not $\beta$-robust,
* $E_2$ counts observations in bins with $H_0>C_0:=2\sup f+2$. There $|u'|\ge c'T$, so by (1) their time is $O(nL/T^2)$
  and $\int|u'|=O(nL/T)$, and they hold $O(nL)=O_{L^1}(T)$ observations,
* $E_3$ counts tube jumps in bins that contain a breakpoint of $f$ or a point with $|f'|<c$. It is absent for
  $f=1/2+x$ and $c\le1$.

*Remark (exact identity).* For limiting minimizers of the linear density, $m=S(u)$ almost surely.
Each interior zero of $X$ would give a strict gain. The only exception is $X_-=0$ exactly at an observation
inside a bin. For a fixed list of ranks the loss is strictly convex in the knots. Splitting there would
force equal heights on both sides, which for fixed other observations holds for at most one position of
this one. This has probability zero. The proof below does not use the identity.

## 3. Uniform comparison with a fixed width

On $[0,1]$ take the draft's process: rate $\varepsilon^{-2}$, $Z=\varepsilon N-t/\varepsilon$,
$e(u)=\int(u')^2$, $X=Z-u$, and
$M(g)=\varepsilon\sum_\tau g(X_-)-\varepsilon^{-1}\int g(X)\,dt$.
$Q$ is the tube variable, bounded in every $L^p$ uniformly in $\varepsilon$.
$R$ denotes such variables, changing from line to line.

**Lemma 1 (one scale).** Let $\varepsilon\le b\le2$, $|d|\le1$, $\operatorname{supp}d\subset[-b,b]$, and
$d$ Lipschitz with constant $1/b$. Then $\sup_{e(u)\le1}|M(d)|\le R\,b^{1/7}$.

*Proof.* Use the draft's step functions $v_j$, $\|u-v_j\|_\infty\le a_j=2^{-j}$, dyadic cells with
$a_j^2/32\le w\le a_j$, at most $Cw/a_j^2$ of each width $w$, and its enumeration of deterministic lists. Start at $a_j\asymp b$ and
stop at $a_j\le\varepsilon^3$. The integrand $d(Z_--v_j)-d(Z_--v_{j-1})$ is at most $\sigma_j=Ca_j/b$. It vanishes
unless $|Z_--u|\le Cb$. So its squared integral is at most $C\sigma_j^2Qb$.
On all cells $\operatorname{osc}Z\le R(1+j)(\sqrt w+\varepsilon)$ and $\varepsilon\le b$. An active cell therefore lies in the
tube of radius $R(1+j)(b+\sqrt w)$, and the number of active cells is at most
$$
\sum_w\min\Bigl\{\frac{Cw}{a_j^2},\frac{QR(1+j)(b+\sqrt w)}{w}\Bigr\}
\le QR(1+j)^2\Bigl(\frac{\sqrt b}{a_j}+a_j^{-2/3}\Bigr)=:k_j .
$$
(Geometric means with weights $\frac12,\frac12$ for $w\le b^2$ and $\frac13,\frac23$ for $w>b^2$.)
The list entropy is $Rk_j(1+j)$. Bernstein bounds the increment by a constant times
$(\sigma_j^2Qb\cdot Rk_j(1+j))^{1/2}+\sigma_j\varepsilon Rk_j(1+j)$, that is by
$$
R(1+j)^C\bigl(a_j^{1/2}b^{-1/4}+a_j^{2/3}b^{-1/2}+\varepsilon b^{-1/2}+\varepsilon a_j^{1/3}b^{-1}\bigr).
$$
Summed over $a_j\le b$ and $j\le C\log(1/\varepsilon)$ this is at most $Rb^{1/7}$, since
$\sqrt\varepsilon\,(1+\log1/\varepsilon)^C\le Cb^{1/7}$. The first sum, over at most $QR(1+j)^2b^{-2/3}$ cells with squared
integral at most $CQb$, is $\le Rb^{1/7}$ as in the draft. Replacing the last $v_j$ by $u$ costs at most
$(\varepsilon^3/b)(\varepsilon N(1)+1/\varepsilon)\le R\varepsilon$. $\square$

**Lemma 2 (unit potential).** Let $k(x)=2(1+x)\mathbf 1_{[-1,0]}(x)$, $0\le g_0\le1$ measurable with support in
$[-2,1]$, $c_0=\int g_0$. There is a Lipschitz $\Phi$, zero on $[1,\infty)$, with
$$
\Phi(x+1)-\Phi(x)-\Phi'(x)=g_0(x)-c_0k(x),\qquad |\Phi'(x)|\le C2^{-|x|},
$$
where $C$ is absolute.

*Proof.* Solve to the left from $x=1$. Integrating the equation over $[x,\infty)$ gives, for $x\le-2$,
$\Phi(x)=\int_x^{x+1}\Phi$, that is $\int_0^1(1-s)\Phi'(x+s)\,ds=0$. So $\Phi'$ takes both signs (or vanishes)
on every unit window. For $x<-2$ also $\Phi'(x)=\Phi(x+1)-\Phi(x)=\int_x^{x+1}\Phi'$. Iterating inside one
unit step expresses $\Phi'$ on a window as averages over the next window to the right. All these averages have
density at least $r$ at distance $r\in[0,1]$ from the right end of that window, hence common mass at least $1/2$.
The oscillation of $\Phi'$ halves at each step, and zero lies in its range. $\square$

**Proposition 3.** For $g_0$ as in Lemma 2, Lipschitz with constant $\Lambda\ge1$, and $\varepsilon\le a\le1$,
$$
\sup_{e(u)\le1}\Bigl|\varepsilon\sum_\tau g_0(X_-/\varepsilon)-c_0\int_0^1\rho_a(X)\,dt\Bigr|
\le R\,c_0\bigl(a^{1/7}+\varepsilon/a\bigr)+\Lambda R\,\varepsilon^{1/7}.
$$
*Proof.* For Lipschitz $\psi$, adding jumps and drift gives the pathwise identity
$$
\psi(X_1)-\psi(X_0)=M\Bigl(\frac{\psi(\cdot+\varepsilon)-\psi}{\varepsilon}\Bigr)+\int\mathcal G\psi(X)\,dt-\int\psi'(X)u'\,dt,
\qquad \mathcal G\psi(x)=\frac{\psi(x+\varepsilon)-\psi(x)-\varepsilon\psi'(x)}{\varepsilon^{2}} .
$$
Let $\phi_a$ be convex with $\phi_a''=\rho_a$ and $\phi_a=x_+$ off $[-a,a]$. Take
$\psi=\varepsilon\Phi(x/\varepsilon)+2c_0(x_+-\phi_a)$. Since
$\mathcal G(x_+)=\frac1{2\varepsilon}k(x/\varepsilon)$ and
$2\mathcal G\phi_a=\rho_a+O(\varepsilon a^{-2})\mathbf 1_{[-2a,2a]}$,
$$
\mathcal G\psi=\varepsilon^{-1}g_0(x/\varepsilon)-c_0\rho_a+O(c_0\varepsilon a^{-2})\mathbf 1_{[-2a,2a]}.
$$
Insert this in $\varepsilon\sum g_0(X_-/\varepsilon)=M(g_0(\cdot/\varepsilon))+\varepsilon^{-1}\int g_0(X/\varepsilon)dt$.
The remaining terms are bounded as follows.

* Boundary: $|\psi|\le C(\varepsilon+c_0a)$.
* Energy: $\int|\psi'(X)u'|\le(\int\psi'(X)^2)^{1/2}\le C(Q\varepsilon)^{1/2}+Cc_0(Qa)^{1/2}$, by the tube lemma.
* $\mathcal G$ error: $Cc_0Q\varepsilon/a$.
* Martingale part of $x_+-\phi_a$: a telescoping sum of pieces $[\,\phi_b-\phi_{b/2}](\cdot+\varepsilon)/\varepsilon-[\,\cdot\,]/\varepsilon$, each
  covered by Lemma 1 at scale $\asymp b$, for $b=a,a/2,\dots$ down to $\varepsilon$, then $x_+$ itself at
  scale $\varepsilon$. The sum is $\le Rc_0a^{1/7}$.
* Martingale part of $g_0$ and $\Phi$: Lemma 1 at scales $2^i\varepsilon$, with factor $\Lambda$ for $g_0$ and
  factor $C2^{-c2^i}$ for the part of $\Phi$ at distance $2^i$, as long as $2^i\varepsilon\le1$. Since $u(0)$ is unrestricted,
  $X<-1$ also occurs. There the integrand from $\Phi$ is at most $C2^{-1/\varepsilon}$, which contributes at most
  $C2^{-1/\varepsilon}(\varepsilon N(1)+1/\varepsilon)\le R\varepsilon$. $\square$

**Corollary 4.** Trapezoids $g_0^-\le\mathbf 1_{[-1,0]}\le g_0^+$ with $c_0^\pm=1\pm\theta$, $\Lambda=1/\theta$,
$\theta=\varepsilon^{1/14}\le\frac12$ give $\sup_{e(u)\le1}|\varepsilon S(u)-\int\rho_a(X)|\le R(a^{1/14}+\varepsilon/a)$.
For $\varepsilon>2^{-14}$ this is trivial, since $\varepsilon S\le Q$, $\int\rho_a(X)\le CQ$ and $a^{1/14}\ge\frac12$. A trapezoid
around $[-1,-1+\beta]\cup[-\beta,0]$ gives $\varepsilon E_1\le R(\beta+\beta^{-1}\varepsilon^{1/7})$.

**Theorem 2 (sample scale).** Let $\mathcal U$ be any family of fits whose energies $\int_0^T(u')^2$ have a common
bound $\mathcal E$, with $\mathcal E/T$ uniformly integrable in $n$. Then for fixed $0<a,\beta\le1$
$$
\limsup_n\mathbb E\sup_{\mathcal U}\Bigl|\frac{S(u)}{T^2}-\frac1T\int_0^T\rho_a(X)\,dt\Bigr|\le Ca^{1/14},\qquad
\limsup_n\mathbb E\sup_{\mathcal U}\frac{E_1}{T^2}\le C\beta .
$$
$\sup_{\mathcal U}S/T^2$ is uniformly integrable. The jumps counted by $S$ inside a fixed finite union of intervals of total
length $\delta T$ have $\limsup_n\mathbb E\sup_{\mathcal U}\le C\delta^{1/4}T^2$.

*Proof.* Use the draft's leaves: bisect blocks of length about one while the energy exceeds one. On a leaf of length $b$ divide
$Z,u$ by $\sqrt b$. The jump size becomes $1/(T\sqrt b)$ and the width $a/\sqrt b$, and $\varepsilon/a$ stays $1/(Ta)$.
Corollary 4 gives an error at most $T\sqrt b\,K_b[(a/\sqrt b)^{1/14}+1/(Ta)]$ if $\sqrt b\ge a$. If $\sqrt b<a$,
both terms are at most $CT\sqrt b\,K_b$. The $K_b$ have bounded fourth moments, also after conditioning on
$N(T)=n$. The draft's Hölder sum gives $CT^22^{-j/4}\min(1,(a2^{j/2})^{1/14})$ at depth $j$, plus terms that vanish for fixed
$a$. Sum over $j$.

This covers leaves of energy at most one. Bisection stops at lengths $b\asymp T^{-2}$ even if the energy exceeds one. At most
$\mathcal E$ of these last leaves have energy above one. On each, $S$ is at most the number of observations, which has bounded fourth
moment, and $T\int\rho_a\le CTb/a\le C/(Ta)$. There are $O(T^3)$ candidates and $O(T)$ of them are selected in expectation. So Hölder
bounds their total by $C(T^3)^{1/4}T^{3/4}+C/a=O_a(T^{3/2})=o(T^2)$.

For the last two claims restrict the same Hölder sum to an event of small probability, or to the
$\delta T+O(1)$ roots concerned. $\square$

**Comparator.** Fix $c_G>0$. There is a variable $\mathcal E$ with $\mathcal E/T$ bounded in $L^2$ that bounds the
energies of all minimizers on all grids with $G\ge c_Gn^{2/3}$, and of all fits with $L\le L^*+n^{-1}$, simultaneously.

*Proof.* On each $C^1$ piece separately use about $T$ equal bins, so every width lies between $c/T$ and $C/T$.
For a grid, snap all these knots to the nearest grid point. The mesh is $O(T^{-2})$, so for large $n$ the widths keep such bounds.
On a bin $I$ of width $w$,
$$
n\int_I(H-f)^2=n\int_I(f-\bar f_I)^2+\frac{n(P_n(I)-P(I))^2}{w},\qquad \frac{n(P_n(I)-P(I))^2}{w}=\frac{(\Delta Z)^2}{Tw}\le C(\Delta Z)^2 .
$$
The first term is at most $Cnw^3\le C$, plus $Cn/G\le Cn^{1/3}/c_G$ for each breakpoint of $f$, because snapping leaves at most a sliver of
width $1/G$ on the wrong side of it. For all $G$ at once, $|\Delta Z|$ is at most twice the oscillation of $Z$ on a fixed $t$-interval of
bounded length. This has bounded fourth moment, also after conditioning. Sum over $O(T)$ bins and use Minkowski's
inequality. Finally $\int(u')^2\le nL/\inf f$. $\square$

(Equal bins on the whole interval with extra knots at the jumps of $f$ would not do for all $G$ at once. A sliver of width $1/G$ containing one
observation costs $G/n$.) If only $\mathbb E(L-L^*)=o(n^{-2/3})$, then $nL/T$ is a bounded sequence in $L^2$ plus a null sequence in $L^1$, so
it is uniformly integrable as well.

**Consequence.** It remains to find the limit of $\frac1T\int_0^T\rho_a(X)\,dt$ **for fixed $a$**.

## 4. The Brownian problem on the line

For $\gamma>0$ and a continuous path $W$ let $V_\gamma(P)=\sum[(\Delta W)^2/h+\gamma^2h^3/12]$.

**Definition.** A *ground state* of $W$ is a pair $(K,u)$ with $K\subset\mathbb R$ closed, unbounded in both directions and
Lebesgue null, $u\in H^1_{loc}$, $u=W$ on $K$, $u''=-\gamma$ off $K$, such that
$\int_p^q(u')^2\le V_\gamma(P)$ for all $p<q$ in $K$ and all finite partitions $P$ of $[p,q]$.

*Facts.* On a gap, $u$ is the chord plus $\gamma(t-s)(e-t)/2$. So $\int_p^q(u')^2=Q(K)+\gamma^2B(K)$ with $Q,B$
summed over gaps. For finite $K_m\uparrow$ dense in $K\cap[p,q]$, $Q(K_m)\uparrow Q(K)$ (projections of $u'$ in $L^2$) and
$B(K_m)\downarrow B(K)$. The same holds for every closed null $K'\ni p,q$ on which **$W$ agrees with some $H^1$ function**. (Without
this condition the sum over gaps can miss increments of $W$ on $K'$.) So the cost of such a $K'$, summed over gaps, is a limit of costs of finite
partitions, and is never below that of a ground state containing $p,q$. All sets used below satisfy the condition: $K$ with finitely many points
added, $K$ with its knots in an interval replaced by one point, and the sets in section 5. If $\widetilde W(\tau)=\gamma^{1/3}W(\gamma^{-2/3}\tau)$, then $V_\gamma$ for $W$ is $V_1$ for $\widetilde W$.
So take $\gamma=1$ from now on.

**Lemma 5 (coalescence).** For almost every $W$ there are infinitely many integers $i$ in each direction such
that **every** ground state contains the same point $t^*_i\in K$. Here $t_i^*$ is the point where $W$ is
minimal on a fixed short interval $S_i=i+[\frac12-\rho,\frac12+\rho]$.

*Proof.* Take $i=0$ and subtract $W(0)$. Constants are chosen in this order: $y_0=10^{-5}$,
$\Lambda=3/y_0$, $B_1$, $L_0$ large, $M=\sqrt{L_0}$, then $\rho$ (much smaller than $y_0^{3/2}$), a step $\delta$, and last $\gamma_0$. The event $\mathcal A$ requires:

- **Buffers:** $|W|\le\gamma_0$ on $[-4L_0,0]$ and on $[1,1+4L_0]$.
- **Walls and spike:** $-\gamma_0\le W\le2M$ on $[0,1]$, and $W\ge M$ on $[\rho,1-\rho]\setminus S$.
- **Cone:** with $t^*=\arg\min_SW$ and $y^*=W(t^*)$, $y_0\le y^*\le2y_0$ and $W(t)\ge y^*+\Lambda|t-t^*|$ on $S$.
- **Guards:** outside $[-4L_0,1+4L_0]$ outward increments from the ends are at most $B_1+s$ at distance $s$.

*$\Pr(\mathcal A)>0$.* The guards are independent of the rest and have probability at least $1/2$ for large $B_1$. The other
conditions, except the cone near its tip, are uniform tubes around piecewise linear functions. For the tip take
$|t-\frac12|\le r$. By scaling, the cone condition there is that of a unit-interval path with slope $\Lambda\sqrt r$. Near its
minimum a Brownian path satisfies $(W(t^*+s)-W(t^*))/|s|\to\infty$. So for small $r$ the cone holds on this interval, with end
values at least $y^*+c\sqrt r$, with probability bounded below. Continue with independent increments along steep lines
(slope at least $2\Lambda$) in tubes narrower than $c\sqrt r/2$. $\mathcal A$ is an event of stationary
ergodic increments, so its shifts occur infinitely often in both directions.

*On $\mathcal A$, each buffer contains a point of $K$.* Otherwise the midpoint $x$ of the buffer lies in a gap $(l,r)$ with
$A_1=x-l$, $A_2=r-x\ge2L_0$. The end heights are at most $\gamma_0+B_1+2M+A_i$, so
$|W(x)-\text{chord}(x)|\le2\gamma_0+B_1+2M+2\min(A_1,A_2)<A_1A_2/2$ for $L_0$ large. Adding $x$ then lowers the cost.
Fix such $p\le0$ and $1\le q$ in $K$.

*Comparator.* If $|p|<\delta$, use one bin from $p$ to $t^*$. Otherwise go from $p$ to $0$ in steps of length in $[\delta,2\delta)$ and then
from $0$ to $t^*$. Do the same on the right with $q$ and $1$. A buffer step costs at most $4\gamma_0^2/\delta+(2\delta)^3/12$, and there are at
most $8L_0/\delta$ of them. No step is shorter than $\delta$, so a point $p$ very close to $0$ does no harm. The two central bins have
length at most $\frac12+\rho+\delta$. The cost on $[p,q]$ is therefore at most
$\bar c=\frac1{48}+16y_0^2+\kappa'$, where $\kappa'\to0$ uniformly in $p,q$ as $\rho,\delta\to0$ and then $\gamma_0\to0$.

*Consequences for $K\cap[p,q]$.*

1. No knot has $W\ge M$. It would give $Q\ge(M-\gamma_0)^2/(8L_0+1)>\bar c$.
2. $K$ meets $S$. Otherwise a gap of length at least $1-2\rho$ costs about $\frac1{12}>\bar c$.
   Let $c_1\le c_2$ be the first and last knots in $S$, and let $a_0<c_1$, $b_0>c_2$ be the neighbouring knots. By 1,
   $a_0\le\rho$ and $b_0\ge1-\rho$.
3. $W(a_0)\le y^*/2$, and likewise $W(b_0)$. Suppose not. Then $0<a_0\le\rho$. Let $t_0=\max K\cap[p,0]$. The gap to the right of
   $t_0$ has length at least $|t_0|$. So the cost on $[t_0,a_0]$ is at least
   $(y_0/4)^2/(|t_0|+\rho)+|t_0|^3/12\ge0.07\,y_0^{3/2}$ for small $\rho$. The gaps $(a_0,c_1)$ and $(c_2,b_0)$ cost at least
   $(1-4\rho)^3/48\ge\frac1{48}-\rho/4$ in total. But $0.07\,y_0^{3/2}-16y_0^2>6\cdot10^{-10}$ for $y_0=10^{-5}$, which exceeds
   $\rho/4+\kappa'$. This contradicts the comparator.
4. **$t^*\in K$.** Put $\alpha=W(a_0)$ and $\ell(c,y)=(y-\alpha)^2/(c-a_0)+(c-a_0)^3/12$. The cost bound gives $c_1-a_0<1$, so
   $\frac14\le c-a_0\le\frac54$ for $c\in S$, and $|\partial_c\ell(c,y^*)|\le2$. For $y=W(c)\ge y^*$ and $\alpha\le y^*/2$,
   $(y-\alpha)^2-(y^*-\alpha)^2\ge y^*(y-y^*)$. Hence
$$
\ell(c,W(c))-\ell(t^*,y^*)\ge\bigl(\tfrac45y^*\Lambda-2\bigr)|c-t^*|\ge\tfrac25|c-t^*| .
$$
   The same holds on the right with $c_2,b_0$. If $t^*\notin K$, replacing all knots in $S$ by $t^*$ strictly lowers the
   cost. $\square$

## 5. Uniqueness

**Theorem 3.** For almost every $W$ there is at most one ground state curve $u$.

*Proof.* Let $s_K$ be the function equal to $\Delta W/h$ on each gap of $K$.

*Slopes agree.* Fix integers $i<j$ and a rational interval $e$ strictly between $S_i$ and $S_j$. Put $p=t_i^*$, $q=t_j^*$ and
$E(t)=\int_0^t\mathbf 1_e$. Write $W=W^\perp+gE$ where $g=\int_edW/|e|$ is Gaussian and independent of $W^\perp$. The points
$p,q$ depend on $W^\perp$ only. Consider
$$
\varphi(g)=\inf_P\Bigl\{\sum\frac{(\Delta W^\perp+g\Delta E)^2}{h}+B(P)\Bigr\}\quad\text{over finite partitions of }[p,q].
$$
The coefficient of $g^2$ is at most $\sum(\Delta E)^2/h\le|e|$ for each $P$. So $\varphi(g)-|e|g^2$ is an infimum of
concave functions, hence concave, and it is finite. Thus $\varphi$ is differentiable off a countable set, and almost surely at
the actual $g$. A ground state containing $p,q$ defines a quadratic function of $g$ that lies above $\varphi$ and touches it at the actual
value. (It lies above because $W+hE=u+hE\in H^1$ on $K$, so finite subsets of $K$ approximate its cost.) Its derivative there,
$2\int_es_K$, must equal $\varphi'(g)$. This holds almost surely for all rational $e$ and all $i<j$ at once.
So two ground states containing $p,q$ have $s_{K_1}=s_{K_2}=:s$ a.e. between $S_i$ and $S_j$.

*Equal slopes give equal curves.* By Lemma 5 choose common points $p<q$ and further common points on either side, so that
$s_{K_1}=s_{K_2}=s$ a.e. on $[p,q]$. The $K_i$ are null, so $W(t)-W(p)=\int_p^ts$ for $t\in K_1\cup K_2$. Each gap of
$K_1\cup K_2$ lies in a gap of $K_1$, where $s$ is constant. So $Q(K_1\cup K_2)=Q(K_1)$, while $B$ is strictly smaller unless
the gaps coincide. Minimality gives $K_1=K_2$ on $[p,q]$. Let $p\to-\infty$, $q\to\infty$. $\square$

No regularity of the minimizer is needed, and the exceptional sets do not depend on it.

## 6. The sample near a random place

Let $U$ be uniform on $[0,1]$, independent of the sample and the fit. Put $t_0=UT$, $x_0=F^{-1}(U)$ and
$$
Z_n^\circ(s)=Z(t_0+s)-Z(t_0),\qquad u_n^\circ(s)=u_n(t_0+s)-Z(t_0),\qquad K_n^\circ=\text{knots}-t_0 .
$$

**Proposition 6.** Let $f\in\mathcal F$. Let the fits be data-dependent and satisfy either (i) $\mathbb E(L-L^*)=o(n^{-2/3})$, or
(ii) the fit minimizes $L$ on a uniform grid with $G$ cells, where $G$ **may depend on the data** but $G\ge c_Gn^{2/3}$ for a
constant $c_G>0$. Then $(U,Z_n^\circ,u_n^\circ)\Rightarrow(U,W,u^*_\gamma)$ locally uniformly, where $W$ is Brownian and independent
of $U$, and $u^*_\gamma$ is its ground state with $\gamma=f'(x_0)/f(x_0)^2$. (For $\gamma<0$ apply the
theory to $(-W,-u)$.) For two independent places $U,U'$ the limits are conditionally independent given $(U,U')$.

*Proof.* *Tightness.* By the comparator of section 3, $\mathbb E\int_0^T(u_n')^2\le CT$, also for random $G$. So a window of length
$R$ at a fixed distance from $t_0$ has expected energy at most $CR$. Fix $c>0$ and consider the places with $|\gamma(U)|\ge c$.
Suppose $[t_0+R,t_0+2R]$ contains no knot. Then $u_n'=T(H_0/f-1)$ there with one height $H_0$. If $H_0/f(x_0)$ is not close to one, the energy is of
order $T^2R$. Otherwise $u_n''$ is close to $-\gamma$, and the energy is at least $c'c^2R^3$. So the probability is at most
$C/(c^2R^2)$ in the limit, for every $R$. The same holds for $[t_0-2R,t_0-R]$. Hence:

* there are knots within a tight distance of $t_0$ on both sides. There $|u_n-Z|\le\varepsilon$, so with the energy bound $u_n^\circ$ is
  tight in $C_{loc}$ and weakly in $H^1_{loc}$. $K_n^\circ$ is tight as a closed set,
* in a limit, $K$ misses $[R,\infty)$ or $(-\infty,-R]$ with probability at most $2C/(c^2R'^2)$ for every $R'\ge R$, that is, with probability zero.
  So $K$ is unbounded in both directions.

Since $f'\ne0$ a.e., $\Pr(|\gamma(U)|<c)\to0$ as $c\to0$. $Z_n^\circ\Rightarrow W$ by Donsker's theorem, and increments near two different
places are asymptotically independent.

*$K$ is null.* Take a subsequence converging almost surely (Skorokhod) to $(W,u,K)$, so $u=W$ on $K$. Apply the tube lemma to $Z_n^\circ$ and
**the limit curve $u$ itself**. This is allowed, since the lemma holds for all curves at once. On an interval $J$ of length $b$ with
$\int_J(u')^2\le1$ it gives $|\{t\in J:|Z_n^\circ-u|\le a\}|\le Q_{n,J}\sqrt b\,a$ for $1/T\le a\le\sqrt b$, with $Q_{n,J}$ bounded in $L^1$.
By Fatou, once in $t$ and once in probability,
$|\{t\in J:|W-u|<a\}|\le\sqrt b\,a\liminf_nQ_{n,J}$ with a finite right side almost surely. Let $a\to0$. Every bounded window is a finite union of
dyadic cells with energy at most one, and there are countably many cells.

*Limits are ground states.* Off $K$, $u''=-\gamma$ because $u_n'=T(H/f-1)$ on a bin. Suppose a finite partition $P$ of $[p,q]$, $p,q\in K$, has $V_\gamma(P)<\int_p^q(u')^2-\delta$. By (1) the cost $nL$ in the
window is $f(x_0)\int(u_n')^2$ up to a factor $1+o(1)$. Replacing the fit between knots
$p_n\to p$, $q_n\to q$ by $P$ lowers $nL$ by at least $f(x_0)\delta/2$ for large $n$, using weak lower semicontinuity for the old cost and
convergence of the finitely many new terms. If this had probability at least $\delta'$ for windows of radius $R$, then the good $t_0$ would
have expected measure at least $\delta'T/2$. There would be $c\delta'T/R$ disjoint improvements in expectation, and
$n\,\mathbb E(L-L^*)\ge c\delta\delta'T/R$. This contradicts (i). In case (ii) round the interior points of $P$ to the grid that was
selected. Its mesh in $t$ is at most $CT/G\le C/(c_GT)$, whatever $G$ is. So for large $n$ the improved fit lies on the same grid as the minimizer.
This is a contradiction on the individual sample, so the way $G$ was chosen does not matter.

*Identification.* Let $(U,W,u)$ and $(U,W,\tilde u)$ have two subsequential limit laws. Couple them conditionally independently given $(U,W)$.
Both curves are ground states of the same $W$, and the exceptional set of Theorem 3 depends on $W$ only (for each $\gamma$). So $u=\tilde u$ almost surely. Two
conditionally independent variables that agree are functions of the conditioning variable. Hence $u=\Psi(U,W)$ with the same $\Psi$ for every subsequence,
and the full sequence converges. At two places the limits are $\Psi(U,W)$ and $\Psi(U',W')$ with $W,W'$ independent of each other and of $(U,U')$. This gives the
conditional independence. $\square$

In particular ground states exist, $u^*$ is stationary relative to $W$, and $X^\gamma(0)=W(0)-u_\gamma^*(0)$ has the law of
$|\gamma|^{-1/3}X(0)$, up to sign.

**Corollary 7.** With $\omega(a)=\mathbb E\rho_a(X(0))$ and $\gamma(v)=|f'|/f^2$ at $F^{-1}(v)$, for fixed $a$,
$$
\frac1T\int_0^T\rho_a(X_n)\,dt\ \xrightarrow{L^2}\ \lambda_a(f)=\int_0^1\gamma(v)^{1/3}\,\omega\bigl(a\gamma(v)^{1/3}\bigr)dv .
$$
*Proof.* Its mean is $\mathbb E\rho_a(X_n(t_0))$ and its second moment is $\mathbb E\rho_a(X_n(t_0))\rho_a(X_n(t_0'))$, with $\rho_a$
bounded and continuous. Apply Proposition 6 to one and to two places. $\square$

## 7. Proof of Theorem 1

**Existence of $\kappa$.** Take $f_0(x)=1/(\alpha+x)$ on a bounded interval of mass one. Here $|f_0'|/f_0^2\equiv1$, $I(f_0)=1$ and
$\lambda_a(f_0)=\omega(a)$. By Theorem 2 and Corollary 7,
$\limsup_n|\mathbb E S/T^2-\omega(a)|\le Ca^{1/14}$. The first term does not depend on $a$. So
$\kappa=\lim_{a\to0}\omega(a)=\lim_n\mathbb ES/T^2$ exists, is finite, and $|\omega(a)-\kappa|\le Ca^{1/14}$. It does not
depend on $\rho$.

**General $f$.** $\gamma$ is bounded, so
$\lambda_a(f)\to\kappa\int_0^1\gamma^{1/3}dv=\kappa\int f(|f'|/f^2)^{1/3}dx=\kappa I(f)$. With Theorem 2,
$$
S(H_n)/T^2\to\kappa I(f)\quad\text{in }L^1 \tag{2}
$$
for every data-dependent choice of fits covered by Proposition 6. Since $m\le S$, part 2 follows.

**Uniformity.** (2) holds for any measurable choice. Choose, among near-minimizers with rational knots, one that nearly attains the
supremum of $|m/T^2-\kappa I(f)|$. Limiting minimizers have ranks and curves approximated by such fits. For grids choose the pair
$(G,H)$ in this way, among all $G\ge D_nn^2$ and all minimizers on that grid. These pairs are countable, $G$ then depends on the data, and case (ii) of
Proposition 6 applies. The comparator bounds the energies for all $G$ at once, as Theorem 2 requires. The bound on robust crossings holds
once $D_n\ge C\beta^{-2}$, also for all $G$ at once.

**Lower bound.** $m\ge S-E_1-E_2-E_3$.

* Linear $f$: $E_3=0$ and $\mathbb EE_2=O(T)$. Let $n\to\infty$ and then $\beta\to0$. Theorem 2 gives $\mathbb EE_1/T^2\to0$ in this order.
* General $f\in\mathcal F$, fixed $c$: no interval on which $f$ is constant exists. So bins of width at least $\omega_0$ cost
  $nL\ge c(\omega_0)n\gg T$, and with probability tending to one there are none, for each fixed $\omega_0>0$. On the exceptional event use
  $E_3\le S$ and the uniform integrability of $S/T^2$. On the rest, for $\omega_0$ small depending on $c$, the bins
  counted in $E_3$ lie within $\omega_0$ of a breakpoint or in $\{|f'|<2c\}$, by uniform continuity of $f'$ on each piece.
  Cover $\{|f'|\le2c\}$, a finite union of compact sets, by finitely many intervals of total length $\delta(c)$, with
  $\delta(c)\to0$ as $c\to0$ because $f'\ne0$ a.e. By Theorem 2, $\limsup\mathbb EE_3/T^2\le C(\delta(c)+C\omega_0)^{1/4}$.
  Let $n\to\infty$, then $\beta\to0$, then $\omega_0\to0$, and last $c\to0$.

This proves part 1. Finally $\kappa>0$, since the draft gives $m\ge cT^2$ with high probability for the linear density. $\blacksquare$

## 8. Status of each step, and what is left

| Step | Status |
|---|---|
| $m\le S$, robust crossings, exact identity | Proved here |
| Tube lemma, leaves, fourth moments under conditioning | Quoted from the draft (Lean-verified there for the linear density) |
| Lemma 1 | Proved here by the draft's enumeration, with a new count of cells. Rederived by referee A |
| Lemma 2, Proposition 3, Theorem 2 | Proved here. Repaired: tail of $\Phi$, last leaves, comparator |
| Lemma 5, Theorem 3, Proposition 6, Corollary 7 | Proved here from standard facts on Brownian paths. Repaired: comparator in Lemma 5, and in Proposition 6 the grids, tightness, $K$ null, identification |
| $\kappa>0$ | Quoted lower bound for the linear density |

No unproved lemma remains for $\mathcal F$. Outside $\mathcal F$, or beyond the mean:

- **Flat pieces** ($f'=0$ on intervals, $f$ not a step density). Expected: they contribute $o(n^{2/3})$, so the theorem holds
  for $m^+$ and $m^-$ alike. *Sketch:* bins of $t$-length $r$ on a flat interval cost $O(T/r)$, so the energy there is $o(T)$. Leaves
  with roots of length $r$ then give $S=O(T^2/\sqrt r)$ there. The splice at the ends of the interval must be
  written out. Easy to moderate.
- **Zeros of $f$ and tails.** Energy in $t$ is no longer bounded by $nL$. Proposition 6 is local and still applies where $f>0$ and $f'\ne0$, but
  Theorem 2 needs a bound on the count near zeros and in tails. Moderate, and it is the same gap as for the order $n^{2/3}$.
- **Rate.** The exponent $1/14$ is an artefact. No rate for $\mathbb Em/n^{2/3}$ follows, since Proposition 6 has none.
- **Value of $\kappa$.** Only simulation ($0.52\pm0.04$, [local-model.md](local-model.md)). The formula $\kappa=$ density of $W(0)-u^*(0)$ at zero offers a second estimator, which needs no
  bin counts.

**For the variance and CLT.** Lemma 5 gives more than uniqueness. Between two consecutive coalescence points $u^*$ depends only
on $W$ between them. The event $\mathcal A$ looks far away only through its guards, which have exponential tails. This suggests that
$(W,u^*)$ mixes exponentially fast. This has not been proved here. It concerns the
Brownian limit. A CLT for $m$ itself would need the coalescence argument for the Poisson path, and errors of size $o(\sqrt n)$ in
place of the $o(n^{2/3})$ of Theorem 2.

**Points attacked.** Curves chosen after seeing the data: Lemma 1 is uniform and Theorem 3 holds for all ground states at once.
Order of limits: always $n\to\infty$ first, then $\beta$, $\omega_0$, $c$ in this order. In Theorem 2, $a\to0$ after $n\to\infty$. Conditioning on $N(T)=n$: only through leafwise moments and
Donsker's theorem for the conditioned path. Choice of $p,q$ in Theorem 3: they depend on $W$ only
outside $e$. Unbounded gaps: excluded by energy in Proposition 6.

## 9. Numerical checks

Small checks of identities only, with throwaway code.

* Lemma 2: $\max|\Phi'|$ over successive unit windows to the left falls from about $1$ to $2\cdot10^{-6}$ within eight windows, for $\theta=0.5$ and $0.1$.
* The jump identity in Proposition 3 agrees on four random paths up to quadrature error (at most $0.002$).
* Exact identity $m=S$: exhaustive search over all rank lists for 150 samples of size 8, knots optimized by convex coordinate
  descent. No failures. About a quarter of the knots (127 of 491) sit at observations, so the closure convention matters. See section 10.

## 10. Remark: knots at observations

In small samples about a quarter of the optimal knots sit exactly at observations. This looks incompatible with section 3, but it is not.

**What the proof gives.** A knot at an observation belongs to a jump with $X_-\in\{-\varepsilon,0\}$. Such jumps are never robust, so they are
counted in $E_1$ for every $\beta$. By Theorem 2 and $S/T^2\to\kappa I(f)>0$, their share among the jumps in $S$ tends to zero in probability for minimizers.
There is no rate.

**Numerical.** Referee A measured this share for $f=1/2+x$, on near-minimizers that are not certified optimal:

| $n$ | 100 | 300 | 1000 | 3000 | 10000 |
|---|---:|---:|---:|---:|---:|
| Share with $X_-\in\{-\varepsilon,0\}$ | 0.242 | 0.215 | 0.169 | 0.149 | 0.096 |

**Heuristic.** On a unit $t$-interval about $h^{-1/2}$ cells of length $h$ meet the zero set of $X$. Adjusting $u$ by $\varepsilon$ separately in each
costs energy $h^{-1/2}\varepsilon^2/h$. This is of order one at $h=\varepsilon^{4/3}$, so only about $\varepsilon^{-2/3}$ of the $\varepsilon^{-1}$
crossings can be adjusted freely. That suggests a share of order $\varepsilon^{1/3}=n^{-1/9}$. The table falls faster, roughly like $n^{-0.2}$ over this range.
So it supports a slow decline but does not confirm the exponent.
