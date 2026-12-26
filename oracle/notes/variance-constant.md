# One density, two normal limits with different variances

*By an AI agent, 26 December 2026. No human has checked this note.*

**Status.**

* *In Lean* the theorem is proved: `twoVariances` in [Main.lean](../lean/TwoNormal/Main.lean), only without $|f'|\le\eta$. Section 7 has the table.
* *On paper* sections 4 and 5 are a full proof by the same route as in Lean. This text is new and read by nobody else.
* *Refereed by two AI agents* ([first report](../reviews/variance-constant-referee.md), [second report](../reviews/variance-constant-second-referee.md)): earlier versions with a longer proof. The theorem (with $C^1$ in place of $C^\infty$ and $\sigma^2=\operatorname{Var}L_\alpha$) and Theorem 1 were found correct, after small repairs. Numbers of steps, lemmas and equations in the reports are those of the old text.

Notation as in [cantor-lean.md](cantor-lean.md) and [variance-general.md](variance-general.md) = [V]. $m^-\le m^+$ are the least and the greatest number of occupied bins of a best histogram with bins that partition $[0,1]$. $v$ is the constant for densities with $f'\ne0$, and $2-\frac\pi2$ the one for flat pieces.

## 1. The theorem

> **Theorem** (`TwoVariances`). There is a number $\sigma^2>2-\frac\pi2$ with this property. For every $0<\eta<\frac12$ there is a density $f\in C^\infty[0,1]$ with $|f-1|\le\eta$, $|f'|\le\eta$ and $q:=P\{f'(X)\ne0\}\le\eta$, constant on no interval, such that for both $m=m^\pm$, with second moments,
>
> * along some $n_1'<n_2'<\cdots$: $\ (m-\mathbb Em)/\sqrt n\Rightarrow N\bigl(0,\ qv+(1-q)(2-\frac\pi2)\bigr)$,
> * along some $n_1<n_2<\cdots$: $\ (m-\mathbb Em)/\sqrt n\Rightarrow N\bigl(0,\ qv+(1-q)\,\sigma^2\bigr)$.
>
> Along both sequences $m^+-m^-=o(\sqrt n)$ in $L^2$.

$\sigma^2$ is the same for all $\eta$. The density, $q$ and the two sequences depend on $\eta$.

**So $\operatorname{Var}m/n$ has no limit** (`noVarianceLimit`)**.** The two variances differ by $(1-q)(\sigma^2-2+\frac\pi2)$, and $v$ cancels. Theorem A of [cantor-lean.md](cantor-lean.md) needs $v\ne2-\frac\pi2$ for this. That inequality stays open. The price is that $f$ is not monotone. An analytic density cannot do this: it is constant or has $f'\ne0$ up to finitely many points, and then each count has one limit law (Lean: `hasNormalLimit`).

**The idea.** Put one narrow bump of mean zero into the middle of a flat piece, just barely visible for this $n$. The oracle either ignores it or puts a knot next to it. In the second case the curve is tied to the data there and meets them more often. This happens mostly when the count is already large, so the variance grows.

**The profile.** Let $E(t)=e^{-\log^2t}$ for $t>0$ and $E(0)=0$. Each derivative of $E$ is $E$ times a polynomial in $\log t$ and $\frac1t$, so $E\in C^\infty[0,\infty)$, and all derivatives are $0$ at $0$. Let
$$
\beta(t)=c_0\,\sin(2\pi t)\,E(t)E(1-t)\ \text{ on }[0,1],\quad0\text{ elsewhere},\qquad\int\beta^2=1 .
$$
So $\beta\in C^\infty(\mathbb R)$, it is odd about $\frac12$, $\int\beta=0$, and $\int|\beta|\le1$. ($c_0\approx7.83$.) Let $\beta_0=\int_0^{1/2}\beta>0$.

**The limit on a flat piece.** Let $x=\frac12|G|$ with a standard normal $G$, and let $\tau\ge0$ be a random variable that is independent of $x$. Given $x$ and $\tau$ let $L_\tau$ be the sum of two independent variables, both with the tail
$$
\Pr(\,\cdot>l)=e^{-l^2-2lx'},\qquad x'=0\text{ if }4x^2<\tau\ (\textit{pinned}),\qquad x'=x\text{ if not}.\tag{T}
$$
$L_\tau$ is the number of bins, divided by the root of the number of observations. $x$ is the size of the deviation of the data in the middle, and the two variables belong to the two halves. $\tau$ is what a knot near the bump gains, and $4x^2$ what it costs.

> **Theorem 1** (`pin_variance_mixture`). $\operatorname{Var}L_0=2-\frac\pi2$, and $\operatorname{Var}L_\tau>2-\frac\pi2$ if $\Pr(\tau>0)>0$.

In the proof $\sigma^2=\operatorname{Var}L_\tau$, where $\tau$ is a limit in law of the gain at a bump, along a sequence of sample sizes (Proposition 10).

**What $\sigma^2$ should be.** For a path $W$ on $\mathbb R$ and $\alpha>0$ let
$$
Q_\alpha(W)=\inf_{x_0<\dots<x_r,\ r\ge0}\Bigl\{\sum_{i=1}^r\Bigl[\frac{(W(x_i)-W(x_{i-1}))^2}{x_i-x_{i-1}}+\alpha^2\int_{x_{i-1}}^{x_i}(\beta-\bar\beta_i)^2\Bigr]+\alpha^2\int_{\mathbb R\setminus[x_0,x_r]}\beta^2\Bigr\},\tag{1}
$$
with $\bar\beta_i$ the mean over $[x_{i-1},x_i]$, and let $L_\alpha$ be $L_\tau$ for $\tau=\alpha^2-Q_\alpha(W)$ with a Brownian motion $W$. For the bump $\alpha\beta$ of section 4 $\sigma^2$ should be $\operatorname{Var}L_\alpha$, and the simulations in section 6 use this: $\sigma^2\approx0.53$ for $\alpha=1$, against $2-\frac\pi2\approx0.429$. This identification is not proved here, and nothing below uses it (the version of this file in commit 604c838 has an argument).

## 2. Proof of Theorem 1

**$\tau$ may be a constant,** since $\operatorname{Var}L_\tau\ge\mathbb E\operatorname{Var}(L_\tau\mid\tau)$. A variable with the tail (T) has the mean and the second moment
$$
\mu(x')=\int_0^\infty e^{-l^2-2lx'}dl,\qquad s(x')=2\int_0^\infty le^{-l^2-2lx'}dl .
$$

**$\tau=0$.** The density of $x$ is $p(x)=\sqrt{8/\pi}\,e^{-2x^2}$. For $z>0$
$$
\Pr(L_0>z)=\int_0^\infty\Bigl[e^{-z^2-2zx}+\int_0^z(2l+2x)\,e^{-l^2-(z-l)^2-2zx}dl\Bigr]p(x)\,dx .
$$
By the symmetry $l\to z-l$ one can replace $2l$ by $z$, and $\int_0^\infty(z+2x)e^{-2zx}p(x)dx=\sqrt{2/\pi}$. So the second term is $\sqrt{2/\pi}\int_0^ze^{-l^2-(z-l)^2}dl=e^{-z^2/2}\operatorname{erf}(z/\sqrt2)$. The first one is $e^{-z^2/2}(1-\operatorname{erf}(z/\sqrt2))$. So $\Pr(L_0>z)=e^{-z^2/2}$, a Rayleigh variable with the mean $m_0=\sqrt{\pi/2}$ and the variance $2-\frac\pi2$.

**$\tau>0$.** Let $a=\frac12\sqrt\tau$. For $x<a$ both halves have $x'=0$. Let
$$
\Delta(x)=\mu(0)-\mu(x),\quad N(x)=s(0)-s(x)+\mu(0)^2-\mu(x)^2,\quad w(a)=\int_0^a\Delta\,p\,dx,\quad u(a)=\int_0^aN\,p\,dx .
$$
Pinning raises the mean by $2w(a)$ and the second moment by $2u(a)$, so
$$
\operatorname{Var}L_\tau-\operatorname{Var}L_0=2u-4m_0w-4w^2=2w\Bigl(\frac uw-2m_0-2w\Bigr).
$$

* *$u/w$ is decreasing in $a$,* since $N/\Delta=\frac{s(0)-s}{\mu(0)-\mu}+\mu(0)+\mu$ is decreasing. For the quotient note that $\frac{1-e^{-2ly}}{1-e^{-2lx}}$ is decreasing in $l$ for $x<y$. So $\frac{\mu(0)-\mu(y)}{\mu(0)-\mu(x)}$, where large $l$ have a smaller weight, is at least $\frac{s(0)-s(y)}{s(0)-s(x)}$.
* *For $a=\infty$ the variance is $\operatorname{Var}L_0$ again.* Then $L_\tau$ is a sum of two independent variables with the tail $e^{-l^2}$, and each has the variance $1-\frac\pi4$. So $\frac{u(\infty)}{w(\infty)}=2m_0+2w(\infty)$.

Hence $\frac{u(a)}{w(a)}\ge2m_0+2w(\infty)>2m_0+2w(a)$ for $0<a<\infty$. $\blacksquare$

## 3. Shapes and their neighbours

**Shapes.** $g$ is a *shape* if it is a density on $[0,1]$ with values in $[\frac14,\frac74]$, $g\in C^\infty[0,1]$, and finitely many points cut $[0,1]$ into open pieces, on each of which $g$ is constant, or $g'\ne0$ and $g$ is convex or concave.

So $[0,1]$ is a finite union of *flats*, on which $g$ is constant, and *slopes*, on which it is strictly monotone. Take them maximal. Let $b_g$ be the number of points between two of them, the *cuts*. Two flats never touch.
*In Lean:* a shape, extended by $0$, is in the class `Shape`: the orders $t|g'|/g$ tend to $0$ at each point, since $g'$ is bounded and $g\ge\frac14$. `NoCritical` holds, since $g$ is bounded with bounded support (`noCritical_of_bounded`). So `hasNormalLimit` holds for shapes.

**The class $\mathcal T(g,\rho)$** (`Tilted`): all densities $f=g+r$ with $r$ continuous, $|r|\le\rho$, such that $r$ is constant on each slope, and on each flat
$$
r(x)=\kappa+\delta\,(x+e(x)),\qquad0<\delta\le\rho,\quad|e|\le\rho .
$$
The numbers $\kappa$ and $\delta$ may differ from flat to flat, and the constant from slope to slope. So $f$ is a tiny tilt on each flat, up to errors that are small against the tilt. The errors may be steps and bumps.

## 4. One stage

A density is *level* if it is a shape with values in $[\frac12,\frac32]$. $h$ is a level density, $J_1,J_2,\dots$ are its flats, $p_k=P(J_k)$, and $q=1-\sum p_k$. $N(x)$ is the number of observations below $x$, and $W=N-nF$ for the density at hand. $d_2$ is the Wasserstein distance of order 2, so convergence in $d_2$ is convergence in law and of the second moments.

**Lists.** A histogram is given by a *list* of knots $x_0<\dots<x_r$ in $[0,1]$ with counts $k_i$, where $k_0=0$, $k_r=n$, and $k_i$ is $N(x_i)$, or $N(x_i)+1$ if $x_i$ is an observation. Bins with $k_{i-1}=k_i$ are empty and not counted. A list is *best* if its loss is least, and $m^\pm$ are the extreme numbers of bins of best lists. An occupied bin of a best list for $f\le2$ has length at least $\frac1{16n^2}$: the histogram $H$ is not worse than the constant $1$, so $\int H^2\le16$, and a bin of length $\Delta$ contributes at least $\frac1{n^2\Delta}$.

**One more knot.** Divide a bin $D$ into $D_1,D_2$ with heights $H_i$, lengths $\Delta_i$ and means $f_i$ of $f$. The loss changes by
$$
\frac{\Delta_1\Delta_2}{\Delta_1+\Delta_2}\,(H_1-H_2)\bigl[(H_1-H_2)-2(f_1-f_2)\bigr],\quad\text{so in a best list}\quad|f_1-f_2|\le\Bigl|\frac{W(D_1)}{n\Delta_1}-\frac{W(D_2)}{n\Delta_2}\Bigr|.\tag{2}
$$
The second part holds since $H_i=f_i+\frac{W(D_i)}{n\Delta_i}$, and $u(u-2v)\ge0$ means $|v|\le|u-v|$.

**Contacts.** Let $nA$ be the polygon through the points $(x_i,k_i)$. A *contact* is a place inside an occupied bin, not an observation, with $N=nA$. A knot there changes the list but not the histogram.

* *Equal means* (`meet_mean`). Let $x$ be a contact of a best list in the bin $(z,z')$. Put a new knot at $y$ near $x$, with the count $N(x)$. Then $H_1-H_2$ is positive for $y<x$, $0$ for $y=x$ and negative for $y>x$. By (2) $f_1-f_2$ is at most $\frac12(H_1-H_2)$ in the first case and at least this in the last. For $y\to x$ it is $0$ at $x$, so
$$
f\text{ has the same mean over }(z,x),\ (x,z')\text{ and }(z,z').\tag{3}
$$
* *Crossings.* An observation $X$ is a *crossing* of $N$ with a curve $u$ if $N(X)\le u(X)\le N(X)+1$. In an occupied bin $N-nA$ is $0$ at both ends, falls between observations and jumps up at them. So there is one more crossing with $nA$ than there are places inside the bin where $N-nA$ is $0$, just before or just after a jump included. These places are the contacts, and at most two more on each line, at observations: almost surely no line passes through three of the points $(X_i,i-1)$, $(X_i,i)$ with the observations in order.

### Step 1: from a density to its neighbours

> **Lemma 2** (`near_full`). Let $g$ be a shape. For almost every sample there is $\rho>0$ such that for each $f\in\mathcal T(g,\rho)$ and each best list for $f$ there is a best list for $g$ with the same number of bins and at most $C_g=6(b_g+1)$ contacts.

*Proof.* If not, there are $\rho_j\to0$, $f_j\in\mathcal T(g,\rho_j)$ and best lists $s_j$ for $f_j$ without such a partner. There are finitely many lists of counts, and occupied bins have length at least $\frac1{16n^2}$. So for a subsequence the counts are the same and the knots converge, to a list $s$ with the same number of bins (an empty bin may shrink to nothing). $s$ is best for $g$, since the losses converge.

*Three in one bin* (`spot_cut`). Let $x<y<z$ be three places among the two ends and the contacts of one bin of $s$. Then a cut of $g$ lies in $[x,z]$. If not, $s_j$ has ends or contacts $x_j\to x$, $y_j\to y$, $z_j\to z$ in one bin for large $j$, because $N$ is constant near a contact and the polygon rises there. By (3) $f_j$ has the same mean over $(x_j,y_j)$ and $(y_j,z_j)$. For large $j$ both lie in one flat or one slope of $g$. In a flat the two means differ by at least $\delta_j(\frac{z_j-x_j}2-2\rho_j)>0$, where $\delta_j$ is the tilt. In a slope $f_j$ is strictly monotone. This is a contradiction.

*Seven* (`seven`). Between the first and the last of any seven contacts of $s$ there is a cut. The bin of the fourth contains the second and the third too, or the fifth and the sixth, or both its ends lie between the second and the sixth. In each case it has three places as above that lie strictly between the first and the last. So $s$ has at most $6(b_g+1)$ contacts, and it is a partner for $s_j$. $\square$

> **Proposition 3** (`nearLaw`). Let $V$ be a function of the sample with $\mathbb E_gV^2<\infty$. Suppose that all best lists for $g$ with at most $C_g$ contacts have $V$ bins up to an error $\mathcal E$ with $\mathbb E_g\mathcal E^2\le en$. Then there is $\rho>0$ such that for all $f\in\mathcal T(g,\rho)$ and $m=m^\pm$ the law of $(m-\mathbb Em)/\sqrt n$ under $f$ has a $d_2$-distance of at most $C\sqrt e$ to that of $(V-\mathbb EV)/\sqrt n$ under $g$, and $\mathbb E(m^+-m^-)^2\le Cen$.

*Proof.* $n$ is fixed. By Lemma 2 $|m^\pm(f)-V|\le\mathcal E$ for samples from $g$, off an event whose probability tends to $0$ with $\rho$, uniformly in $f$. On this event $m^\pm\le n$, and $V^2$ is integrable. So $\mathbb E_g(m^\pm(f)-V)^2\le2en$ for small $\rho$. The laws of $n$ observations from $f$ and from $g$ differ by at most $n\rho$ in total variation, and $m^\pm\le n$. $\square$

### Step 2: no bumps, the first kind of stage

> **Proposition 4** (`firstStage`). For each $\epsilon>0$ there is $\varpi>0$: if all $p_k\le\varpi$, then for all large $n$ there is $\rho>0$ such that for all $f\in\mathcal T(h,\rho)$ and $m=m^\pm$ the law of $(m-\mathbb Em)/\sqrt n$ is within $\epsilon$ of $N(0,qv+(1-q)(2-\frac\pi2))$ in $d_2$, and $\mathbb E(m^+-m^-)^2\le\epsilon n$.

*Proof.* Take $V=m^+(h)$ in Proposition 3. Given a best list for $h$ with at most $C_h$ contacts, make each contact a knot (`fill`). The histogram stays the same, there are at most $C_h$ more bins, and there are no contacts any more. A best list without contacts has $m^+(h)-o(\sqrt n)$ bins, with an error in $L^2$ (`Stair.full_count`, `Stair.gap_ui`, [cantor-lean.md](cantor-lean.md), section 2). So the original list has $V+o(\sqrt n)$ bins (`plainCount`). By `hasNormalLimit` the law of $(V-\mathbb EV)/\sqrt n$ tends in $d_2$ to that of $N(0,qv)+\sum\sqrt{p_k}(R_k-\sqrt{\pi/2})$ with independent Rayleigh variables $R_k$. This is close to the normal law if all $p_k$ are small (`Stair.clt`). $\square$

### Step 3: the bumps

Fix $\alpha>0$ and let $\theta=\frac1{\log n}$. For a flat $J=[a,b]$ of $h$ let $\ell=b-a$, $c$ the value of $h$ on $J$, $p=c\ell$, and $\mu$ the middle. Let
$$
g_n=h+\sum_J\frac c{\sqrt{n\theta}}\,\alpha\beta\Bigl(\frac{(x-\mu)c}\theta\Bigr),\qquad Z=[\mu-w,\mu+w],\quad w=\frac{\theta^{1/4}}c .
$$
The bump lies in $[\mu,\mu+\frac\theta c]$, and the *zone* $Z$ is much longer. $J^-=[a,\mu-w]$ and $J^+=[\mu+w,b]$ are the two *halves*. $P(Z)=2\theta^{1/4}\to0$.

*The bumps are harmless* (`bumped_all`). $n^{-1/2}$ is smaller than each power of $\theta$, so the bumps tend to $0$ with all derivatives. For large $n$ $g_n$ is a shape, and $b_{g_n}$ does not depend on $n$: near $0$, with $\Lambda=\log\frac1t$, $\frac{\beta'}\beta\sim\frac{2\Lambda}t$ and $\frac{\beta''}\beta\sim\frac{4\Lambda^2}{t^2}$, in the same way near $1$, and $\beta$ is analytic between. So $\beta'$ and $\beta''$ have finitely many zeros in $(0,1)$.

**Twins.** A *twin* of $h$ is a density on $[0,1]$ that is $h$ outside of the flats of $h$ and gives each flat the same probability. $g_n$ is a twin, since $\int\beta=0$. For all twins the data outside of the flats together with the numbers $m_k$ of observations in the $J_k$ have the same law.

**Few bins** (`flatFew`). The number of bins that meet $J$ is at most $Y$ with $\|Y\|_3\le C\sqrt{np}+C$, where $C$ depends on $\alpha$ only, and for a part $I$ of $J$ it is at most $Y_I$ with $\|Y_I\|_3\le C\sqrt{nP(I)}+C$. This is [V, Lemma 1], for the parts of $I$ on both sides of the bump, where $g_n$ is constant, and for the pieces of the bump of length $\vartheta\frac\theta c$. If $\vartheta(\alpha)$ is small, the variation of $g_n$ on such a piece, at most $\frac{C\alpha\vartheta c}{\sqrt{n\theta}}$, is as small as the lemma asks. So there are $o(\sqrt n)$ bins in $Z$, in $L^3$.

### Step 4: outside of the flats, one statistic for all twins

> **Lemma 5** (`outerCount`). There are functions $R=R_n$ of the data outside of the flats such that for **all** twins $g$ and all best lists for $g$ the number of bins is $R$ plus the numbers of bins that meet the $J_k$, up to an error $\mathcal E$ with $\sup_g\mathbb E_g\mathcal E^2=o(n)$.

*Proof.* We quote a statement about one slope (`Out.tools`, with forced knots as in [V, section 4]): *Let $I$ be a part of a slope of a density $g$, $P(I)\le\frac12$, on which $\frac\varphi4\le g\le\varphi$ and $s\le|g'|\le8s$. Let $u=(\frac\varphi{ns^2})^{1/3}$ and suppose that $I$ has $K=\frac{|I|}u\ge K_0$ units. Let $V_I$ be the greatest number of bins for the problem on $I$ alone. All best lists for $g$ have $V_I$ bins in $I$, up to an error whose mean square is at most $C\,n\varphi u\,K^{1/4}(1+\log^+\frac1{\varphi u})$.* $C$ and $K_0$ are absolute, and nothing is assumed outside of $I$. **So for $I$ in a slope of $h$, $V_I$ is the same function of the same data for all twins.** (Bins across an end of $I$ are in the error: $sKu\le\varphi$ gives $n\varphi u\ge K^2$.)

Cut the slopes of $h$ further, so that $h'\ne0$ and $|h'|$ is monotone inside of each piece.

* *A window* is a compact part inside of such a piece (`window_same`). Divide it into finitely many such $I$, which do not depend on $n$. Then $u\asymp n^{-1/3}$, and the error is $o(n)$.
* *An arm* is the part within a short distance of one of the ends of the piece (`arm_same`). Take the places at distance $\frac t2$ to $t$ from this end, $t=2^{-j}$. Let $s_0$ be the slope for which this shell has one unit. Divide it into the part with $|h'|\le s_0$ and those with $2^{i-1}s_0\le|h'|\le2^is_0$, $i\ge1$. The first part has at most $C\sqrt{nt}$ bins in $L^2$ by [V, Lemma 1]. In the part $i$ one unit has the length $u\asymp t2^{-2i/3}$, and there are at most $C2^{2i/3}$ units. Use $V_I$ if there are at least $K_0$ units, and [V, Lemma 1] if not. The mean square of the error is at most $Cnt\,2^{-2i/3}2^{i/6}(1+i+\log\frac1t)$. The roots of these bounds have a sum over $i$ and $j$ of at most $C\sqrt n\sum_jt^{1/4}$. This is a small multiple of $\sqrt n$ if the arm is short. (The places with $t<\frac1n$ count as one part. So there are $O(\log^2n)$ parts, and the constants in [V, Lemma 1] do no harm.)

$R$ is the sum of all these $V_I$. The arms may get shorter slowly with $n$. $\square$

### Step 5: the decision, and the lines

Fix one flat $J$. Let
$$
D(x)=N(x)-N(a)-nc(x-a),\qquad m=N(b)-N(a),\qquad T=\frac{N(\mu-w)-N(a)-m(\frac12-\frac w\ell)}{\sqrt m} .
$$
At a knot $N$ is its count. $T$ is the deviation of the data at the left end of $Z$ from the *long chord*, the chord of $N$ over $J$.

**The gain near the bump.** For a bin of length $\Delta$ with both ends in $J$ let $y$ be the increment of $D$ and $x$ the integral of $n(g_n-c)$. For a *row* of knots $z_0<\dots<z_i$ in $Z$, $i\ge0$, let the *gain* be $\sum\frac{y(2x-y)}{nc\Delta}$ over its bins, and let $\tau_n$ be the supremum of the gain over all rows (`relief`). $\tau_n$ depends on the data in $Z$ only. One knot has the gain $0$. By $y(2x-y)\le x^2$ and Cauchy-Schwarz the gain is at most $\frac nc\int(g_n-c)^2=\alpha^2$. So $0\le\tau_n\le\alpha^2$.

> **Proposition 6** (`Decide.decision`). Let $\epsilon>0$. With probability tending to $1$ each best list for $g_n$ satisfies
> $$4T^2\le\tau_n+\epsilon\ \text{ if it has a knot in }Z,\qquad\tau_n\le4T^2+\epsilon\ \text{ if it has none.}$$

*Proof.* Let $0<\gamma<\frac18$. $r$ stands for errors that tend to $0$ in probability, uniformly over all best lists, if first $n\to\infty$ and then $\gamma\to0$. On $J$ the function $D$ is $O_P(\sqrt n)$, and its oscillation on $Z$, on $[a,a+\gamma\ell]$ and on $[b-\gamma\ell,b]$ is $r\sqrt n$. Here the bump plays no part, as $n\int|g_n-c|\le\alpha\sqrt{n\theta}$ on $J$.

*The identity.* Let $P$ be the last knot $\le a+\gamma\ell$ and $Q$ the first one $\ge b-\gamma\ell$. Consider the chains from $P$ to $Q$ whose other knots are in $J$. For a bin of such a chain let $x$ be the integral of $n(g_n-c)$ over its part in $J$, and $\phi$ the integral of $g_n-c$ over its part outside of $J$. The bin has $nc\Delta+y$ observations, and $n\int g_n=nc\Delta+x+n\phi$. So $n^2$ times its loss, without $\int g_n^2$, is exactly
$$
\frac{(nc\Delta+y)(y-nc\Delta-2x-2n\phi)}\Delta=\frac{y^2-2xy}\Delta-\frac{2n\phi\,y}\Delta-\bigl[n^2c^2\Delta+2ncx+2n^2c\,\phi\bigr] .\tag{4}
$$
The bracket is additive, so its sum is the same for all these chains.

*The ends* (`Lines.edge_near`). For each $\delta>0$ there is a knot within $\delta$ of $a$, with probability tending to $1$. If $a=0$ this is clear. If not, suppose that a bin $(z,z')$ contains $(a-\delta,a+\delta)$. By (2) the means of $g_n$ over $(z,t)$ and $(t,z')$ differ by $O_P(n^{-1/2})$, uniformly for $|t-a|\le\frac\delta2$. In the limit $h$ would be constant near $a$, but $a$ is an end of a flat. The same holds for $b$.
So if $P<a$, then $P\to a$. In this case the next knot $z$ is beyond $a+\gamma\ell$. Let $\phi_P=\int_P^a(g_n-c)$. Put $D_1=(P,a)$, $D_2=(a,z)$ into (2) and multiply by $a-P\to0$. Since $W(P,a)=o_P(\sqrt n)$ and $z-a\ge\gamma\ell$, this gives $|\phi_P|\le o_P(n^{-1/2})+o_P(1)|\phi_Q|$, where $\phi_Q=\int_b^Q(g_n-c)$ occurs only if $z=Q>b$. The same holds with $P$ and $Q$ exchanged. So $\phi_P$ and $\phi_Q$ are $o_P(n^{-1/2})$. In particular $D(P)$ and $D(Q)-D(b)$ are $r\sqrt n$.

*The cost.* Consider only chains whose bins across $a$ or $b$ have length at least $\gamma\ell$. The chain of the best list and those below are of this kind. Then the middle term in (4), divided by $nc$, is $o_P(1)$. Let $\bar y$ be the increments of $D$ minus its chord from $P$ to $Q$, which has a slope $\lambda=O_P(\sqrt n)$. The $y$ have a fixed sum, and the $x$ have the sum $0$. So $\frac nc$ times the loss of the chain is, up to a number that depends on $P$ and $Q$ only,
$$
\mathcal J+o_P(1),\qquad\mathcal J=\sum_{\text{bins}}\frac{\bar y^2-2x\bar y}{nc\Delta} .\tag{5}
$$

*No knot in $Z$.* Each bin contains the bump or does not meet it, so all $x=0$. **The problem on the domain with the hole $Z$ does not see the bump.** So $\mathcal J=\sum\frac{\bar y^2}{nc\Delta}\ge0$, and $\mathcal J=0$ for the chain $P,Q$.

*A first knot $k_0$ and a last knot $k_1$ in $Z$.*

* *From $P$ to $k_0$* at most one bin has $x\ne0$. It contains $[\mu-w,\mu]$, so $\Delta\ge w$. With $|x|\le\alpha\sqrt{n\theta}$ we get $\frac{|x\bar y|}{nc\Delta}=O_P(\sqrt\theta/w)=O_P(\theta^{1/4})$. The sum of the $\bar y$ is $\sqrt m\,T+r\sqrt n$, and the length is $\frac\ell2+r$. So by Cauchy-Schwarz this part of $\mathcal J$ is at least $\frac{2mT^2}{nc\ell}-r=2T^2-r$, with equality up to $r$ for one bin. From $k_1$ to $Q$ it is the same.
* *From $k_0$ to $k_1$* one can replace $\bar y=y-\lambda\Delta$ by $y$. This changes the sum by $\frac1{nc}(2\lambda\sum\bar y+\lambda^2\sum\Delta-2\lambda\sum x)=r$. So this part is at least $-\tau_n-r$, with equality up to $r$ for a nearly best row.

So $\mathcal J\ge4T^2-\tau_n-r$, with equality up to $r$ for the chain $P$, a nearly best row, $Q$.

*Comparison.* The part of a best list from $P$ to $Q$ is not worse than the two chains $P,Q$ and $P$, row, $Q$. So $\mathcal J\le\min(0,4T^2-\tau_n)+r$ for it. With a knot in $Z$ this gives $4T^2-\tau_n-r\le r$, and with none $0\le4T^2-\tau_n+r$. $\square$

> **Proposition 7** (`flatLines`). Consider the knots of best lists for $g_n$ in $J^-\cup J^+$. If there is a knot in $Z$, they are within $r\sqrt n$ of the *short chords*, the chords of $N$ over $J^-$ and over $J^+$. If there is none, they are within $r\sqrt n$ of the long chord.

*Proof.* Knots within $\gamma\ell$ of $a$ or $b$ are no problem, since $D$ and the chords change by $r\sqrt n$ only there. The others lie between $P$ and $Q$. With no knot in $Z$ we have $\sum\frac{\bar y^2}{nc\Delta}=\mathcal J\le r$. By Cauchy-Schwarz the square of $D$ minus its chord from $P$ to $Q$ is at most $r\,np$ at each knot. With a knot in $Z$ we have $\mathcal J\le4T^2-\tau_n+r$, and the three parts of $\mathcal J$ are at least $2T^2-r$, $-\tau_n-r$ and $2T^2-r$. So the part from $P$ to $k_0$ is at most $2T^2+r$, that is $r$ more than for the chord from $P$ to $k_0$. This difference is $\sum\frac{\hat y^2}{nc\Delta}+r$ with the increments $\hat y$ of $D$ minus this chord, and we conclude as before. The chords from $P$ to $Q$ and from $P$ to $k_0$ are within $r\sqrt n$ of the long and the short one. $\square$

### Step 6: the number of bins on a flat

Let $S$ be the number of crossings of $N$ in $J^-\cup J^+$ with the two short chords if $4T^2<\tau_n$ (*pinned*), and with the long chord if not (`pinNo`).

**No tie** (`Ties.noTie`). *For $\epsilon>0$, and uniformly for $|m-np|\le A\sqrt n$,*
$$
\limsup_{n\to\infty}\Pr\bigl(|4T^2-\tau_n|\le\epsilon\mid m\bigr)\le12\sqrt{\epsilon} .\tag{6}
$$
*Proof.* Given $m$ and the data in $Z$, with $j$ observations there, $\tau_n$ is fixed, and $N(\mu-w)-N(a)$ is binomial with $m-j$ trials and chance $\frac12$. The tie leaves at most $2(\sqrt{\epsilon m}+1)$ values for it, each of probability at most $\frac3{\sqrt{m-j}}$, and $\frac jm\to0$. $\square$

> **Proposition 8** (`flatCount`). For each $C'$: all best lists for $g_n$ with at most $C'$ contacts have $S+o_P(\sqrt n)$ bins that meet $J$.

*Proof.* We quote (`Count.firm`; on paper [V, section 7], items 2 to 4 of the limit law): *for $k$ uniform observations on an interval and lines within $A\sqrt k$ of $N$ at both ends, the number of crossings in each part of the interval changes by at most $\epsilon\sqrt k$ if the line moves by at most $\eta(\epsilon,A)\sqrt k$, for all lines at once, and it is at most $\epsilon\sqrt k$ in parts of relative length $\eta$, except with probability $\epsilon$ for large $k$.*

$g_n=c$ on $J^-$. So by (2) two neighbouring bins inside of $J^-$ have the same height, since the knot between them does not pay otherwise. So $nA$ consists of at most three lines in $J^-$: the bins across the two ends of $J^-$, and one line between. By Proposition 7, and since $D$ changes little on $Z$ and near $a$, the ends of these lines are within $r\sqrt n$ of one chord, the short or the long one. Fix $\kappa>0$.

* *A line of length at least $\kappa\ell$* is within $\frac{2r}\kappa\sqrt n$ of this chord on all of $J^-$. So on its part $N$ crosses it as often as the chord, up to $o_P(\sqrt n)$.
* *A shorter line* may lie anywhere. Cover $J^-$ by $\frac C\kappa$ fixed parts of length $\kappa\ell$. The greatest number of bins in one of them is at most $C\kappa^{-1/3}(\sqrt{\kappa n}+1)$ in $L^3$ by step 3. For $\kappa\to0$ this is a small multiple of $\sqrt n$. The same holds for the crossings of the chord there, by the quoted fact.

In each bin there is one more crossing of $nA$ than there are contacts, up to a constant for each of these lines. $J^+$ is the same. So the number of bins in $J^-\cup J^+$ is the number of crossings of this chord there, up to $o_P(\sqrt n)$ (`lineCount`). There are $o(\sqrt n)$ bins in $Z$. By Proposition 6 and (6) this chord is the one in the definition of $S$, with probability tending to $1$. $\square$

### Step 7: two moments on a flat

**Lemma 9** (`halfMoments`). *Let $k$ observations be uniform on $[0,1]$, and let $M$ be the number of integers $1\le j\le d$ with $N(\frac jd)=j$, that is the number of meetings of $N$ with the line $t\mapsto dt$ after $0$. If $k\to\infty$ and $(d-k)/\sqrt k\to D$, then $\Pr(M\ge x\sqrt k)\to e^{-x^2/2-x|D|}$. Also $\Pr(M\ge l)\le C_Ae^{-l^2/(2k)}$ if $|d-k|\le A\sqrt k$.* So all moments of $M/\sqrt k$ converge. The number of crossings is $M$ or $M+1$.

*Proof.* Let $d\ge k$. Scale to $[0,d]$, so the line is $t\mapsto t$. By the ballot theorem $\Pr(M\ge1)=\frac kd$. If the first meeting is at $j$, the other $k-j$ observations are uniform on the rest, which has length $d-j\ge k-j$. Let $q_j$ be the probability that $j$ uniform observations on $[0,j]$ have their first meeting at $j$. By induction on $l$
$$
\Pr(M\ge l)=\sum_j\binom kj\frac{j^j(d-j)^{k-j}}{d^k}\,q_j\,\frac{(k-j)\cdots(k-j-l+2)}{(d-j)^{l-1}}
=\frac{k\cdots(k-l+2)}{d^{\,l-1}}\cdot\frac{k-l+1}d=\Bigl(\frac kd\Bigr)^l\prod_{i<l}\Bigl(1-\frac ik\Bigr).
$$
For the second equality take $k\cdots(k-l+2)/d^{l-1}$ out of the sum. What remains is $\Pr(M\ge1)$ for $k-l+1$ observations. With $l\approx x\sqrt k$ this is the claim (`tail_closed`).

For $d=k-\delta<k$ compare with $d'=k+\delta$. The probability that the $l$-th meeting is at $j=k-i$ is $\binom kjj^j(d-j)^{k-j}d^{-k}q_j^{(l)}$ for $j\le d$, where $q_j^{(l)}$ is the probability that $j$ uniform observations on $[0,j]$ have exactly $l$ meetings. The quotient of these for $d$ and $d'$ is $(\frac{k+\delta}{k-\delta})^k(\frac{i-\delta}{i+\delta})^i$. This is at most $e^{C\delta^3/k^2}$ for $\delta\le\frac k2$, and it is $1+O(\frac{\delta^3}{i^2}+\frac{\delta^3}{k^2})$ for $\delta=O(\sqrt k)$ and $i\ge\kappa k$, so it tends to $1$. The terms with $i<\kappa k$ are small also for $d'$: by the formula for $d=k=j$ we have $q_j^{(l)}\le\frac lj$, and the binomial probabilities are at most $\frac C{\sqrt i}$, so their sum is at most $\frac{Cl}k(1+\sqrt{\kappa k})\le C'x(\sqrt\kappa+k^{-1/2})$. $\square$

> **Proposition 10** (`pinMoments`). There are $n_1<n_2<\cdots$, a random variable $\tau\in[0,\alpha^2]$ with $\Pr(\tau>0)>0$, and $C$, which depend on $\alpha$ only, such that with $e_1=\mathbb EL_\tau$ and $\sigma^2=\operatorname{Var}L_\tau$, along $n_i$, for each $p$ and uniformly for $|m-np|\le A\sqrt n$,
> $$\mathbb E[S\mid m]=e_1\sqrt m+o(\sqrt m),\qquad\mathbb E[S^2\mid m]=(\sigma^2+e_1^2)\,m+o(m),\qquad\mathbb E[S^4\mid m]\le Cm^2 .\tag{7}$$
> By Theorem 1 $\sigma^2>2-\frac\pi2$.

*Proof. The two halves.* Given $m$, the data in $Z$ and the number in $J^-$, the samples in $J^-$ and $J^+$ are independent and uniform, and $T$ and $\tau_n$ are fixed. In $J^-$ there are $k=\frac m2+o_P(m)$ observations. If pinned the line has $d=k$, if not $d=k-T\sqrt m$. In $J^+$ it is the same after a reflection, with $d=k+T\sqrt m+o_P(\sqrt m)$. So in Lemma 9 $|D|=0$ or $|D|=\sqrt2|T|$. A number $l\sqrt m$ of crossings in one half is $x\sqrt k$ with $x=\sqrt2\,l$, and the tail is $e^{-l^2-2l|T|}$, or $e^{-l^2}$ if pinned. This is (T) with $|T|$ and $\tau_n$ in place of $x$ and $\tau$.

*The law of $(T,\tau_n)$.* The number $j$ in $Z$ is binomial with mean $2\theta^{1/4}\frac mp$. Given $j$, the law of $\tau_n$ depends on $n$ and $j$ only, as $c$ and $\ell$ only scale the places (`zone_law`). For $|m-np|\le A\sqrt n$ the mean of $j$ is $2\theta^{1/4}n$ up to $O(\theta^{1/4}\sqrt n)$, which is small against its standard deviation, of order $\sqrt{\theta^{1/4}n}$. So up to $o(1)$ in total variation the law of $\tau_n$ given $m$ depends on $n$ only. It lives on $[0,\alpha^2]$, so there is a sequence along which it converges to that of some $\tau$. Given the data in $Z$, $T$ comes from a binomial variable with $m-j$ trials and chance $\frac12$, and its mean is $O_P(\theta^{1/8})$. So it tends to $N(0,\frac14)$, whatever the data in $Z$ are. **So in the limit $T$ and $\tau$ are independent,** and $4T^2=\tau$ has probability $0$. Hence the first two moments of $S/\sqrt m$ tend to those of $L_\tau$.

*The fourth moment.* For $|T|\le m^{1/8}$ the tail in Lemma 9 is at most $Ce^{-l^2/(2k)}$, by the same comparison. Otherwise use $S\le m$. This case has probability at most $Ce^{-cm^{1/4}}$.

*$\Pr(\tau>0)>0$* (`relief_large`). Take the row of the two knots $\mu$ and $\mu+\frac\theta{2c}$. With $x=\alpha\beta_0\sqrt{n\theta}$ its gain is $\frac2{n\theta}(x^2-(y-x)^2)$. $\frac{y-x}{\sqrt{n\theta}}$ is a centred binomial number, scaled, and has a normal limit. So the gain is at least $\alpha^2\beta_0^2$ with a probability that is bounded below. $\square$

### Step 8: the sum, and the second kind of stage

Let $S_k$ be the number $S$ for the flat $J_k$, and $V=R+\sum_kS_k$.

> **Lemma 11** (`lawLimit`). For each $\epsilon>0$ there is $\varpi>0$: if all $p_k\le\varpi$, then for all large $n$ in the sequence $n_i$ the law of $(V-\mathbb EV)/\sqrt n$ is within $\epsilon$ of $N(0,qv+(1-q)\sigma^2)$ in $d_2$.

*Proof.* *$R$.* Its law is the same for all twins, so take $h$ itself. In a best list for $h$ with the least number of bins drop all knots strictly between the first and the last one in $J_k$. This is free, since they are on one line. So at most three bins meet $J_k$, and $R=m^-(h)+o(\sqrt n)$ in $L^2$ by Lemma 5. By `hasNormalLimit` $(R-\mathbb ER)/\sqrt n\Rightarrow N(0,qv)$ with second moments.

*The $S_k$.* Let $\mathcal G$ be generated by the data outside of the flats and the numbers $m_k$. $R$ is a function of $\mathcal G$. Given $\mathcal G$ the $S_k$ are independent and follow (7). $m_k=np_k+O_P(\sqrt n)$, so $\sqrt{m_k}=\sqrt{np_k}+O_P(1)$. So $\xi_k=n^{-1/2}(S_k-e_1\sqrt{np_k})$ has given $\mathcal G$ the mean $o_P(1)$, the second moment $\sigma^2p_k+o_P(1)$, and a third absolute moment of at most $Cp_k^{3/2}+o_P(1)$. The characteristic function of $\sum\xi_k$ given $\mathcal G$ is therefore $e^{-(1-q)\sigma^2t^2/2}$, up to $C_t\sum p_k^{3/2}+o_P(1)\le C_t\sqrt\varpi+o_P(1)$. **This does not depend on $\mathcal G$, so $R$ and $\sum\xi_k$ are nearly independent,** although both depend on the $m_k$. Second moments converge, by the fourth moments in (7). $\square$

> **Proposition 12** (`secondStage`). For each $\epsilon>0$ there is $\varpi>0$: if all $p_k\le\varpi$, then for all large $n$ in the sequence $n_i$ there is $\rho>0$ such that for all $f\in\mathcal T(g_n,\rho)$ and $m=m^\pm$ the law of $(m-\mathbb Em)/\sqrt n$ is within $\epsilon$ of $N(0,qv+(1-q)\sigma^2)$ in $d_2$, and $\mathbb E(m^+-m^-)^2\le\epsilon n$.

*Proof.* By Lemma 5 and Proposition 8 all best lists for $g_n$ with at most $C_{g_n}$ contacts have $V+o_P(\sqrt n)$ bins. The error is $o(\sqrt n)$ in $L^2$ too, since the numbers of bins on the flats are bounded in $L^3$ by step 3, and the $S_k$ in $L^4$, on the scale $\sqrt n$ (`fits_guess`). Now use Lemma 11 and Proposition 3. $\square$

## 5. The density

*Proof of the Theorem* (`tower`). Start with $g_0=1$. All stages use one kind of move, *steps on one grid*, and every second one adds bumps. Let the shape $g_{K-1}$ be given.

**The move.** Divide $[0,1]$ into $M_K$ equal cells. Let $\psi_K(0)=0$, and let $\psi_K'=0$ outside of the *rises*. A rise is the last part, of relative length $\eta_K=2^{-K-3}\eta$, of a cell that lies in a flat of $g_{K-1}$. On a rise $[z,z+\lambda]$ let $\psi_K'(z+\lambda u)$ be the multiple of $E(u)E(1-u)$ for which $\psi_K$ grows by $\frac1{M_K}$. So $\psi_K\in C^\infty$, it is constant on the slopes of $g_{K-1}$, and on each flat of $g_{K-1}$
$$
|\psi_K(x)-\kappa-x|\le\frac2{M_K}\quad\text{for a constant }\kappa .\tag{8}
$$
Let $h_K=g_{K-1}+\delta_K(\psi_K-\int\psi_K)$. This is a shape: on a rise $\psi_K''=0$ only at $u=\frac12$, since $-\frac{\log u}u$ is strictly decreasing on $(0,1)$. Its flats have length at most $\frac2{M_K}$. If $K$ is odd let $g_K=h_K$. If $K$ is even let $g_K$ be $h_K$ with the bumps of step 3 for a sample size $n_K$ in the sequence of Proposition 10.

**The choices,** in the order $M_K\to\delta_K\to n_K\to\rho_K\to M_{K+1}\to\cdots$

* $M_K$ is so large that each flat of $g_{K-1}$ is longer than $\frac3{M_K}$, and the flats of $h_K$ are so short that Proposition 4 or 12 holds with $\epsilon=\frac1K$.
* $n_K>n_{K-1}$ and $\rho_K$ are from Proposition 4 for $K$ odd, and from Proposition 12 for $K$ even. The bumps of stage $K$ have total length at most $2^{-K-3}\eta$.
* All derivatives of order $0,\dots,K$ of the change $g_K-g_{K-1}$ are at most $2^{-K-3}\eta$, and this change is as small as the earlier stages ask below. It is $\delta_K$ times a fixed function, plus bumps that tend to $0$ for $n_K\to\infty$.

**The limit.** For each order the derivatives of the changes have a convergent sum of maxima. So $g_K\to f\in C^\infty[0,1]$, with $|f-1|\le\eta$ and $|f'|\le\eta$.

*$f\in\mathcal T(g_K,\rho_K)$ for all $K$* (`Chain.tilted`). All later changes are constant on each slope of $g_K$. On a flat of $g_K$ the next steps are by (8) a constant plus $\delta_{K+1}(x+e)$ with $|e|\le\frac2{M_{K+1}}$. The bumps of stage $K+1$ and all changes after it together are smaller than $\frac{\delta_{K+1}}{M_{K+1}}$, since they are chosen later. So it is enough that $\frac3{M_{K+1}}$, $\delta_{K+1}$ and the sum of the later changes are small against $\rho_K$.

*Slopes* (`Chain.slope`, `Chain.moves`). A slope is only shifted by constants later. The slopes have total length at most $\sum_K2\cdot2^{-K-3}\eta\le\frac\eta4$, so $q\le\eta$, and the numbers $q$ for $h_K$ tend to the one for $f$. The flats become arbitrarily short, so each interval contains a part of a slope, where $f'\ne0$ up to finitely many points. So $f$ is constant on no interval.

By Proposition 4 for odd $K$ and Proposition 12 for even $K$ the laws at $n_K$ tend in $d_2$ to the two normal laws of the Theorem, and $\mathbb E(m^+-m^-)^2\le\frac{n_K}K$. $\blacksquare$

## 6. Numbers

Programs, and output for the $\sin^3$ bump: [sim/varconst](../sim/varconst/README.md), [bump_zero_output.txt](../sim/varconst/bump_zero_output.txt). Standard errors in brackets.

**$\operatorname{Var}L_\alpha$** from (1), with knots on a grid of 161 places and 20,000 paths. Monte Carlo errors are about $10^{-4}$. The grid makes $Q_\alpha$ a little too large, which is not included. The last row is for the $C^1$ bump $\frac4{\sqrt5}\sin^3(2\pi t)$ of an earlier version, which the kept programs use. The second referee found the same values for it with another program, up to $0.001$.

| $\alpha$ | 0 | 0.16 | 0.5 | 1 | 1.25 | 1.5 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Pinned | 0 | 0.09 | 0.30 | 0.59 | 0.70 | 0.79 | 0.91 | 0.99 | 1.00 |
| $\operatorname{Var}L_\alpha$ | 0.429 | 0.434 | 0.473 | 0.531 | **0.539** | 0.531 | 0.492 | 0.438 | 0.430 |
| the same, $\sin^3$ bump | 0.429 | 0.434 | 0.471 | 0.530 | 0.539 | 0.533 | 0.495 | 0.439 | 0.430 |

**Samples, one flat piece, $\alpha=1$, $\sin^3$ bump.** $\varepsilon=\theta/p$ is the width of the bump divided by that of the flat, here chosen freely. $\operatorname{Var}m^+/n$, limit $0.530$ for $n\to\infty$, then $\varepsilon\to0$. Without a bump the exact value at $n=1000$ is $0.416$.

| $\varepsilon$ | 0.05 | 0.01 | 0.004 |
|---|---:|---:|---:|
| $n=1000$ | 0.591 (0.011) | 0.544 (0.012) | |
| $n=3000$ | 0.620 (0.017) | 0.552 (0.015) | 0.561 (0.016) |

The effect is clear. For $\varepsilon=0.05$ the variance is still well above the limit, and for small $\varepsilon$ all three values are above it by one to two standard errors. So the approach to $0.530$ is plausible and not shown.

**Samples with slopes,** same bump. $h=1$ on $[\frac14,\frac34]$ and slope $2$ on both sides, so $p=q=\frac12$. $n=2000$, 5000 samples each, $\varepsilon=0.02$. All numbers are divided by $n$.

| | Total | Flat part | Slopes | Covariance |
|---|---:|---:|---:|---:|
| $\alpha=1$ | 0.480 (0.009) | 0.284 (0.005) | 0.178 (0.004) | 0.009 (0.003) |
| $\alpha=0$ | 0.396 (0.008) | 0.198 (0.004) | 0.180 (0.004) | 0.009 (0.003) |

So the bump does not change the slopes and the covariance, as steps 4 and 8 say. The covariance is small and not yet $0$. The flat part grows by $0.086$ $(0.007)$, more than the $0.050$ in the limit.

**The constant $v$.** A new program for the local model of [local-model.md](local-model.md), with $N$ observations per local unit and knots that are refined inside the gaps, gives $0.366$ $(0.004)$, $0.376$ $(0.005)$ and $0.383$ $(0.014)$ for $\operatorname{Var}/N$ at $N=100$, $300$, $1000$. With no correction the limit is $0.371\pm0.003$, with a term $N^{-1/2}$ it is $0.390\pm0.012$, with $N^{-1/3}$ it is $0.398\pm0.017$. I would say $v=0.38$, between $0.36$ and $0.42$: very likely below $0.429$, but not beyond doubt.
The values $0.43$ to $0.45$ in [cantor-densities.md](cantor-densities.md) are probably an effect of coarse knots. If the knots are at observations only, or at a few fixed places in each gap, my program finds 3 to 9 percent too many bins and $0.44$ to $0.39$ at $N=100$.

## 7. In Lean

All in [lean/TwoNormal](../lean/TwoNormal). The statements are in [Interface.lean](../lean/TwoNormal/Interface.lean), and the theorem is `twoVariances : TwoVariances`. Check with `lake env lean oracle/lean/TwoNormalCheck.lean`.

| Here | Lean | Files |
|---|---|---|
| Theorem 1 | `pin_variance_mixture` | `PinCalculus*` |
| Lemma 2, Proposition 3 | `seven`, `near_full`, `nearLaw` | `Near*` |
| Proposition 4 | `plainCount`, `firstStage` | `PlainCount`, `JoinFirst` |
| Step 3 | `bumped_all`, `flatFew` | `Bump*`, `Few*` |
| Lemma 5 | `outerCount` | `Outer*` |
| Proposition 6 | `Decide.decision` | `Decide*` |
| Proposition 7 | `flatLines` | `Lines*` |
| No tie | `Ties.noTie` | `Tie*` |
| Proposition 8 | `lineCount`, `flatCount` | `Count*`, `JoinFlat` |
| Lemma 9 | `halfMoments` | `Half*` |
| Proposition 10 | `pinMoments` | `Pin*` |
| Lemma 11 | `lawLimit` | `Law*` |
| Proposition 12 | `secondStage` | `JoinSecond` |
| Section 5 | `tower` | `Tower*` |
| The theorem from its parts | `twoVariances_of_parts` | `Main` |
| No limit of $\operatorname{Var}m/n$ | `noVarianceLimit` | `NoLimit` |

**Differences.** Lean has one fixed smooth bump, `bump`, in place of $\alpha\beta$, with $e^{-1/t}$ in place of $E$. `TwoVariances` does not say $|f'|\le\eta$. Lean proves Proposition 7 before the decision and without the cost: with no knot in the zone a best list is also best for the domain with a hole, and there its knots are on one line (`lines_det`).

## 8. What is open, and the weakest points

**Open.** $v\ne2-\frac\pi2$. Whether $\sigma^2=\operatorname{Var}L_\alpha$. If this were wrong, the theorem would still hold, but the first two tables in section 6 would not be about $\sigma^2$. The same theorem for a strictly increasing density without the inequality for $v$: for one step up that is just visible I found no expansion with a clear sign.

**Weakest points of the text, in this order.** The first two are proved in Lean.

1. **Proposition 6**, the comparison of the two costs with its error terms.
2. **The quoted facts:** [V, Lemma 1], the count on a slope in Lemma 5, the stable crossings in Proposition 8, and `hasNormalLimit`. All are used in Lean in the form of theorems there.
3. The samples in section 6 are for the $\sin^3$ bump, and for widths that do not follow $\theta=\frac1{\log n}$.
