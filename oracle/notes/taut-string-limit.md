# The loss of the taut string histogram

*Proof by AI agents. **The theorem is verified in [Lean](../lean/TautString.lean)** (`taut_string_risk`, and `taut_string_rule` for one measurable rule), and so are Remark 1 (`string_minimizes`) and $G=4^{2/3}\operatorname{Var}Z$ (`chernoff_constant`, for every two-sided Brownian motion $W$). Lean also has $0.6635<G<0.6645$, see [section 8](#8-the-size-of-g). Remarks 3 to 5 and section 7 are not verified. A [second agent](../reviews/taut-string-limit-referee.md) refereed the text below before that.*

The background is in [taut-string.md](taut-string.md).

## 1. The theorem

$X_1,\dots,X_n$ are independent with density $f\in H^1[0,1]$, and $F_n$ is their empirical distribution function. Let $\varepsilon=\varepsilon_n>1/n$. The **string** $S$ is the shortest path with
$$
S(0)=0,\quad S(1)=1,\qquad F_n(x)-\varepsilon\le S(x)\le F_n(x-)+\varepsilon\quad(0<x<1).
$$
It is piecewise linear, and its interior vertices are observations. The slope is $s=S'$. The **taut string histogram** $h$ has the same bins and the height $N_I/(n|I|)$ on each bin $I$, where an observation at an edge is counted in the taller of the two bins (by $s$).

$f$ is *piecewise monotone* if $[0,1]$ is a finite union of intervals on which $f$ is monotone. Flat stretches and zeros are allowed. Let $Z=\arg\max_t(W(t)-t^2)$ and
$$
G=4^{2/3}\operatorname{Var}Z\approx0.664 .
$$

> **Theorem.** Let $f\in H^1[0,1]$ be a piecewise monotone density. Suppose
> $$n^{2/3}\varepsilon_n\to\infty\qquad\text{and}\qquad \varepsilon_n=O(n^{-1/2}).$$
> Then
> $$n^{2/3}\,\mathbb E\int(h-f)^2\to G\int(f|f'|)^{2/3},$$
> and the same holds for the slope $s$ in place of $h$.

The oracle has the limit $C\int(f|f'|)^{2/3}$ with $C\approx0.22$. So the taut string has $G/C\approx3.0$ times the oracle's risk, for every such $f$ that is not uniform.

**Remarks.**

1. *It is a penalized histogram.* $s$ minimizes $\frac12\int g^2-\int g\,dF_n+\varepsilon\operatorname{TV}(g)$ over functions of bounded variation with $g(x)=\max\{g(x-),g(x+)\}$. *Proof.* Let $H=S-F_n$. Then $H(0)=H(1)=0$, and integration by parts gives $\int gs-\int g\,dF_n=\int g\,dH=-\int H\,dg\ge-\varepsilon\operatorname{TV}(g)$. Here $H(x-)\le\varepsilon$ is used where $g$ jumps up, and $H(x)\ge-\varepsilon$ where it jumps down. There is equality for $g=s$, since $s$ goes up only on the upper wall and down only on the lower wall. So the criterion at $g$ is at least $\frac12\int g^2-\int gs\ge-\frac12\int s^2$, which is its value at $s$. $\square$ The histogram $h$ is the refit without the shrinkage. The rule for an observation at an edge is the maximum in the criterion.
2. *No constant has to be chosen.* $\varepsilon=cn^{-1/2}$ works for every $c>0$, and so does $\varepsilon=n^{-3/5}$. The string need not find the right number of modes.
3. *The Grenander estimator $\hat f$ of a decreasing density with $f(0)>0$ has infinite risk*, since $\int\hat f^2\ge1/(n^2X_{(1)})$ and $\mathbb E\,1/X_{(1)}=\infty$. (With the weight $x$ in the loss it is [finite](../../literature/taut-string.md#the-weighted-bound-of-shashiashvili).) The tube removes this. In a stretch around a point where $s\ge v$, that ends inside $(0,1)$ on some side, there are at least $\varepsilon n$ observations.
4. For $\varepsilon=n^{-2/3}$ the constant of the histogram is clearly larger than $G$ in simulations (section 7).
5. *The upper condition is sharp for powers* (**Lean**, [`wide_tube`](../lean/StringEnds/Examples.lean), with another density). The referee's sketch: For $\varepsilon=n^{-\gamma}$ with $\gamma<\frac12$ and $f=c-|x-m|^a$ near $m$, with $a>\frac12$ close to $\frac12$, the scaled loss tends to infinity.

## 2. Notation and noise

$B=\sup f$, $\Gamma=F_n-F$, $\omega=n^{2/3}\varepsilon\to\infty$. $C$ and $C_p$ depend on $f$ (and $p$) only and change from line to line. $\Gamma$ of an interval is the difference of $\Gamma$ or its left limits at the ends. For $x\in[0,1]$, $\ell>0$ let $D_\ell(x)$ be the supremum of $|\Gamma(J)|$ over intervals $J\subset[x-\ell,x+\ell]\cap[0,1]$, open or closed at either end.

**(N)** $\mathbb ED_\ell(x)^p\le C_p(\ell/n)^{p/2}$ for $\ell\ge1/n$, $p\ge2$. *Proof.* Let $N$ be the number of observations in the window and $\pi\le2B\ell$ its probability. Given $N$, they are independent. By the inequality of Dvoretzky, Kiefer and Wolfowitz the deviation is at most $(N/n)\cdot O_{L^p}(N^{-1/2})+|N/n-\pi|$, and $\mathbb EN^{p/2}+\mathbb E|N-n\pi|^p\le C_p(n\ell)^{p/2}$ as $n\ell\ge1$. $\square$

**(S)** Let $m=\lceil n\varepsilon/8\rceil$, so $m\ge\omega n^{1/3}/8$. A window with $\ell\le1/n$ and $D_\ell(x)\ge\varepsilon/4$ has at least $m$ observations when $n$ is large. This has probability at most $(2Bn\ell)^m/m!$. Below, windows shorter than $1/n$ matter only on such events. All sums over them, also with weights $\ell^{-k}$ and factors $N^k$ for fixed $k$, are smaller than every power of $n$, because $m\to\infty$ and $C^m m^k/m!$ is. They are not mentioned again.

Let
$$
R(x)=\sup_\ell\frac{8}{\ell}D_\ell(x)\mathbf 1\{D_\ell(x)\ge\varepsilon/2\},\qquad
R_h(x)=\sup\Big\{\frac{|\Gamma([y,z])|}{z-y}:y\le x\le z,\ z-y\ge h\Big\},
$$
the first supremum over $\ell\in\{2^{-k}\}$, $k\ge0$. If $x\in[y,z]$ and $z-y\le\ell<2(z-y)$, then $[y,z]\subset[x-\ell,x+\ell]$. So for all $y\le x\le z$, if the observations are distinct and $\varepsilon>2/n$,
$$
\frac{(|\Gamma([y,z])|-\varepsilon)_+}{z-y}\le R(x).\tag{1}
$$

**Lemma 1.** For $p\ge2$, $h\ge1/n$ and $n\varepsilon\ge N_0(f,p)$: $\mathbb ER(x)^p\le C_p(n\varepsilon)^{-p}$ and $\mathbb ER_h(x)^p\le C_p(nh)^{-p/2}$. For every $\kappa>0$, $\mathbb E\sup_xR(x)+\mathbb E\sup_xR_{n^{-1/3}}(x)\le C_\kappa n^{\kappa-1/3}$.

*Proof.* By (N) with exponents $p$ and $4p$,
$$
\mathbb ED_\ell^p\mathbf 1\{D_\ell\ge\varepsilon/2\}\le C\min\{(\ell/n)^{p/2},(\ell/n)^{2p}\varepsilon^{-3p}\}.
$$
Divide by $\ell^p$ and sum over dyadic $\ell$. The terms decrease geometrically away from $\ell=\varepsilon^2n$, where they are $C(n\varepsilon)^{-p}$. For $R_h$ sum $\ell^{-p}(\ell/n)^{p/2}$ over dyadic $\ell\ge h$. For the suprema replace the windows of length $\ell$ by the $O(1/\ell)\le O(n)$ windows of length $2\ell$ around the multiples of $\ell$. The $p$-th moments grow by a factor $Cn$. Take $p$ large and use $\mathbb EY\le(\mathbb EY^p)^{1/p}$ and $n\varepsilon\ge n^{1/3}$. $\square$

## 3. What the string satisfies

An interior vertex $c$ is *upper* if the slope increases there. Then $S(c)=F_n(c-)+\varepsilon$. It is *lower* if the slope decreases, and then $S(c)=F_n(c)-\varepsilon$. (Otherwise the path could be shortened.) Between two consecutive lower vertices $S$ is convex, and between two consecutive upper ones concave.

Let $x$ be in the interior of a bin, $v=s(x)$, and let $[a,b]$ be the closure of the component of $\{s\ge v\}$ around $x$. Then $a=0$ or $a$ is an upper vertex, and $b=1$ or $b$ is a lower vertex. For $a\le y<z\le b$
$$
v(z-y)\le S(z)-S(y)\le F_n(z)-F_n(y)+c\varepsilon,\tag{2}
$$
where $c$ is the sum of a term for each end (with left limits of $F_n$ at the ends where needed):

* for $z$: $-1$ if $z=b<1$, $0$ if $z=1$, and $1$ otherwise,
* for $y$: $-1$ if $y=a>0$, $0$ if $y=0$, and $1$ otherwise.

**Pieces.** Let $f$ be non-constant. Write $[0,1]$ as a union of intervals $J$ with common ends on which $f$ is alternately nonincreasing and nondecreasing and not constant on any $J$. The uniform density is treated at the end of section 4. We bound $(s-f)_+$ on a nonincreasing piece $J=[p,q]$. All other cases, $(s-f)_+$ on nondecreasing pieces and $(s-f)_-$, follow by the reflections $x\mapsto1-x$ and $(S,F_n,f)\mapsto(-S,-F_n,-f)$. They keep all that is used: monotonicity on a piece, bounds on $f'$ and on the oscillation of $f$, bounds on $|\Gamma(J)|$ for intervals with any kind of ends, and (2). That $f\ge0$ is not used in sections 3 and 4.

For $x\in J$ let $\Delta(x)=\int_x^q(f(x)-f)$. It is continuous and nonincreasing in $x$, with $\Delta(q)=0<\Delta(p)$. Let $\operatorname{osc}_h(x)=\sup\{|f(t)-f(x)|:|t-x|\le h\}$.

**Lemma 2.** Let $x\in J$ and $h>0$. Call $x$ *plain* if $b\le q$ and $b<1$, or if $\Delta(x)\ge3\varepsilon$.

* (a) If $x$ is plain, $s(x)-f(x)\le\operatorname{osc}_h(x)+R_h(x)+R(x)$.
* (b) Otherwise $s(x)-f(x)\le\dfrac{2\varepsilon+|\Gamma([x,q])|}{q-x}$.

*Proof.* (a) Let $y=\max(a,x-h)$. First let $b\le q$, $b<1$, and use (2) with $z=b$. On $[y,x]$ we have $f\le f(x)+\operatorname{osc}_h(x)$, and on $[x,b]\subset J$ we have $f\le f(x)$. So
$$
v-f(x)\le\operatorname{osc}_h(x)+\frac{|\Gamma([y,b])|+c\varepsilon}{b-y}.
$$
If $y=x-h>a$, then $c=0$ and $b-y\ge h$, and the last term is at most $R_h(x)$. If $y=a$, then $c\le-1$, and it is at most $R(x)$ by (1). Now let $b>q$ or $b=1$. Then $q\le b$. Use (2) with $z=q$ and $c\le2$. Here $\int_y^qf\le(q-y)(f(x)+\operatorname{osc}_h(x))-\Delta(x)$. As $\Delta(x)\ge3\varepsilon$, the last term is now $(|\Gamma([y,q])|+2\varepsilon-3\varepsilon)/(q-y)\le R(x)$.

(b) Now $q\le b$. Use (2) with $y=x$, $z=q$, $c\le2$ and $f\le f(x)$ on $[x,q]$. $\square$

**The critical zones.** For large $n$ let $d\in J$ be the largest point with $\Delta(d)=3\varepsilon$. Points of $J$ that are not plain are in $(d,q]$. If $q<1$, the next piece is nondecreasing and has by reflection a point $d'>q$ in the same role. Let $D=[d,d']$, and $D=[d,1]$ if $q=1$. Let $M=\max_Df-\min_Df$.

**Lemma 3.** $M=o(n^{-1/6})$. For $x\in(d,q)$ that is not plain, $s(x)-f(x)\le M+E+R(x)$. Here $E$ is the sum of $\operatorname{osc}_h+R_h+R$ at $d$ and (if $q<1$) at $d'$ with $h=n^{-1/3}$, and $\mathbb EE=o(n^{-1/6})$.

*Proof.* Let $g=f(d)-f$ on $[d,q]$, $M_1=g(q)$ and $\eta=\int_d^qf'^2$. If $M_1>0$, then $g(q-t)\ge M_1-\sqrt{\eta t}$ and $M_1^2/\eta\le q-d$, so
$$
3\varepsilon=\int_d^qg\ge\int_0^{M_1^2/\eta}(M_1-\sqrt{\eta t})\,dt=\frac{M_1^3}{3\eta},\qquad M_1\le(9\eta\varepsilon)^{1/3}.
$$
As $n\to\infty$, $d$ tends to the start of the flat stretch of $f$ (possibly one point) that ends at $q$, so $\eta\to0$. As $\varepsilon=O(n^{-1/2})$, $M_1=o(n^{-1/6})$. The same holds on $[q,d']$, and $M$ is the larger of the two.

For the second claim let $v=s(x)$ and $[a,b]$ be as before. If $a\le d$, then $s(d)\ge v$. As $d$ is plain, Lemma 2 (a) gives $v\le f(d)+E$, and $f(d)-f(x)\le M$. If $q<1$ and $b\ge d'$, use $d'$ in the same way. Otherwise $d<a$, and $b<d'$ or $b=1=q$. Use (2) with $y=a$, $z=b$, $c\le-1$, and $f\le\max_Df$ on $[a,b]$. With (1), $v\le\max_Df+R(x)$.

$\operatorname{osc}_h(d)\le(h\sup_{|K|\le 2h}\int_Kf'^2)^{1/2}=o(n^{-1/6})$, and the other parts of $E$ are $O(n^{-1/3})$ in mean by Lemma 1. ($d$ is not random, and almost surely not a vertex.) $\square$

## 4. Two bounds in mean

Let $P^+$ be the event that $x$ is plain for $(s-f)_+$, and $P^-$ the same for $(s-f)_-$.

**Lemma 4.** $\displaystyle\mathbb E\int(s-f)_+^2\mathbf 1_{(P^+)^c}=o(n^{-2/3})$, and the same with minus signs.

*Proof.* Take one zone and $x\in(d,q)$, $t=q-x$, $A=M+E$. By Lemmas 2 (b) and 3, $(s-f)_+$ is at most
$$
R(x)+\min\Big(A,\frac{2\varepsilon}t\Big)+\min\Big(A,\frac{|\Gamma([x,q])|}t\Big).
$$
The first term has $\mathbb E\int R^2\le C(n\varepsilon)^{-2}=C\omega^{-2}n^{-2/3}$. For the second, $\int_0^\infty\min(A,2\varepsilon/t)^2dt=4\varepsilon A$, with mean $O(n^{-1/2})\,o(n^{-1/6})$. For the third use $A^2$ for $t\le1/n$, where $\mathbb EA^2\le C$, and $\mathbb E|\Gamma([x,q])|^2\le Bt/n$ for $t>1/n$. Together this is at most $C\log n/n$. $\square$

**Lemma 5.** Let $\mu\ge|f'|$ be the maximal function of $|f'|$. For almost every $x$,
$$n^{2/3}\,\mathbb E\big[(s-f)_\pm^2(x)\mathbf 1_{P^\pm}\big]\le C(1+\mu(x))^{2/3},$$
and the right side is integrable. If $\mu(x)<\infty$, then $n^{4/3}\,\mathbb E[(s-f)_\pm^4(x)\mathbf 1_{P^\pm}]$ is bounded in $n$.

*Proof.* Take $h=\max\{n^{-1/3}(1+\mu)^{-2/3},n^{-1}\}$ in Lemma 2 (a), with $\operatorname{osc}_h\le2h\mu$ and $\operatorname{osc}_h\le B$. If $1+\mu\le n$, then $\operatorname{osc}_h\le2n^{-1/3}(1+\mu)^{1/3}$ and $\mathbb ER_h^2\le Cn^{-2/3}(1+\mu)^{2/3}$, and $\mathbb ER^2\le Cn^{-2/3}$. If $1+\mu>n$, all three terms are bounded in mean square, and $n^{2/3}\le(1+\mu)^{2/3}$. The fourth moment is the same. $\mu\in L^2$, since $f'\in L^2$. $\square$

*The uniform density.* Let $f=1$. If $[a,b]=[0,1]$, then $v\le1$ by (2). Otherwise (2) with $y=a$, $z=b$ has $c\le-1$, and $v-1\le R(x)$. So $|s-1|\le R$, and the loss of $s$ is $O((n\varepsilon)^{-2})=o(n^{-2/3})$ in mean, as claimed.

## 5. The limit at a point

**Proposition 6.** For almost every $x$,
$$n^{2/3}\,\mathbb E\big[(s-f)_+^2\mathbf 1_{P^+}+(s-f)_-^2\mathbf 1_{P^-}\big](x)\to G\,(f(x)|f'(x)|)^{2/3}.$$

With Lemmas 4 and 5 and dominated convergence this proves the theorem for $s$, and also
$$
n^{2/3}\,\mathbb E\int(s-f)^2\to G\int(f|f'|)^{2/3}.
$$

*Proof for $f'(x)=0$.* Take $h=Kn^{-1/3}$ in Lemma 2 (a). Then $\operatorname{osc}_h(x)=o(h)$, and $\limsup n^{2/3}\mathbb E[\dots]\le C/K$ for every $K$.

*Proof for $f'(x)\ne0$.* Almost every such $x$ is interior to a piece $J$ and $f$ is differentiable at $x$. Then $f(x)>0$. Let $J$ be nonincreasing and $\theta=-f'(x)>0$. Now $\Delta(x)>0$ is fixed, and so is its counterpart $\int_p^x(f-f(x))$ for $(s-f)_-$. So $x$ is plain in both senses for large $n$. By the fourth moments it suffices that
$$
n^{1/3}(s(x)-f(x))\to(4f(x)\theta)^{1/3}Z\quad\text{in law.}\tag{3}
$$

**Curvature.** Choose $\delta>0$ with $[x-3\delta,x+3\delta]\subset J$ and $|f(t)-f(x)+\theta(t-x)|\le\frac\theta{100}|t-x|$ there. For $y<c<z$ in this interval let $\alpha=c-y$, $\beta=z-c$ and
$$
k(y,c,z)=F(c)-\frac{\beta F(y)+\alpha F(z)}{\alpha+\beta}=\frac{\alpha\beta}{\alpha+\beta}\Big(\frac1\alpha\int_y^cf-\frac1\beta\int_c^zf\Big)\ge0.
$$
If $|c-x|\le\max(\alpha,\beta)$, the bracket is at least $\frac\theta2(\alpha+\beta)-\frac{\theta}{100}\cdot4\max(\alpha,\beta)$, so
$$
k(y,c,z)\ge c_1\alpha\beta,\qquad c_1=\theta/4.\tag{4}
$$

**Step 1. The bin with $x$ is short.** For every fixed $\eta>0$ its length is at most $\eta$ with probability tending to one. Otherwise $S$ is linear on an interval of length $\eta/2$ with end $x$. There $|S-F|\le\varepsilon+\sup|\Gamma|\to0$ in probability. But $F$ is not linear on either of the two intervals.

**Step 2. No upper vertices near.** *Let $K>0$. With probability tending to one, no upper vertex is within $Kn^{-1/3}$ of $x$, and no end of the bin with $x$ is an upper vertex.*

Let $c$ be an upper vertex as in one of the two claims. By step 1 we may assume $|c-x|\le\delta$. Let $y_0<c<z_0$ be the nearest lower vertices on both sides, or $0$ and $1$. $S$ is convex on $[y_0,z_0]$. Let $y=\max(y_0,c-\delta)$, $z=\min(z_0,c+\delta)$, $\alpha=c-y$, $\beta=z-c$. By convexity $(\alpha+\beta)S(c)\le\beta S(y)+\alpha S(z)$. Here $S(c)=F_n(c-)+\varepsilon$. If $\alpha<\delta$, then $y=y_0>0$, since $c-\delta>0$, and $S(y)=F_n(y)-\varepsilon$. Always $S(y)\le F_n(y)+\varepsilon$. The same holds for $z$. Suppose $\alpha\le\beta$. The other case is the same. Then with $g_1=|\Gamma([y,c])|$, $g_2=|\Gamma([c,z])|$
$$
g_1+\frac\alpha\beta g_2\ge k(y,c,z)+\varepsilon\mathbf 1\{\alpha<\delta\}.\tag{5}
$$

*Case A: $|c-x|\le\max(\alpha,\beta)=\beta$.* This always holds in the second claim, since then the bin with $x$ is in $[y_0,z_0]$ and $|c-x|\le\delta$. If $\alpha=\beta=\delta$, (4) and (5) give $\sup|\Gamma|\ge c\,\delta^2$, which has probability tending to zero. If $\alpha<\delta$, one of the following holds:

* (i) $g_1\ge\frac12(\varepsilon+c_1\alpha\beta)$,
* (ii) $\frac\alpha\beta g_2\ge\frac12(\varepsilon+c_1\alpha\beta)$, and then $g_2\ge\frac14(\varepsilon+c_1\beta^2)$.

Round $\alpha=tn^{-1/3}$ and $\beta=un^{-1/3}$ to powers of two. Lengths below $1/n$ are covered by (S). In (ii), $D_{2\beta}(x)\ge c(\varepsilon+\beta^2)$. By (N) the probability of this for some $u$ is at most
$$
C_p\sum_u\Big(\frac{u^{1/2}}{\omega+u^2}\Big)^p\le C_p\,\omega^{-3p/4}\to0.
$$
In (i) there is an interval of length $\alpha$ within $2\beta$ of $x$ with $|\Gamma|\ge c(\varepsilon+\alpha\beta)$. It is in one of $C\beta/\alpha$ windows. By (N) with $p=8$ the probability is at most
$$
C\sum_{t\le u}\frac ut\Big(\frac{t^{1/2}}{\omega+tu}\Big)^8=C\sum_{t\le u}\frac{ut^3}{(\omega+tu)^8}.
$$
For $t^2\le\omega$ the sum over $u$ is at most $Ct^2\omega^{-7}$, and for $t^2>\omega$ at most $Ct^{-12}$. In total this is at most $C\omega^{-6}\to0$.

*Case B: $\max(\alpha,\beta)<|c-x|\le Kn^{-1/3}$.* Then $g_1+g_2\ge\varepsilon$ by (5) and $k\ge0$, so $D_{2Kn^{-1/3}}(x)\ge\varepsilon/2$. By (N) this has probability at most $C(K^{1/2}/\omega)^2\to0$.

**Step 3. The bin with $x$ has length at most $Kn^{-1/3}$, except on an event with $\limsup_n$ probability at most $CK^{-3}$.** By steps 1 and 2 we may assume that its ends $e_1,e_2$ are lower vertices and its length is $\ell\le\delta$. Let $c$ be the midpoint. $S$ is linear on the bin, $S(e_i)=F_n(e_i)-\varepsilon$ and $S(c)\ge F_n(c)-\varepsilon$. So $2D_\ell(x)\ge k(e_1,c,e_2)\ge c_1\ell^2/4$ by (4). For lengths $\ell\ge Kn^{-1/3}$ this has probability at most $C\sum_{u\ge K}(u^{1/2}/u^2)^2\le CK^{-3}$.

**Step 4. The string is the least concave majorant.** On the good events of steps 2 and 3, let $V=[x-Kn^{-1/3},x+Kn^{-1/3}]$. $S$ is concave on $V$ and lies above $F_n-\varepsilon$. The bin $[e_1,e_2]$ with $x$ is in $V$, $x$ is almost surely in its interior, and $S=F_n-\varepsilon$ at $e_1$ and $e_2$. Let $\widehat F$ be the least concave majorant of $F_n$ on $V$. Then $\widehat F-\varepsilon\le S$ on $V$, with equality at $e_1$ and $e_2$, and so on $[e_1,e_2]$, where $S$ is linear. Hence $s(x)=\widehat F'(x)$.

**Step 5. The limit.** On $[-K,K]$
$$
n^{2/3}\big(F_n(x+n^{-1/3}t)-F_n(x)-n^{-1/3}f(x)t\big)\to Y(t)=\sqrt{f(x)}\,W(t)-\tfrac\theta2t^2
$$
in law, uniformly. The slope at $0$ of the least concave majorant on $[-K,K]$ is almost surely continuous at $Y$, since $0$ is almost surely not a vertex. So $n^{1/3}(\widehat F'(x)-f(x))$ tends in law to this slope for $Y$. Almost surely the majorants of $Y$ on $[-K,K]$ and on $\mathbb R$ agree near $0$ for all large $K$. So as $K\to\infty$ the slope tends to that of the least concave majorant of $Y$ on $\mathbb R$. By scaling and the switch relation (Groeneboom 1985) this has the law of $(4f(x)\theta)^{1/3}Z$. Let first $n\to\infty$ and then $K\to\infty$. With step 3, (3) follows. Finally $\mathbb EZ=0$. $\square$

## 6. The histogram

By section 3, $h-s$ on a bin $I$ is $k\varepsilon/|I|$ with $k=2$ at a peak (upper vertex on the left, lower on the right), $k=-2$ at a dip, $k\in\{-1,0,1\}$ for the first and last bin, and $k=0$ otherwise. This uses the rule for the edges: $S(b)-S(a)$ is $\pm\varepsilon$ terms plus the share of the observations in $I$, with an upper vertex counted to its right and a lower vertex to its left, which is the taller side. By Minkowski's inequality the theorem for $h$ follows from
$$
\mathbb E\int(h-s)^2=o(n^{-2/3}).
$$
For the uniform density let $[0,1]$ be one piece that is both nonincreasing and nondecreasing. We treat the bins with $k>0$. The others follow by reflection. Let $T_I=k\varepsilon/|I|$, so $\int_I(h-s)^2=k\varepsilon T_I$. Since $h_I=\frac1{|I|}(\int_If+\Gamma(I))$,
$$
T_I=\frac{\Gamma(I)}{|I|}+\frac1{|I|}\int_If-s_I.\tag{6}
$$

**(A) Bins with $|\Gamma(I)|\ge\varepsilon/2$.** For $x\in I$ choose dyadic $\ell$ with $|I|\le\ell<2|I|$. Then $D_\ell(x)\ge\varepsilon/2$ and $T_I\le4\varepsilon/\ell\le R(x)$. So these bins contribute at most $\int R^2$, which is $O((n\varepsilon)^{-2})$ in mean.

**(B) Bins with $|\Gamma(I)|<\varepsilon/2$.** Then $\Gamma(I)/|I|\le T_I/2$, and (6) gives
$$
T_I\le2Q,\qquad Q=\sup_x(f(x)-s(x))_+.
$$
*$\mathbb EQ=o(n^{-1/6})$.* This follows from Lemmas 2 (a) and 3 with $h=n^{-1/3}$, the uniform bounds in Lemma 1, and $\sup_x\operatorname{osc}_h(x)=o(n^{-1/6})$. (For the uniform density $Q\le\sup R$.) So any bounded number of bins in (B) contributes at most $C\varepsilon\,\mathbb EQ=O(n^{-1/2})\,o(n^{-1/6})$ in mean.

**(C) All but a bounded number of the bins in (B) are harmless.** Leave out the first and the last bin. Let $I=[a,b]$ be a peak, $a'<a$ the nearest lower vertex on the left or $0$, and $b'>b$ the nearest upper vertex on the right or $1$.

*Let $[a',b]$ be in a nonincreasing piece.* $S$ is convex on $[a',b]$. Let $\alpha=a-a'$, $\beta=|I|$. As for (5), with $k(a',a,b)\ge0$, $S(a')\le F_n(a')$ and $S(b)=F_n(b)-\varepsilon$,
$$
\beta|\Gamma([a',a])|+\alpha|\Gamma(I)|\ge\varepsilon(\alpha+\beta).
$$
As $|\Gamma(I)|<\varepsilon/2$, $|\Gamma([a',a])|\ge\frac\varepsilon2\cdot\frac{\alpha+\beta}\beta$. For $x\in I$ and dyadic $\ell$ with $\alpha+\beta\le\ell<2(\alpha+\beta)$ this gives $D_\ell(x)\ge\varepsilon/2$ and
$$
T_I=\frac{2\varepsilon}\beta\le\frac{4D_\ell(x)}{\alpha+\beta}\le R(x).
$$
So these bins contribute at most $\int R^2$. By reflection the same holds if $[a,b']$ is in a nondecreasing piece.

*The other peaks.* For these $[a',b']$ is not in one piece, so a common end of two pieces is in its interior. For peaks $I_1<I_2<I_3$, in this order, $b_1'\le a_2<b_2\le a_3'$. So the intervals $[a_1',b_1']$ and $[a_3',b_3']$ have no common interior point, and each end of a piece is in the interior of at most two of the intervals $[a',b']$. The number of these peaks is at most twice the number of pieces, and (B) applies. $\square$

## 7. Simulation

$f(x)=1+0.8\cos2\pi x$, $n^{2/3}\,\mathbb E(\text{loss})/\int(f|f'|)^{2/3}$ for the histogram. The limit is $0.664$ when $n^{2/3}\varepsilon\to\infty$. Code: [limit.R](../sim/tautstring/limit.R).

| $n$ | $n^{-2/3}$ | $2n^{-2/3}$ | $4n^{-2/3}$ | $8n^{-2/3}$ | $0.5n^{-1/2}$ | $n^{-1/2}$ |
|---|---|---|---|---|---|---|
| $10^3$ | 1.28 | 0.89 | 1.03 | 1.80 | 0.91 | 0.95 |
| $10^4$ | 1.21 | 0.77 | 0.80 | 1.05 | 0.76 | 0.83 |
| $10^5$ | 1.16 | 0.73 | 0.72 | 0.81 | 0.72 | 0.78 |
| $10^6$ | 1.11 | 0.69 | 0.69 | 0.72 | 0.69 | 0.74 |

Standard errors are at most $0.01$, and at most $0.04$ in the first column.

The first four columns are outside the theorem, since $n^{2/3}\varepsilon$ is fixed. For $\varepsilon=n^{-2/3}$ the value is far from $0.664$, which suggests that the lower condition on $\varepsilon$ cannot be dropped. This is not proved. The extra loss for the larger tubes is that of the bins at the mode, the dip and the ends. The slope $s$ is slower: for $\varepsilon=n^{-1/2}$ it has 1.65, 1.43, 1.24, 1.10.

## 8. The size of $G$

This section has the proofs of two bounds in [section 2 of the entry](../entries/taut-string.md#2-the-size-of-the-constant). There $v=\operatorname{Var}Z$ and $\mathbb E\max_t(W(t)-t^2)=3v$ (Theorem 3 of the entry). Both are in Lean.

### $0.6635<G<0.6645$

**Lean** ([`tautG_digits`](../lean/TautRange/Digits.lean)). Let $\psi(x)$ be the chance that a Brownian motion $B$ reaches $x+s^2$ for some $s\ge0$. The two halves of $W$ are independent, so $\mathbb E\max_t(W(t)-t^2)=\int_0^\infty(2\psi-\psi^2)$. For any numbers $c_1,\dots,c_N$
$$P(t,z)=\sum_{j\le N}c_j\,e^{-jz/2-j^2t/8},\qquad z=x-B(t),$$
is a martingale. Stop it when $B$ reaches the parabola, which is where $z=-t^2$, or at a fixed time $T$.

* If $P\le1$ on the parabola up to $T$ and $P\le0$ above it at time $T$, then $P(0,x)$ is at most the chance to reach the parabola before $T$, so $P(0,x)\le\psi(x)$ (**Lean**, [`hit_ge`](../lean/TautRange/Stop.lean)).
* If $P\ge1$ on the parabola up to $T$ and $P(T,z)\ge e^{-4T(z+T^2)}$ above it, then $\psi(x)\le P(0,x)$ (**Lean**, [`hit_le`](../lean/TautRange/Stop.lean)). The last function bounds the chance to reach the parabola after $T$. This is seen from one more exponential martingale.

With $q=e^{-x/2}$ the bound $P(0,x)=\sum c_jq^j$ is a polynomial, so the integral over a window of $q$ is a rational number. The $c_j$ were found by [linear programming](../sim/tautstring/digits.py): two lower bounds with $N=28$, $T=2$, and four upper bounds with $N=25$, $T=\frac32$. Lean does not trust the search. It tests the
inequalities on the parabola and at time $T$ [with whole numbers](../lean/TautRange/Check.lean), in the kernel and without `native_decide`, and the test is [proved to be right](../lean/TautRange/Sound.lean). $\square$

### By hand: $\pi^{-2/3}\le G<(3/4)^{2/3}$

**Lean** ([`tautG_between`](../lean/TautRange/Main.lean)). The constants are about $0.466$ and $0.8255$.

*Proof of the upper bound.* Let $b>0$. By the proof of Theorem 3 $4v-2b\,\mathbb E|Z|=\mathbb E(W(Z)-2b|Z|)$. This is at most the mean of the larger of $\sup_{t\ge0}(W(t)-2bt)$ and $\sup_{t\ge0}(W(-t)-2bt)$, which are independent and exceed $a$ with probability $e^{-4ab}$. So
$$4v-2b\,\mathbb E|Z|\le\int_0^\infty\bigl(2e^{-4ab}-e^{-8ab}\bigr)\,da=\frac3{8b}.$$
$|Z|$ is not constant, so $\mathbb E|Z|<\sqrt v$. With $b^3=\frac3{16}$ this gives $(2\sqrt v+b)(\sqrt v-b)<0$, that is $v<b^2=(\frac3{16})^{2/3}$. $\square$

*Proof of the lower bound.* Stop at distance $a$. The maximum is at least $\max(S_1,S_2)-a^2$, where $S_1,S_2$ are the maxima of $W$ over $[0,a]$ and $[-a,0]$. By reflection they are distributed as $\sqrt a|x|$ and $\sqrt a|y|$ with $x,y$ independent standard normal. As $\max(|x|,|y|)=\frac12(|x+y|+|x-y|)$, the mean is $2/\sqrt\pi$.
So $3v\ge2\sqrt{a/\pi}-a^2$, and $a^3=\frac1{4\pi}$ gives $v\ge a^2$. $\square$
