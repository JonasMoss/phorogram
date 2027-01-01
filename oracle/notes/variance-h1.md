# The variance theorem in $H^1[0,1]$

Continues [variance-general.md](variance-general.md) = [V]. Also used: [variance-clt.md](variance-clt.md) = [D], [limit-theorem.md](limit-theorem.md) = [L], [compact-h1-counts.md](compact-h1-counts.md) = [H].

**Status.** Written proof. Lean has Theorem 1 for densities with a continuous derivative near almost every point with $f'\ne0$, by another proof, see [section 12](#12-theorem-1-in-lean). The rest is not in Lean. [Refereed](../reviews/variance-h1-referee.md), repairs reread (second reading, same file), S1 to S4 edited afterwards. All changes are listed in [section 11](#11-changes-after-the-referee-report).
**The full target is not proved.** Proved are the sharp lower bound for every density, and the full statement under one extra condition (R) on long irregular stretches. [Section 9](#9-the-obstacle) shows by an explicit example what is missing, already for $f'=\pm c$.

## 1. Results

$m=m^\pm$ as in [theorems.md](theorems.md), $v$ is the constant of [D, Theorem 4]. All statements hold for fixed $n$ and in the Poisson model, unless one model is named.

**Theorem 1 (lower bound, every density on $\mathbb R$).** Let $f$ be any density on $\mathbb R$, and $\mathcal D$ the set of all $x$ for which there are numbers $f(x)>0$ and $f'(x)\ne0$ with
$$
f(y)=f(x)+f'(x)(y-x)+o(|y-x|)\quad\text{as }y\to x,\text{ for almost every }y. \tag{0}
$$
Then
$$
\liminf_{n\to\infty}\frac{\operatorname{Var}m^\pm}n\ \ge\ v\,P(\mathcal D).
$$

*Which class.* $\mathcal D$ does not depend on the version of $f$. Where $f$ has a derivative $f'\ne0$ in the usual sense, $f>0$, since $f\ge0$. So $P(\mathcal D)=P\{f'\ne0\}$ whenever $f$ is differentiable almost everywhere on $\{f>0\}$: for $f\in H^1[0,1]$, $H^1(\mathbb R)$ and $W^{1,1}_{loc}$, for locally bounded variation (jumps and singular parts allowed), and under condition (T) of [theorems.md](theorems.md). No tail condition is needed, and $\mathbb Em$ may be of larger order than $n^{2/3}$.
For such $f$: $\operatorname{Var}m\ge(v-o(1))\,n$ if $f'\ne0$ almost everywhere on $\{f>0\}$, and $\operatorname{Var}m\ge c_fn$ for $n\ge n_0(f)$ if $P\{f'\ne0\}>0$, in particular for every non-uniform $f\in H^1[0,1]$.
For a density on $[0,1]$ the bins may partition $[0,1]$ or $\mathbb R$. Theorem 1 holds in both cases, since its proof is local.
*Not covered:* a derivative in a weaker sense only. If $f$ is essentially unbounded on every interval, $\mathcal D=\varnothing$ and the theorem is empty.

**A class that can be checked at sight.** Let $f$ be a density on $[0,1]$ with $f'$ Lipschitz and $|\{|f'|\le s\}|=O(s^a)$ as $s\to0$ for some $a>\frac12$. Then
$$
\operatorname{Var}m^\pm\sim v\,n,\qquad\frac{m^\pm-\mathbb Em^\pm}{\sqrt n}\Rightarrow N(0,v).
$$
This is Corollary 5 with $b=1$. $f$ may have zeros and infinitely many local extrema. Nondegenerate zeros of $f'$ have $a=1$.

From here on, and in sections 5, 6, 8 and 9, $f$ is a density in $H^1[0,1]$ and $F=\sup f$.

**Good points.** $\eta,R,D_0$ are absolute constants (fixed in section 3), $d_n=D_0\log n$. A point $x$ is *$n$-good* if there is a slope $\beta\ne0$ such that, with
$$
\ell=\Bigl(\frac{f(x)}{n\beta^2}\Bigr)^{1/3},\qquad N=nf(x)\,\ell, \tag{1}
$$
$N\ge\log^4n$, $x$ has distance at least $(R+2)\ell$ from $0$ and $1$, and for $y\in[0,1]$
$$
|f(y)-f(x)-\beta(y-x)|\le\eta\,|\beta|\max(\ell,|y-x|)\qquad(|y-x|\le d_n\ell). \tag{2}
$$
$\mathcal G_n$ is the closed set of $n$-good points. The components $Q$ of $[0,1]\setminus\mathcal G_n$ are the **bad runs**. ($R$ always denotes the constant.)
For a density on $\mathbb R$ (Theorem 1), good means: $N\ge\log^4n$ and (2) for almost every $y\in\mathbb R$, with no condition on the distance from an end.
If $f'\ne0$ almost everywhere, almost every $x$ is $n$-good for all large $n$ (with $\beta=f'(x)$). So $|[0,1]\setminus\mathcal G_n|\to0$. The question is only how long the runs are.

**Size of a run.** An interval $J$ is *fine* if $nP(J)\le4$ or $n|J|\operatorname{osc}_J(f)^2\le P(J)/|J|$. Put
$$
\mu_n(Q)=\inf\Bigl(\sum_J\sqrt{P(J)}\Bigr)^2\quad\text{over finite partitions of the interval }Q\text{ into fine intervals.}
$$
A run that is $K$ local units long has $\mu_n(Q)\approx K\,P(Q)$.

**Theorem 2.** Let $f\in H^1[0,1]$, $f'\ne0$ almost everywhere, and
$$
\sum_{Q\text{ bad run}}\mu_n(Q)\longrightarrow0 . \tag{R}
$$
Then $\operatorname{Var}m^\pm\sim v\,n$ and $(m^\pm-\mathbb Em^\pm)/\sqrt n\Rightarrow N(0,v)$. Without (R), $\operatorname{Var}m\le C\,n\bigl(1+\sum_Q\mu_n(Q)\bigr)+C$ in the Poisson model, with absolute $C$.

*In terms of $f'$.* With $w=|Q|$ and $E_Q=\int_Qf'^2$,
$$
\mu_n(Q)\le C\bigl[P(Q)+F^{2/3}(n\,w^5E_Q)^{1/3}\bigr]. \tag{3}
$$

**Corollary 3 (no long runs).** (R) holds if $f'\ne0$ a.e. and every bad run has length at most $C_fn^{-1/3}$. *Nothing else about $f$ is used.*

*Remark (bounded variation).* Theorem 2 and Corollary 3 hold for every continuous density of bounded variation on $[0,1]$ with $f'\ne0$ a.e. Section 8 has the two lines.

(R) is an asymptotic condition. It says nothing at practical $n$: in the referee's computations, with much milder constants than those of the proof ($\eta=0.02$, $R=8$, $d_n=\log n$), $\sum\mu_n$ does not yet fall for $n\le10^{12}$.

**Corollary 4 (slope controlled by the distance to a porous set).** Let $Z\supset\{0,1\}$ be closed and *porous*: for some $\kappa>0$ every interval $I\subset[0,1]$ contains an interval of length $\kappa|I|$ without points of $Z$. Let $\delta(x)=\operatorname{dist}(x,Z)$ and $f$ **absolutely continuous** on $[0,1]$, $f\in C^1([0,1]\setminus Z)$, $f'\ne0$ off $Z$, with

* $|f'(y)-f'(x)|\le\omega\bigl(\tfrac{|y-x|}{\delta(x)}\bigr)|f'(x)|$ for $|y-x|<\delta(x)$, where $\omega(0+)=0$,
* $|f'(x)|\le A|f'(y)|$ whenever $\delta(x)\le2\delta(y)$.

Then Theorem C holds: $\operatorname{Var}m\sim vn$, with the normal limit. $f$ may have zeros.

(Absolute continuity must be assumed: $x+\mathfrak c(x)$ with the Cantor function $\mathfrak c$ satisfies everything else and is not in $H^1$. The remark above covers it.)

*Examples.* $f(x)=f(0)+\int_0^xf'$ with $|f'|\asymp\delta^a$, $a\ge0$, smooth on that scale, **with an arbitrary sign on each gap of $Z$**. $Z$ may be finite (zeros of $f'$ of power type) or the ternary Cantor set. For the Cantor set [V, condition (C)] fails, as $\sum\sqrt{|G_i|}=\infty$.

**Corollary 5 (Hölder slope).** Let $f'\in C^{b}[0,1]$, $0<b\le1$, and $|\{|f'|\le s\}|=O(s^a)$ as $s\to0$ with $a>\frac1{2b}$. Then Theorem C holds.

Monotonicity is not needed, and $f'$ may change sign infinitely often.

| Class of $f\in H^1[0,1]$, $f'\ne0$ a.e. | $\liminf\operatorname{Var}m/n\ge v$ | $\operatorname{Var}m\sim vn$, CLT |
|---|---|---|
| all | proved | **open** |
| (R), Corollaries 3 to 5 | proved | proved |
| $W^{1,\infty}$, $C^1$, $C^\infty$, or monotone, nothing else | proved | **open** (section 9) |

**If $f'=0$ on a set $Z_0$ of positive measure.** Theorem 1 gives $v\,(1-P(Z_0))$. On flat *intervals* [V] adds the Rayleigh part. If $Z_0$ contains no interval, the contribution of $Z_0$ is open.

## 2. Conventions

$W=N-nF$ in formulas for paths ($F$ there the distribution function). For densities on $\mathbb R$ (Theorem 1) $f$ need not be in $L^2$: then drop $n^2\int f^2$, as in [V, section 2]. All comparisons below use differences of costs, which need only $f\in L^1$, and (2) is required for almost every $y$. The rest is as in [V, section 2]: cost of a bin, limiting minimizers, tie rule, bins charged to their first observation. $C,c$ are absolute unless indexed. *Local units at a good point*: length $\ell$, height $\sqrt N$ for $W$, cost $nf(x)$. $\varepsilon=N^{-1/2}$. In these units $nf$, minus a constant, is $\varphi(t)=\pm t+e(t)$ with
$$
|e(t)|\le\eta\max(1,|t|),\qquad|t|\le d_n. \tag{4}
$$
Since $|\beta|\ell=f(x)/\sqrt N$ and $N\ge\log^4n$, $\frac12f(x)\le f\le2f(x)$ at distance up to $d_n\ell$, for $n\ge n_0$.

**Envelope.** [V, Lemma 1] holds with $\operatorname{osc}_J(f)$ in place of $\operatorname{Var}_J(f)$. Its proof ([H, section 1], "One interval with small variation") uses the variation twice: for $a/2\le f\le2a$, and for the bias $\le|J|V^2$ of one chord. Both hold with the oscillation. So for a partition of an interval $S$ into fine intervals, in the Poisson model,
$$
\|\text{number of bins with first observation in }S\|_3\le C\Bigl(1+\sum_J\sqrt{nP(J)}\Bigr),\quad\text{hence}\quad\|m_S\|_3^2\le C\bigl(1+n\mu_n(S)\bigr). \tag{5}
$$
(The $J$ with $nP(J)\le4$ hold together a Poisson number $N'$ of observations with mean $\Lambda\le2\sum\sqrt{nP(J)}$, and $\|N'\|_3\le C(1+\Lambda)$.)
Also $\mu_n(S')\le C\mu_n(S)$ for $S'\subset S$: if $J$ is fine with $nP(J)>4$, then $f$ varies on it by at most a factor 3, and $J\cap S'$ is a union of a bounded number of fine intervals. And $\mu_n(S\cup S')\le2\mu_n(S)+2\mu_n(S')$.
At a good point intervals of length $c\ell$ within distance $C_R\ell$ are fine, by (4), so
$$
\|m_J\|_q\le C_q\sqrt N\quad\text{for }J\text{ of length }O(\ell)\text{ within distance }C_R\ell\text{ of }x . \tag{6}
$$

**Proof of (3).** The subdivision in [H, section 1] ends with fine intervals and $\sum\sqrt{nP(J)}\le C[\sqrt{nq}+n^{2/3}(wqV)^{1/3}]$, $q=P(Q)$, $V=\int_Q|f'|$. Use $q\le Fw$, $V\le(wE_Q)^{1/2}$. $\square$

## 3. The forced knot at a good point

**Lemma 1.** [V, Lemma 3] remains true, with its shape property and constants $s=\frac14,M,C_1,R,\rho,\gamma$, if the slope of $\varphi$ is not between 1 and 2 but $\varphi(t)=\pm t+e(t)$ with $\sup_{[-R,R]}|e|\le\eta'$, for some absolute $\eta'>0$ chosen after $\rho,\gamma$.

*Proof.* The sign of $\varphi$ does not affect costs. Let $b_0(B)=h^3/12$ be the bias for $e=0$. For disjoint bins in $[-R,R]$, $(\sum b)^{1/2}$ and $(\sum b_0)^{1/2}$ are the $L^2$ distances of $\varphi$ and $\pm t$ from the step functions on these bins, so they differ by at most $\eta'\sqrt{2R}$. Both sums are at most $C_R$. **Hence the total bias of any chain changes by at most $C_R\eta'$, whatever its number of bins.**
[V, (3)] holds for $b_0$. In the proof of [V, Lemma 3], Case 1, Case 2 and step (i) are comparisons with error terms $C(\rho+\gamma)$. Add $C_R\eta'$ to these, and to $\sigma$ in step (i).

* The errors proportional to $a_*$ in step (i) come from moving the end of a bin near $0$ by $a_*$, inside $[0,1+\rho]$. They are at most $a_*\sup(\varphi-\bar\varphi)^2\le16a_*$ again. So $C_1$ need not depend on $R$.
* Extra bias of a bin that crosses $1+\rho$: superadditivity holds for $b_0$, with error $C_R\eta'$, contained in $\sigma$.
* The estimate for a ring knot concerns noise only.

Step (ii) is the only one without a fixed margin. There bins $[t,b']$ with $0\le t\le a_*$, $b'\le2$ are extended to $[0,b']$. Keeping the old height, the bias rises by at most $t\sup_{[0,2]}|\varphi-\bar\varphi|^2\le(2+2\eta')^2a_*\le16a_*$, the bound used there. $\square$

**Decoupling event $S_x$.** Let $x$ be good and $J_x=[x-(R+2)\ell,x+(R+2)\ell]$ its block. $S_x$: an observation $\tau$ within $\ell/8$ of $x$ has the shape property, $|W|\le B_0$ in $J_x$ (from $\tau$), and outward from the ends of $J_x$ the increments are at most $B_1+s'$ at distance $s'$, up to distance $d_n$ or to an end of $[0,1]$. (For $f$ on $\mathbb R$ there are no ends.)

**Lemma 2.** There is an event $\Xi$ with $\Pr(\Xi)\le Cn^{-9}$ in both models such that off $\Xi$, for all good $x$ with $S_x$, every limiting minimizer has the knot $(\tau,W(\tau-))$. The same holds for the problem on an interval that contains $J_x$, with forced knots at its ends.

*Proof.* Let $\Xi$ be the failure of [V, (5)]: $W(I)^2\le C(nP(I)\log n+\log^2n)$ for all intervals $I$. By Lemma 1 (with $\eta'=\eta(R+1)$) it suffices to find knots in $[2,R]$ and $[-R,-2]$, measured from $\tau$. Let a bin contain $[2,R]$.

* *Length at most $d_n/2$.* All its points are within $d_n$ of $x$. Cut at the midpoint of $[2,R]$, at distances $A_1,A_2\ge\frac{R-2}2$ from the ends. In the bin $|e|\le C\eta(A_1+A_2)$, since $|t|\le3(A_1+A_2)$. So the means of $\varphi$ on the two parts differ by at least $\frac12(1-C\eta)(A_1+A_2)$, and the distribution function is off its chord by at least $\frac12(1-C\eta)A_1A_2$. The path is off its chord by at most $2B_0+B_1+2\min(A_1,A_2)$. For large $R$ and small $\eta$ this is less than half the former, and the cut gains by the split identity.
* *Longer.* The bin contains an interval $D$ of length $d_n/8$ within $d_n$ of $x$. On $D$, $\varphi$ is affine up to $\eta d_n$, and $f$ is between $\frac12f(x)$ and $2f(x)$. The proof of [V, Lemma 5] applies word for word. The outer quarters and the midpoint of $D$ are inserted. The means over the two middle parts differ by at least $\frac{d_n}{32}-2\eta d_n\ge\frac{d_n}{64}$. So the saving is at least $cd_n^3$ units and the noise $C\log n$. The three cases for the outer parts need only $nP(\text{outer part})\ge\log n$ and assume nothing on $f$ outside $D$. If the bin is unbounded, its height is $0$ and the same proof covers it, as in [V, Lemma 5]. $\square$

*Order of the constants:* $s,M$; $C_1$; $B_1$; $R$; $B_0$; $\rho,\gamma$; $\eta$; $p$ (Lemma 4); $D_0$; $n_0$. **$B_1$ is fixed here once and for all**, so large that guards with slope $\frac1{16}$, that is increments at most $B_1+\frac{s'}{16}$, hold with probability near one. This serves slope 1 as well. It depends only on the bounds $\frac12,2$ for the relative rate, so there is no circle. $D_0$ is also chosen for slope $\frac1{16}$. All constants are absolute.

**Lemma 3 (neighbouring good points).** Let $x,x'$ be good with $(\beta,\ell)$, $(\beta',\ell')$ and $|\beta'|\ge|\beta|$, $|x-x'|=\varrho\ell\le\frac12d_n\ell$. Then $|\beta'|\le(3+3\eta\varrho)|\beta|$. So $\ell'\ge c(1+\varrho)^{-2/3}\ell$, and $k$ disjoint blocks of good points that meet $[x-\varrho\ell,x+\varrho\ell]$ need $\varrho\ge ck^{3/5}-C$.

*Proof.* $f(x')/f(x)=1+o(1)$, so $\ell'\le1.1\,\ell$. Let $s=\min(d_n\ell',\ell)\ge\ell'/1.1$. By (2) at $x'$, $|f(x'+s)-f(x'-s)|\ge(2-2.2\eta)|\beta'|s$. By (2) at $x$ it is at most $2|\beta|s+2\eta|\beta|(\varrho+1)\ell$.
If $s=\ell$ this is the claim. If $s=d_n\ell'<\ell$, use $\ell/\ell'\le1.1(|\beta'|/|\beta|)^{2/3}$ and $\varrho+1\le d_n$: the ratio $\varkappa=|\beta'|/|\beta|$ satisfies $1.9\varkappa\le2+2.2\eta\varkappa^{2/3}$, so $\varkappa\le2$. The second statement follows from (1), the third by adding lengths (blocks with $|\beta'|<|\beta|$ have $\ell'\ge0.9\,\ell$). $\square$
(Near an end of $[0,1]$ use $x'$ and the available one-sided increment. The constants change, nothing else.)

**Lemma 4 (runs without decoupling).** Poisson model. $\Pr(S_x)\ge p>0$ for $n\ge n_0$, $p$ absolute. Among $u$ consecutive members of a family of disjoint good blocks, the probability that none has $S_x$ is at most $Ce^{-cu^{1/4}}$. The same holds for the property "$S_x$ for the data and for the data with one other independent piece resampled".

*Proof.* The first part is [V, Lemma 4] for the shape and [V, Lemma 6] for the constants. The guards are independent of the shape and hold with probability near 1 by the choice of $B_1$, even with slope $\frac1{16}$. So the whole lemma holds with slope $\frac1{16}$ in place of 1. Truncate each guard at the $\lceil\sqrt u\,\rceil$-th neighbouring block on either side. By Lemma 3 this block is at distance at least $cu^{0.3}$ units, or beyond $\frac12d_n$. A violation further out has probability at most $Ce^{-cu^{0.3}}$. (At distance beyond $\frac12d_n$ it has probability at most $n^{-60}$ for $D_0$ large. For $u\ge\log^4n$ this has to be added to the bound of the lemma. It is harmless in all uses below, where counts are at most $N$, and is not written.)
Take $c\sqrt u$ blocks, $3\sqrt u$ apart, more than $\sqrt u$ away from the ends of the row and from the resampled piece. Their truncated events depend on disjoint data. $\square$

## 4. Windows

In this section $f$ is any density on $\mathbb R$ with $P(\mathcal D)>0$. $\mathcal D$ is measurable: on $\mathcal D$ the numbers $f(x)$ and $f'(x)$ are limits of local averages of $f$, and essential suprema over $y$ are measurable in $x$ by Fubini's theorem. By Egorov's and Lusin's theorems and inner regularity, for each $\epsilon>0$ there is a compact $G\subset\mathcal D$ with $P(G)>P(\mathcal D)-\epsilon$, on which $f\ge f_0>0$ and $g_0\le|f'|\le1/g_0$, on which $f$ and $f'$ (the numbers in (0)) are continuous, and with
$$
\operatorname*{ess\,sup}_{x\in G,\,0<|y-x|\le h}\frac{|f(y)-f(x)-f'(x)(y-x)|}{|y-x|}=:e(h)\to0 \tag{7}
$$
(supremum over $x$, essential supremum over $y$). In particular $f$ is bounded above and below near $G$. For $f$ on $[0,1]$ take $G\subset(0,1)$.

Fix $L$, a large multiple of $2(R+3)$. Let $h_n\to0$ with $h_nn^{1/3}\to\infty$. Divide a bounded interval that contains $G$ into intervals of length $h_n$. By uniform continuity on $G$, $f|_G$ and $f'|_G$ vary on each of them by a factor $1+o(1)$, uniformly. Divide each of them that meets $G$ into cells of length $L\ell_c$, with $\ell_c$ from (1) for one point of $G$ in it. Incomplete cells at the ends are left out. They have total length $O_{G,L}(n^{-1/3}/h_n)=o(1)$. *Windows* $I_a$ are the cells that meet $G$ and satisfy $|I_a\setminus G|\le\vartheta_n|I_a|$. Almost every point of $G$ is a density point, so for suitable $\vartheta_n\to0$, $P(G\setminus\bigcup I_a)\to0$. **So a window has length $L(1+o(1))$ in the units of each of its points in $G$.** Let $N_a$ be $N$ from (1) at a point $x_a\in G\cap I_a$. Then $N_a\asymp_Gn^{2/3}$ and
$$
\sum_aN_aL=(1+o(1))\,nP\bigl(\textstyle\bigcup I_a\bigr). \tag{8}
$$

**Every point $y\in I_a$ is $n$-good with slope $f'(x_a)$, for $n\ge n_0(G,L)$.** Here the number $f(x_a)+f'(x_a)(y-x_a)$ is used for $f(y)$ in (1) and (2), since $f$ need not have a value at $y\notin\mathcal D$. By (7) the left side of (2) at $y$ is at most $e((d_n+L)\ell)\,(|z-y|+CL\ell)$ for the point $z$. So $I_a$ is a union of $L/(2(R+3))$ good blocks.

Let $\hat m_a$ be the count for the problem on $I_a$ alone, with forced knots at its ends (left counts), and $\nu_a=N(I_a)$.

**Lemma 5 (window limit).** For fixed $L$, as $n\to\infty$, uniformly over the windows and over $|\nu-nP(I_a)|\le B\sqrt{N_a}$ (any fixed $B$):
$$
\frac{\mathbb E[\hat m_a\mid\nu_a=\nu]}{\sqrt{N_a}}\to a_L,\qquad\frac{\operatorname{Var}(\hat m_a\mid\nu_a=\nu)}{N_a}\to v_L,\qquad\frac{v_L}L\to v\ (L\to\infty),
$$
and $\|\hat m_a\|_q\le C_{q,L}\sqrt{N_a}$, also given $\nu_a=\nu$ in this range (with $C$ depending on $B$). $a_L,v_L$ are the mean and variance of the window local time $\mu^L$ of [D, section 8]. They depend on $L$ only.

*Proof.* *Without conditioning* this is the window limit of [D, section 8] at the places $x_a$. Two points differ, since $f$ is only close to affine.

1. *Costs.* By (7) $\varphi$ is $\pm t+o(1)$ uniformly on the window. So the bias of every chain is that of the linear density up to $o(1)$, as in Lemma 1. In "Compactness", $u_n'=c-\varphi$ inside bins tends to $c\mp t$. "$K$ is null", "Optimality" and "Uniqueness" are unchanged.
2. *Counts.* Upper bound: $\hat m\le S+2$, where $S$ counts observations with $-\varepsilon\le X_-\le0$, for every $f$ [L, Q2]. Lower bound: by [L, (6.1)] a bin **that meets $G$** has at most one robust crossing, or large height. As in [L, section 6] $\hat m\ge S-S^\beta-S_{I_a\setminus G}-(\text{large heights})-2$. Here $\varepsilon S_{I_a\setminus G}\to0$ in $L^1$, uniformly, because $|I_a\setminus G|/|I_a|\le\vartheta_n$ and the estimate for exceptional sets is uniform over deterministic sets of given measure ([H, (2)], [L, Proposition 9]). The other terms are as in [D].

*Given $\nu_a=\nu$* the data in $I_a$ are $\nu$ independent points with density $f/P(I_a)$. $W$ is a rescaled empirical process plus a linear drift bounded in local units, and converges to a Brownian bridge plus a drift.
The error variables in the proof (tubes, oscillation, non-robust jumps, exceptional set, envelopes) are sums of nonnegative terms, each depending on one half of $I_a$. Given $\nu$ the law of the data in one half has density at most $C_{B,L}$ with respect to the Poisson model. So all bounds persist.
By [D, (5)], which holds for every bias term, the minimizer does not depend on the drift. So the limit is the functional $\mu^L$ of the bridge. In the unconditioned limit $\mu^L$ is a function of the bridge too, hence independent of the increment. So the conditional limit law is that of $\mu^L$, for each $\nu$. Moments converge by the envelope.

*$v_L/L\to v$.* $\|\mu^L[0,L]-\mu[0,L]\|_2\le C$ by decoupling near the two ends (Lemma 6(a) below for a linear density, in the limit $n\to\infty$), and $\operatorname{Var}\mu[0,L]/L\to v$ by [D, (3)]. $\square$

## 5. Efron–Stein

**Pieces.** Outside the windows, in each component $U$ of $[0,1]\setminus\bigcup I_a$, choose disjoint good blocks from left to right. The next centre is the leftmost good point (with some admissible $\beta$) whose block lies in $U$ to the right of the last block. This exists because the set of admissible pairs $(x,\beta)$ is compact for fixed $n$. The process stops, since $nP(J_x)\ge N\ge\log^4n$. The *pieces* are the blocks in the windows, these *outer* blocks, and the *gaps* between them. Between two gaps there is at least one block.

**Gaps.** Let $\Gamma$ be a gap in $U$ and $x'\in\Gamma$ good, with $(\beta',\ell')$. It was not chosen, so its block meets the element before $\Gamma$ (a block $J_x$ or a window), or it leaves $U$ on the right. $U$ cannot be left at $0$ or $1$, as blocks of good points lie in $[0,1]$. So there is a window at that end. The *neighbours* of $\Gamma$ are the elements before and after it.

* *The block of $x'$ meets the element before $\Gamma$.* Let $x$ be the centre of $J_x$, or the nearest point of the window, with $\ell$. Then $|x-x'|\le(R+2)(\ell+\ell')$. Lemma 3, applied from the point with the smaller slope, gives $\ell'\le C_R\ell$, so $x'$ is within $C_R\ell$ of $x$.
* *The block of $x'$ leaves $U$ on the right.* If the element after $\Gamma$ is the window, argue as before. If it is a chosen block $J_{x''}\subset U$, the block of $x'$ passes over it, and $|x''-x'|\le(R+2)\ell'$. Again by Lemma 3, $\ell''\ge c_R\ell'$. So $x'$ is within $C_R\ell''$ of $x''$.

So $\Gamma$ consists of at most two *zones* of length $C_R\ell$ next to good points, and a middle part without good points, which lies in one bad run $Q(\Gamma)$. Two gaps are separated by a good point, so $Q(\Gamma)\ne Q(\Gamma')$. By (5), (6), with $N_j$ belonging to the neighbouring blocks,
$$
M_\Gamma^2:=\|m_\Gamma\|_3^2\le C\Bigl(1+\sum_{j\sim\Gamma}N_j+n\,\mu_n(Q(\Gamma))\Bigr). \tag{9}
$$
For blocks put $M_j^2=\|m_j\|_3^2\le CN_j$. There are at most $n/\log^4n$ blocks and so at most $Cn/\log^4n$ gaps.

Let $T=m-\sum_a\hat m_a$.

**Lemma 6.** Poisson model.

(a) For a block $j$ in $I_a$ let $\hat m_j$ be its count in the window problem, and $h_j$ the number of blocks between $j$ and the nearer end of $I_a$. Then $\Pr(m_j\neq\hat m_j)\le Ce^{-ch_j^{1/4}}$ up to $\Pr(\Xi)$.

(b) $\displaystyle\operatorname{Var}m\le C\sum_jM_j^2+C$ (sum over all pieces), and
$$
\operatorname{Var}T\le C\,n\Bigl[P\bigl([0,1]\setminus\textstyle\bigcup I_a\bigr)+\frac1L+\sum_{Q}\mu_n(Q)+o(1)\Bigr].
$$

*Proof.* (a) If there is a decoupling block strictly between $j$ and each end of $I_a$, both problems have common knots there and agree between them. A block that decouples the full problem decouples the window problem, as cutting only removes guard conditions. Use Lemma 4.

(b) The data in different pieces are independent. Resample piece $i$, superscript $(i)$. Off $\Xi\cup\Xi^{(i)}$ the counts $m_j$ and $m_j^{(i)}$ agree unless no block strictly between $i$ and $j$ decouples for both data sets. This has probability at most $Ce^{-c|i-j|^{1/4}}$, where $|i-j|$ is the number of blocks strictly between. Hölder with exponents 6 and 3 gives
$$
\|m-m^{(i)}\|_2\le C\sum_je^{-c'|i-j|^{1/4}}M_j+\text{error},
$$
and the errors contribute $O(1)$ to the sum of squares, since $m\le N$ and there are at most $Cn$ pieces. Square, use Cauchy–Schwarz and sum over $i$: $\sum_ie^{-c'|i-j|^{1/4}}\le C$, whatever the sizes of the pieces. This is the first claim.

For $T$, write $T=\sum_{j\text{ outside}}m_j+\sum_{j\text{ in windows}}(m_j-\hat m_j)$. A term of the second sum changes only if (i) $m_j\ne\hat m_j$ for one of the two data sets, and (ii) $m_j$ or $\hat m_j$ changes, so no block between $i$ and $j$ decouples for both. Each data set alone has the law of the sample. So by (a) the event (i) has probability at most $2Ce^{-ch_j^{1/4}}$, wherever $i$ is. The probability is at most $C\min(e^{-ch_j^{1/4}},e^{-c|i-j|^{1/4}})$. So
$$
\|T-T^{(i)}\|_2\le C\sum_je^{-c'|i-j|^{1/4}}\kappa_j,\qquad\kappa_j=\begin{cases}M_j&\text{outside},\\\sqrt{N_j}\,e^{-c'h_j^{1/4}}&\text{in a window.}\end{cases}
$$
As before $\operatorname{Var}T\le C\sum\kappa_j^2+C$. In one window $\sum\kappa_j^2\le CN_a$, and $\sum_aN_a\le Cn/L$ by (8). The outer blocks give $CnP([0,1]\setminus\bigcup I_a)$. For the gaps use (9). Neighbouring blocks are outer blocks or belong to windows, and are counted at most twice. The number of gaps is $o(n)$. $\square$

*For $\operatorname{Var}m\le Cn(1+\sum\mu_n(Q))+C$ in Theorem 2* use no windows, only outer blocks and gaps.

## 6. Proof of Theorem 2

By (R) and $f'\ne0$ a.e., given $\epsilon$ choose $G$, then $L$, such that $\limsup_n\operatorname{Var}T/n\le\epsilon$ in the Poisson model, and $\lim_nP(\bigcup I_a)\ge1-\epsilon$. Let $S=\sum_a\hat m_a$, so $m=S+T$.

**$T$ for fixed $n$.** Let $x_0\in G$ be a density point of $G$ with $0<P[0,x_0]<1$. Let $T^\ell$ and $T^r$ be defined like $T$ for the problems on $[0,x_0]$ and $[x_0,1]$, with a forced knot at $x_0$ (pieces cut at $x_0$, windows cut by $x_0$ omitted). Lemma 6 holds for both, with the same proof. Each uses data of probability at most $1-c(x_0)$, so given $N=n$ their data have density at most $C(x_0)$, and
$$
\mathbb E\bigl[(T^\ell-\mathbb ET^\ell)^2\mid N=n\bigr]\le C(x_0)\operatorname{Var}T^\ell,\qquad\text{also for }T^r .
$$
*$T-T^\ell-T^r$ is negligible.* Let $\ell_0$ be the local unit at $x_0$. Every point of $G$ within $\ell_0\log^6n$ of $x_0$ is good, and these are almost all points there. The gaps contain good points only next to blocks. So on each side there are at least $c\log^6n$ blocks within this distance. By Lemma 4, off an event of probability $Cn^{-9}$ one block on each side decouples the full and the cut problem. Then $T-T^\ell-T^r$ is bounded by the counts within $\ell_0\log^6n$ of $x_0$ and one window count.
By (7) the oscillation there is $O(\ell_0\log^6n)$, so this region is a union of $O(\log^Cn)$ fine intervals with $nP(J)\le Cn^{2/3}$, and the counts have $L^3$ norm $O(n^{1/3}\log^Cn)$ (also given $N=n$, with another constant). On the exceptional event, of probability $O(n^{-8})$ given $N=n$, all counts are at most $n$.
Hence $\limsup_n\frac1n\mathbb E[(T-b_n)^2\mid N=n]\le C(x_0)\epsilon$ with $b_n=\mathbb ET^\ell+\mathbb ET^r$. $x_0$ is fixed, and $G$ can be increased, keeping the point $x_0$ a density point, before $\epsilon\to0$.

**$S$, both models.** Let $\mathcal K$ contain all counts $\nu_a$ (and $N$). Given $\mathcal K$ the $\hat m_a$ are independent, with the laws of Lemma 5, **the same in both models**.

* *Conditional variance.* By Lemma 5, $\sum_a|\operatorname{Var}(\hat m_a\mid\nu_a)-v_LN_a|$ is $o(n)$ plus the contribution of $|\nu_a-nP(I_a)|>B\sqrt{N_a}$. The latter has mean at most $C_L\sum_aN_a\Pr(\cdot)^{1/2}\le C_Ln\,e^{-cB^2/L}$, in both models (one window has small probability, so conditioning on $N=n$ changes the law of its data by a factor $1+o(1)$, up to an event of probability $e^{-n^c}$). So $\operatorname{Var}(S\mid\mathcal K)/n\to\frac{v_L}L\lim P(\bigcup I_a)$ in $L^1$.
* *Conditional mean.* Let $g_a(\nu_a)=\mathbb E[\hat m_a\mid\nu_a]$. By Lemma 5 $\operatorname{Var}g_a(\nu_a)=o(N_a)$ uniformly in the Poisson model. So $\operatorname{Var}\sum g_a(\nu_a)=o(n)$. For fixed $n$ split the windows into two groups, each with data of probability at most $1-c$. Conditioning costs a constant factor for each. So $\mathbb E(S\mid\mathcal K)=\sum_a\mathbb E\hat m_a+o_{L^2}(\sqrt n)$, with Poisson means on the right.
* *Normal limit.* $\sum_a\mathbb E\bigl|\hat m_a-g_a\bigr|^3\le C_L\,n^{1/3}\cdot n=o(n^{3/2})$. By Lyapunov's theorem, given $\mathcal K$, and the first point, $(S-\sum\mathbb E\hat m_a)/\sqrt n\Rightarrow N\bigl(0,\frac{v_L}L\lim P(\bigcup I_a)\bigr)$, with convergence of second moments.

**End.** $m=S+T$. Let $n\to\infty$, then $L\to\infty$ and $G\uparrow$, $\epsilon\to0$. $T$ contributes $O(\sqrt{\epsilon n})$ in $L^2$ around a constant, and $\frac{v_L}LP(\bigcup I_a)\to v$. So $\operatorname{Var}m/n\to v$ and $(m-\mathbb Em)/\sqrt n\Rightarrow N(0,v)$ in both models. $\blacksquare$

## 7. Proof of Theorem 1

$f$ is any density on $\mathbb R$. Now nothing is known about $T$. Condition on everything outside the middle parts of the windows.

**What is used of $f$.** Let $G$ and the windows be those of section 4. $P(\mathcal D)=0$ is trivial.

* *Near $G$ only:* (7), for almost every $y$. This suffices, as $f$ enters only under integrals. Within $d_n\ell$ of $G$, $f$ is close to affine and bounded above and below. Lemma 1, the shape, the guards and Lemma 4 for blocks in one window, the envelope (6), Lemma 5 and Lemma 6(a) use nothing else. Lemma 5 concerns a problem that lives on the window. The variation of $f$ does not occur in it.
* *Everywhere:* $f\in L^1$, for three facts. (a) The class of [V, section 2] (knots in $[-\infty,\infty]$, unbounded bins of height 0, possibly occupied) is compact along bounded loss, limiting minimizers exist and their extreme counts are $m^\pm$. Only continuity of the distribution function is needed. (b) Bernstein's inequality for all intervals, $\Pr(\Xi)\le Cn^{-9}$. (c) Lemma 2. A bin that contains $[2,R]$ and is longer than $d_n/2$, possibly unbounded, contains the interval $D$ within $d_n\ell$ of $x$. The change of cost on each part is given exactly by [V, (6)], which needs only $f\in L^1$, for example if the bin reaches into a pole where $f\notin L^2$. The three cases for the outer parts use only their means.
* Lemma 3, (3), $\mu_n$ and section 5 outside the windows are **not** used. The proof of Lemma 4 quotes Lemma 3, but here only for blocks of one window. Their lengths agree up to $1+o(1)$, so the $\lceil\sqrt u\,\rceil$-th neighbour is at distance at least $c\sqrt u$ units without Lemma 3.

**Set-up.** Let $L'=\lceil L^{3/4}\rceil$, rounded to whole blocks. The *core* $K_a$ is $I_a$ without end zones of length $L'\ell_c$. $L_1=L-2L'$. ($\ell_c$ is the unit of the window.) Let $\hat m_a$ now be the count of the problem on $K_a$ with forced ends, $\nu_a=N(K_a)$. Lemma 5 holds with $L_1$.

* $C_a$: $\operatorname{osc}_{K_a}W\le\frac{L'}{16}\sqrt{N_a}$. $\Pr(C_a^c)\le Ce^{-c\sqrt L}$.
* $\Omega_a$: in the middle half of each end zone of $I_a$ there is a block with $S_x$ and stronger guards: outward increments at most $B_1+\frac{s'}2$ at distance $s'$, **where increments over cores with $C_b$ are omitted, and increments over $K_a$ too, whether or not $C_a$ holds.**

*(i) On $\Omega_a\cap C_a$ both blocks satisfy $S_x$ itself.* Within distance $d_n\ell$ the units of all windows agree up to $1+o(1)$, by uniform continuity of $f|_G$ and $f'|_G$. A core is met only at distance $s'\ge L'/5$. So the omitted increments up to distance $s'$ are at most $(\frac{1.1s'}{L}+1)\frac{L'}{16}\le\frac{s'}2$.
*(ii) $\Pr(\Omega_a^c)\le Ce^{-cL'^{1/4}}$ for $n\ge n_0$.* Let $C_a$ hold, and let a block in each middle half have the shape and the actual guards with slope $\frac1{16}$ and the same $B_1$. The increments left out in $\Omega_a$ are at most $\frac{5s'}{16}+o_L(1)s'$, by the same count. So the guards in $\Omega_a$ hold, since $\frac1{16}+\frac5{16}<\frac12$. By Lemma 4 with slope $\frac1{16}$ and by the bound for $C_a^c$ this fails with probability at most $Ce^{-cL'^{1/4}}+Ce^{-c\sqrt L}$. $\Omega_a$ itself does not depend on the data in $K_a$.

A window is *kept* if $\Omega_a\cap C_a$ holds. Let $\tau_a^1,\tau_a^2$ be the forced observations (the first admissible blocks in a fixed order). They are functions of the data outside $K_a$. Let $X_a$ be the count of the problem between $\tau_a^1$ and $\tau_a^2$ with forced left counts there.

**Conditioning.** Let $\mathcal G'$ contain the data outside all cores, all $\nu_b$, all indicators of $C_b$, and the full data in the cores that are not kept. Which these are is determined by the rest. Given $\mathcal G'$ the data in the kept cores are independent, and in $K_a$ they are $\nu_a$ independent points conditioned on $C_a$. **This is the same in both models**, since $\mathcal G'$ determines $N$.
Let $\tilde m=\sum_{a\text{ kept}}X_a+(\text{count of the problem outside the intervals }[\tau_a^1,\tau_a^2])$. The last term is $\mathcal G'$-measurable. By (i) and Lemma 2, $m=\tilde m$ off $\Xi$. Both are at most $CN$, whatever $f$ is, so $\|m-\tilde m\|_2=O(1)$ in both models, and
$$
\operatorname{Var}\tilde m\ge\mathbb E\sum_a\mathbf 1_{\Omega_a\cap C_a}V_a,\qquad V_a=\operatorname{Var}(X_a\mid\mathcal G'). \tag{10}
$$

**One window, Poisson model.** Let $\mathcal G_a$ be generated by the data outside $K_a$ and $\nu_a$. Let $X,X'$ be conditionally independent copies of $X_a$ given $\mathcal G_a$, with $C,C'$. On $\Omega_a$
$$
\Pr(C_a\mid\mathcal G_a)\,V_a=\frac{\mathbb E[(X-X')^2\mathbf 1_{C\cap C'}\mid\mathcal G_a]}{2\Pr(C_a\mid\mathcal G_a)}\ge\operatorname{Var}(X_a\mid\mathcal G_a)-\tfrac12\mathbb E\bigl[(X-X')^2\mathbf 1_{(C\cap C')^c}\mid\mathcal G_a\bigr].
$$
The last term has mean at most $C\|X_a\mathbf1_{\Omega_a}\|_4^2\Pr(C_a^c)^{1/2}\le CL^2N_ae^{-c\sqrt L}$.

*$X_a$ against $\hat m_a$.* Let $\Delta_a=X_a-\hat m_a$ on $\Omega_a$. Fix the data outside $K_a$ and apply Efron–Stein to the blocks of $K_a$ (Poisson model). $\Delta_a$ is the sum of the counts $m_j$ outside $K_a$ and of $m_j-\hat m_j$ in $K_a$. If block $i$, at depth $h_i$ in $K_a$, is resampled, a term outside $K_a$ changes only if no block between it and $i$ decouples, and there are at least $h_i$ of these. For terms inside, argue as in Lemma 6. So $\mathbb E(\Delta_a-\Delta_a^{(i)})^2\mathbf 1_{\Omega_a}\le CN_ae^{-ch_i^{1/4}}$, and $\mathbb E[\mathbf1_{\Omega_a}\operatorname{Var}(\Delta_a\mid\text{data outside }K_a)]\le CN_a$. Conditioning on $\nu_a$ in addition can only lower the mean conditional variance.

$\Omega_a$ is independent of the data in $K_a$. By the triangle inequality in $L^2$ and Lemma 5
$$
\bigl(\mathbb E\,\mathbf 1_{\Omega_a}\operatorname{Var}(X_a\mid\mathcal G_a)\bigr)^{1/2}\ge\bigl(\Pr(\Omega_a)(v_{L_1}-o(1))N_a\bigr)^{1/2}-C\sqrt{N_a}.
$$
Together: $\mathbb E\,\mathbf 1_{\Omega_a\cap C_a}V_a\ge(1-\epsilon_L-o(1))\,v\,LN_a$ with $\epsilon_L\to0$. Sum with (8) and (10), let $n\to\infty$, $L\to\infty$, $G\uparrow$. This is Theorem 1 in the Poisson model.

**Fixed $n$.** $\mathbf 1_{\Omega_a\cap C_a}V_a$ is a function of the data in an interval $\Lambda_a$ of length $O_G(n^{-1/3}\log n)$ around $I_a$. Given $N=n$ the law of these data has density $\Pr(N(\Lambda_a^c)=n-k)/\Pr(N=n)$, $k=N(\Lambda_a)$. It tends to 1 uniformly for $|k-nP(\Lambda_a)|\le n^{0.45}$. The rest has probability $e^{-n^c}$. So the expectation in (10) given $N=n$ is at least $(1-o(1))$ times that in the Poisson model. $\blacksquare$

## 8. Proofs of the corollaries

In each case $f'\ne0$ a.e. and only (R) must be shown. By (3), and since $\sum P(Q)\to0$, it suffices that
$$
\sum_Q(n\,w_Q^5E_Q)^{1/3}\to0. \tag{11}
$$

**Corollary 3.** By Hölder's inequality the sum in (11) is at most
$$
n^{1/3}\Bigl(\sum_Qw_Q^{5/2}\Bigr)^{2/3}\Bigl(\sum_QE_Q\Bigr)^{1/3}\le n^{1/3}\max_Qw_Q\,\Bigl(\sum_Qw_Q\Bigr)^{2/3}\Bigl(\int_{[0,1]\setminus\mathcal G_n}f'^2\Bigr)^{1/3}.
$$
The first two factors are bounded, the last two tend to zero. $\square$

*Remark (continuous $f$ of bounded variation).* Sections 2 to 6 use $H^1$ only through continuity (for $\mathcal G_n$), (7), and (3). $f$ is differentiable almost everywhere, so (7) holds, and almost every $x$ is $n$-good for large $n$. In place of (3), with $V_Q$ the variation of $f$ on $Q$ ([H, (1)], for bounded variation see [H, section 4]),
$$
\mu_n(Q)\le C\bigl[P(Q)+F^{2/3}n^{1/3}w_Q^{4/3}V_Q^{2/3}\bigr],\qquad
n^{1/3}\sum_Qw_Q^{4/3}V_Q^{2/3}\le n^{1/3}\max_Qw_Q\Bigl(\sum_Qw_Q\Bigr)^{1/3}\Bigl(\sum_QV_Q\Bigr)^{2/3}\to0
$$
if the runs have length $O(n^{-1/3})$. *Example* $x+\mathfrak c(x)$: by the computation for Corollary 4 the runs have length at most $C(\log^4n/n)^{1/3}$, and $\sum w_Q$ is a negative power of $n$. So (R) holds.

**Corollary 4.** $f'$ is bounded: use the second condition with a $y$ of maximal $\delta$. $f$ is absolutely continuous, so $f\in H^1$. $|Z|=0$ by porosity.

*Good points.* Let $\Lambda=\log^4n$. If $n\delta(x)^3f'(x)^2\ge\Lambda$, $x$ is good for $n\ge n_0$, with $\beta=f'(x)$. Choose $c_\eta$ with $\omega(c_\eta)\le\min(\eta,\frac12)$. Then $\ell^3=\frac{f(x)}{nf'(x)^2}\le\frac{F\delta(x)^3}\Lambda$, so $d_n\ell\le c_\eta\delta(x)$, which gives (2) and the distance from $0,1$. $f'$ has one sign and size at least $\frac12|f'(x)|$ within $c_\eta\delta(x)$, and $f\ge0$ there, so $f(x)\ge\frac{c_\eta}2\delta(x)|f'(x)|$. Hence
$$
N^{3/2}=\frac{nf(x)^2}{|f'(x)|}\ge c\,n\delta(x)^2|f'(x)|\ge c\,(n\,\delta(x)\Lambda)^{1/2}\ge c\,n^{1/3},
$$
as $\delta(x)^3\ge\Lambda/(nC_f)$.

*Runs.* Let $Q$ be a run of length $w$. By porosity $\sup_Q\delta\ge\kappa w/2$. Take $x_1\in Q$ with $\delta(x_1)\ge\frac12\sup_Q\delta$. It is bad, so $f'(x_1)^2\le\Lambda/(n\delta(x_1)^3)\le C\Lambda/(nw^3)$. By the second condition $|f'|\le A|f'(x_1)|$ on $Q$. So $E_Q\le C\Lambda/(nw^2)$, and $(nw^5E_Q)^{1/3}\le C\Lambda^{1/3}w$. The sum in (11) is at most $C\Lambda^{1/3}|[0,1]\setminus\mathcal G_n|$.
The second condition gives $|f'(x)|\ge c\,\delta(x)^{a}$, $a=\log_2A$. So bad points have $\delta(x)\le(C\Lambda/n)^{1/(3+2a)}$. For a porous set $|\{\delta<r\}|\le Cr^{c}$ with $c>0$. So (11) holds with a power of $n$ to spare. $\square$

**Corollary 5.** Let $g=|f'(x)|$, $g_n=C_fn^{-b/(3+2b)}\log n$, and let $s$ be the distance of $x$ from $\{0,1\}$. If $g\ge g_n$, then $(d_n\ell)^b\le(d_n^3F/(ng^2))^{b/3}\le c\eta g$ for $C_f$ large, and this gives (2). With $r=\min(s,(cg)^{1/b})$, $f$ has slope at least $g/2$ in absolute value within $r$ of $x$ and $f\ge0$, so $f(x)\ge\frac12gr$. So
$N^{3/2}=nf(x)^2/g\ge\frac14ngr^2$. If $r=(cg)^{1/b}$ this is a positive power of $n$, because $g_n^{1+2/b}\ge n^{-(2+b)/(3+2b)}$ and $\frac{2+b}{3+2b}<1$. So a bad $x$ with $g\ge g_n$ has $s\le C\log^3n\,(ng_n)^{-1/2}$ or $s<(R+2)\ell\le Cn^{-1/3}g_n^{-2/3}$. Both are $\le w_n:=n^{-1/5}\log^Cn$.
Thus outside two end intervals of length $w_n$ all bad points have $|f'|<g_n$. An end interval may contain many runs. For their parts in it $\sum w^{5/3}E^{1/3}\le(\sum w^{5/2})^{2/3}(\sum E)^{1/3}\le w_n^{5/3}(\int_{\rm end}f'^2)^{1/3}$, so they contribute at most $C(nw_n^6)^{1/3}\to0$ to (11). For the rest of a run, $E\le wg_n^2$ and
$$
\sum(nw^5E)^{1/3}\le n^{1/3}g_n^{2/3}\sum w^2\le n^{1/3}g_n^{2/3}|\{|f'|<g_n\}|^2\le C\,n^{1/3}g_n^{2/3+2a}.
$$
The exponent of $n$ is $\frac13-\frac{b}{3+2b}\bigl(\frac23+2a\bigr)=\frac{1-2ab}{3+2b}<0$. Use $\mu_n(S\cup S')\le2\mu_n(S)+2\mu_n(S')$. $\square$

## 9. The obstacle

**What is missing.** A bound for one long bad run, for example
$$
\operatorname{Var}(\text{count in }Q)\le C\,nP(Q)+o(n)\quad\text{with decay of the influence of far data across }Q .
$$
Section 5 treats a whole run as **one** piece and pays $n\mu_n(Q)\approx nKP(Q)$ for $K$ local units. This is lossless for $K=O(1)$ and useless if $K\cdot P(Q)\not\to0$.

**Example not covered.** Let $I_k=[2^{-k},2^{1-k}]$, $k\ge2$, with periods $p_k$, amplitudes $a_k$ and sample sizes $n_k$ linked by
$$
p_k=2^{-k}(n_ka_k^2)^{-1/3}\qquad\text{(up to a factor close to 1, so that $n_k$ and the number of periods are integers).}
$$

* *Lipschitz:* $a_k=c\le\frac12$, $f'=\pm c$ on $I_k$ with alternating sign and period $p_k$, a whole number of periods, and $f'=c$ on $[\frac12,1]$. Here $n_k\to\infty$ very fast is chosen, and $p_k$ follows. $|f'|=c$ almost everywhere.
* *$C^\infty$:* choose $p_k\to0$ very fast **first**, then $a_k=p_k^k$, and $n_k$ follows. $f'=a_k\chi_k(x)\sin(2\pi x/p_k)$ on $I_k$. $\chi_k$ is a smooth cutoff, positive inside $I_k$, equal to 1 on its middle half, flat at the ends, with $j$-th derivative at most $C_j2^{jk}$. The $j$-th derivative of $f'$ on $I_k$ is $O_j(p_k^{k-j})\to0$. On $[\frac12,1]$ let $f'$ be smooth, small and positive, and flat at $\frac12$. (For fixed amplitudes and $p_k=2^{-k}n_k^{-1/3}$ smoothness would fail.)

In both cases $f'\ne0$ a.e., $\frac12\le f\le2$, and $f$ is within $Ca_kp_k$ of a constant on $I_k$. *For $n=n_k$, $k$ large, no point $x$ of the middle half $I_k'$ of $I_k$ is good.* Suppose $x$ is good with $(\beta,\ell)$. By (1), $|\beta|\ell=(f(x)/(n\ell))^{1/2}$.

1. *$\ell\ge p_k$.* Otherwise (2) at distance $\ell$, inside $I_k$, gives $|\beta|\le2a_k$, so $\ell\ge c(na_k^2)^{-1/3}=c2^kp_k>p_k$ for large $k$.
2. *$|\beta|\ell\ge c_1a_kp_k$ and $\ell\le C8^kp_k$.* On one side of $x$, within distance $p_k$ and inside $I_k'$, there are two places where the values of $f$ differ by at least $4c_1a_kp_k$. They are at most $p_k$ apart. By (2) and $p_k\le\ell$ they differ by at most $|\beta|p_k+2\eta|\beta|\ell\le2|\beta|\ell$. The second bound follows from $\ell=f(x)/(n\beta^2\ell^2)$ and $n_k=8^{-k}p_k^{-3}a_k^{-2}$.
3. So $d_n\ell\le\frac14|I_k|$ (for $p_k$ small, or $n_k$ large), and (2) at distance $d_n\ell$ may be used inside $I_k$: $(1-\eta)|\beta|d_n\ell\le Ca_kp_k$. This contradicts step 2 for large $n$.

So $I_k'$ lies in one run. It has $\frac12 4^{-k}/p_k$ units of length $(n_ka_k^2)^{-1/3}$. A fine interval in it has length at most $C8^kp_k$, since $n|J|^2(ca_kp_k)^2\le2|J|$ if $|J|\ge p_k$. Hence
$$
\sum_Q\mu_{n_k}(Q)\ge c\,\mu_{n_k}(I_k')\ge c\,\frac{P(I_k')^2}{\max_JP(J)}\ge\frac{c\,32^{-k}}{p_k}\longrightarrow\infty,
$$
and (R) fails. **Smoothness alone does not help**, and neither does equi-integrability of $f'^2$, which only gives short runs little weight (Corollary 3). Theorem 1 applies to both densities.

*Why section 3 fails there (heuristic).* Let the period be $p\ll1$ local units. A split at one place saves a bias of about $p^3$, not 1. So no event of probability bounded below forces one fixed knot. On the zero set of $W-u$ over a length $D$ about $\sqrt{D/p}$ periods are visited, and each visit saves about $p^3$. This is one unit of noise when $D\approx p^{-5}$. So decoupling should occur, but at scale $p^{-5}$, and by the joint effect of many small gains. Below that scale the run behaves like a flat piece.

**Monotone $f$** has the other known difficulty: steps between long plateaus, [variance-tails.md](variance-tails.md), section 7. For $f\in H^1$ the plateaus may be longer than any fixed number of local units at a sequence of $n$, on sets of measure tending to zero. A knot at the step is then chosen by the slope between far knots. I do not know a local event that forces it exactly. So "finitely many turning points" is not enough for the present proof.

**No counterexample found.** In both models the count in a run should have variance $O(nP(Q))$: in stretches shorter than the correlation length it is a local time with standard deviation of order $\sqrt{nP}$, and longer stretches decouple. Since $P(Q)\to0$ this would not be seen in the limit. I expect the target to be true.

*Simulation.* $f=1+$ triangular wave of slope $\pm1.5$, $n=300$, 1200 samples each, with a copy of the solver of [countlaw.cpp](../sim/countlaw/countlaw.cpp) (heuristic optimizer, not certified).

| Length of a monotone piece, local units | 8.8 | 4.4 | 2.2 | 1.1 | 0.55 | 0.27 | 0.14 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Mean | 40.2 | 39.3 | 36.3 | 29.6 | 25.6 | 23.0 | 22.5 |
| $\operatorname{Var}m/n$ (SE about 0.02) | 0.363 | 0.427 | 0.465 | 0.605 | 0.537 | 0.446 | 0.429 |

The ratio stays bounded. It is **not** close to $v$ when $f'$ oscillates on the local scale. So for densities that change with $n$ the constant $v$ is false, and a proof must use that the bad runs have small total probability. The wave has only 9 local units in all, so this says nothing about the scale $p^{-5}$.

## 10. Quoted, checked, open

| Quoted | From | Status there |
|---|---|---|
| Forced knot (Lemma 3), shape probability (4), no long bins (5), guards (6), envelope (1) | [V], sections 2 to 4 | refereed |
| Window limit, drift invariance (5), definition and positivity of $v$ | [D], sections 2, 6, 8 | refereed |
| Crossings in bins that meet $G$, exceptional sets | [L], sections 3, 6, 8, and [H], section 2 | refereed |
| Subdivision, envelope for one interval | [H], section 1 | refereed |

[variance-tails.md](variance-tails.md) is mentioned in section 9 only. No proof here uses it.

*Lemma 1 numerically.* Exact shortest paths over about 650 candidate knots with the shape property, $R=8$, errors $e$ of three kinds (sine, random switching, a jump against the slope at $0$), 100 cases per row. For $C_1=30$ and $300$ $T$ was forced in all cases with $\sup|e|=0,\,0.01,\,0.05$, and failed in about a third with $\sup|e|=0.3$.

**Heuristic:** section 9 except the example. **Open:** the target for all $f\in H^1[0,1]$, also for $W^{1,\infty}$, $C^1$, $C^\infty$ or monotone $f$ with $f'\ne0$ a.e., and the upper bound $\operatorname{Var}m\le Cn$ in these classes.

## 11. Changes after the referee report

Numbers of issues are those of [variance-h1-referee.md](../reviews/variance-h1-referee.md). I checked each repair and agree with all ten issues.

| Section | Change | Issue |
|---|---|---|
| 1, 7 | **Theorem 1 now for every density on $\mathbb R$** (before: $H^1[0,1]$ and a remark). New: the set $\mathcal D$, "Which class", and "What is used of $f$" at the start of section 7 | 8 |
| 1 | $c_f$ and $n\ge n_0(f)$ in the bound $\operatorname{Var}m\ge c_fn$ | 7 |
| 1 | Class that can be checked at sight, stated after Theorem 1. (R) called asymptotic | |
| 1, 8 | Corollary 4: $f$ absolutely continuous | 1 |
| 1, 8 | New remark: Theorem 2 and Corollary 3 for continuous $f$ of bounded variation | 1, optional part |
| 2, 3 | Conventions for $f\notin L^2$ and "almost every $y$". Unbounded bins in Lemma 2 | 8 |
| 3, 7 | Order of the constants. $B_1$, $D_0$ fixed once, for guards of slope $\frac1{16}$. (ii) in section 7 rewritten | 3 |
| 4 | $G\subset\mathcal D$ constructed for a density on $\mathbb R$. Intervals of length $h_n\to0$, $h_nn^{1/3}\to\infty$, so the units in a window agree up to $1+o(1)$ | 2, 8 |
| 5 | "Gaps": all cases of a rejected good point | 4 |
| 5 | Lemma 6(b), item (i) for $T$ simplified | 9 |
| 8 | Corollary 5: many runs in an end interval | 10 |
| 9 | Example rewritten for the Lipschitz and the $C^\infty$ version together: $k\ge2$, period chosen before the amplitude, complete proof that the middle half of $I_k$ is bad, for all slopes $\beta$. My order of steps differs from the referee's: $\ell<p_k$ is excluded first, inside $I_k$. In the $C^\infty$ version the slope outside $I_k$ may be larger than $a_k$, so the global Lipschitz bound is not available there | 5, 6 |

**After the second reading** (wording only, no statement changed; I checked and agree with all four points):

| Section | Change | Point |
|---|---|---|
| 4 | Number used for $f(y)$ at window points outside $\mathcal D$ | S1 |
| 1 | "Good" on $\mathbb R$. Theorem 1 for partitions of $[0,1]$ and of $\mathbb R$ | S2 |
| 7 | Lemma 4 without Lemma 3 inside one window | S3 |
| 9, 1 | Step 2: both values on one side of $x$. Constants in the referee's computations | S4 |

## 12. Theorem 1 in Lean

**Lean**, [`variance_lower_all`](../lean/VarLower/Final.lean): there is a $v>0$ that is the variance in the normal limit of all tame densities, and for *every* density $f$ on the line
$$
\liminf_{n\to\infty}\frac{\operatorname{Var}m^\pm}n\ \ge\ v\,P(U_f),\qquad U_f=\{x:\ f\text{ is }C^1\text{ near }x,\ f'(x)\ne0\}.
$$
The bins partition a closed interval outside of which $f=0$, and $n$ is fixed. If $f$ is $C^1$ near almost every point with $f'\ne0$, then $P(U_f)=P\{f'\ne0\}$ ([`variance_lower`](../lean/VarLower/Final.lean)). [`ramp_example`](../lean/VarLower/Example.lean) checks this for $\frac12+x$, and [`wavy_variance`](../lean/VarLower/Example.lean) for a density that is not tame. **Paper** only: points of $\mathcal D$ near which $f$ is not $C^1$, and the Poisson model.

**The proof in Lean** does not use sections 3 to 7. It has no forced knots, no Efron–Stein inequality and no conditioning on the events $C_a$. Let $W_1,\dots,W_M$ be disjoint intervals of fixed length in $U_f$, and $Y_j$ the count of the problem on $W_j$.

1. Let $X'$ be the sample $X$ with fresh observations in the windows, given the numbers there. Then $m(X)-m(X')=\sum_j(Y_j(X)-Y_j(X'))+o_P(\sqrt n)$. For one window see [`twin_likely`](../lean/VarLower/Window.lean). On each side of the window there is a cut $\tau$, the same one for both samples. A best histogram of a typical sample can be changed within distance $n^{-5/24}$ of $\tau$ into a best histogram with the knot $\tau$ ([`with_cut`](../lean/VarLower/CutIn.lean)). This changes the number of bins by $o(\sqrt n)$ ([`few_near`](../lean/VarLower/Few.lean)). So it does not matter that other best histograms may miss $\tau$. For several, change one window after the other.
2. By Cauchy–Schwarz $|\mathbb Ee^{itm/\sqrt n}|^2\le|\mathbb Ee^{it(m(X)-m(X'))/\sqrt n}|$ ([`square_le`](../lean/VarLower/Resample.lean)).
3. In the limit each $Y_j$ is normal and independent of the data outside $W_j$, also of the number of observations in $W_j$. So the right side of step 2 tends to $\exp(-v\,t^2\sum_jP(W_j))$ ([`wave_square`](../lean/VarLower/Bound.lean)).
4. $1-\frac{t^2}2\operatorname{Var}(m/\sqrt n)\le|\mathbb Ee^{itm/\sqrt n}|$. Divide by $t^2$ and let $t\to0$ ([`var_windows`](../lean/VarLower/Main.lean)). Then let the windows fill $U_f$.

**How to go on to all of $H^1[0,1]$.** Step 3 needs the normal limit of $Y_j$ on windows of fixed length, which Lean has for $C^1$ windows only ([`WindowNormal`](../lean/TameBins/NormalInterface.lean)). For a rough $f$ use cells of length $\lambda n^{-1/3}$ around points where (7) holds, with buffers of length of order $\sqrt\lambda\,n^{-1/3}$ between them. These steps are done, in local units with $T=n^{1/3}$:

* *A forced knot.* **Lean**, [`forced_knot_near`](../lean/VarRough/BentForce.lean). Let $\varphi$ be continuous and within $\eta\le\frac18$ of a line of slope $\kappa$ on $[-R,R]$, with $2\le|\kappa|\le\Lambda-\frac14$. If the path has the shape of the forced knot, then every cheapest chain from $[-R,-2]$ to $[2,R]$ has the knot $(0,0)$. The proof differs from that of Lemma 1. It compares biases only for bins of length at least $\frac12$.
* *No long bins.* **Lean**, [`Ready.no_long_near`](../lean/VarRough/NearLong.lean). Let $f$ be continuous and in $H^1[0,1]$, with $|f(z)-f(y)-\kappa(z-y)|\le\eta(|z-y|+\frac1T)$ for $y$ in a block and $|z-y|\le h$. Nothing is asked of $f$ beyond the distance $h$. If the noise of the sample satisfies the guards of the block, then no bin of a best partition contains $[p-\frac mT,p+\frac mT]$ for a $p$ in the block. Here $m$ depends on $\kappa$ and on the height of the guards, $16\eta\le|\kappa|$, and $T$ is large. A long bin gains order $T^3$ from a split, against noise of order $T^2$, so a fixed $h$ is enough in place of $d_n\ell$.
* *Both together.* **Lean**, [`Ready.splits_near`](../lean/VarRough/NearCut.lean). A block with the shape and the guards has a cut at the marked observation.

* *The probability of a cut.* **Lean**, [`cut_near_point`](../lean/VarRough/CutPoint.lean). Let $f$ be continuous and in $H^1[0,1]$, with $f(x)>0$ and a derivative $a\ne0$ at $x$. This holds at almost every point where $f$ is not flat. There are $b,C,c>0$ such that for every $k$ and all $n\ge n_0(k)$: in the Poisson model a row of $k$ blocks of $b$ to $2b$ units around $x$ has no cut with probability at most $Ce^{-c\sqrt k}$. For one block the constants depend only on bounds for $f$ and for the slope on the block, not on $f$ itself ([`near_cutter`](../lean/VarRough/CutProb.lean)). The shape of the path comes from `shape_prob_unif`, for a law that agrees with $P$ on the block and is uniform elsewhere ([`exists_patch`](../lean/VarRough/BlockLaw.lean)). In a row up to one block in twelve may be bad ([`mostly_run`](../lean/VarRough/SparseRun.lean)).

* *The limit of the count on one cell.* **Lean**, [`rough_cell`](../lean/VarRough/RoughCell.lean) and [`exists_cell_variance`](../lean/VarRough/RoughVar.lean). Let $f$ be continuous and in $H^1[0,1]$, with $f(x)>0$ and derivative $a\ne0$ at $x$, and let $x$ be a Lebesgue point of $f'$. Almost every $x$ with $f(x)>0$ and $f'(x)\ne0$ is allowed. Take cells of length $\lambda n^{-1/3}$ within $O(n^{-1/3})$ of $x$. Write $N_x=nf(x)\ell_x$ and $\ell_x=(f(x)/(na^2))^{1/3}$ for the mass and the length of a unit, and $L=\lambda n^{-1/3}/\ell_x$. In the Poisson model the count $Y$ of the problem on the cell, divided by $\sqrt{N_x}$, and the scaled number of observations in the cell have jointly the same limit law as for a $C^1$ density with $L$ units. Hence for every $\varepsilon>0$ and all large $n$
$$
\operatorname{Var}Y\ \ge\ (V(L)-\varepsilon)N_x .
$$
Here $V$ is the limit for $C^1$ densities, the same for all $f$ and $x$, and $V(L)/L\to\sigma^2>0$ as $L\to\infty$. The Lean statement does not say that $\sigma^2$ is the $v$ of the tame densities. That follows from the proof of `count_clt_of`, which uses the same constant.

  *Idea.* Near $x$ the tangent of $f$ is a piece of a $C^1$ density $\varphi$ in other units ([`exists_model`](../lean/VarRough/RoughZoom.lean)). The sample from $f$ in the cell has almost the law of a sample from $\varphi$ ([`Model.law_close`](../lean/VarRough/RoughLaw.lean)). It remains to change the target from $f$ to $\varphi$ for the same sample ([`rough_stable`](../lean/VarRough/RoughNear.lean)). The best partitions for the two targets may differ, but both are nearly optimal for $\varphi$. So the tube mass of both lies between the same two slopes of the least cost in the tilt. The count is the number of up-crossings, which needs that the partition is optimal for its own target. This fails only in bins where $f'$ is far from $a$ in the mean, and these lie in a small set that does not depend on the sample.

Still to prove, for the sum over the cells:

Cells of length $\lambda n^{-1/3}$ lie between buffers. Given the numbers $\nu$ of observations in the cells and the data outside of them, the cells are independent. Let $Y_j$ be the count of the problem on cell $j$, let $X^j$ be the sample with cell $j$ drawn afresh given $\nu_j$, and let $R_j=m-Y_j$. The projections of $m$ on the single cells are orthogonal, and $Y_j$ depends on cell $j$ only. So
$$
\operatorname{Var}m\ \ge\ \sum_j\Bigl(\sqrt{\mathbb E\operatorname{Var}(Y_j\mid\nu_j)}-\sqrt{\tfrac12\mathbb E|R_j(X)-R_j(X^j)|^2}\Bigr)_+^2 .
$$
This replaces step 3 above. It is a plan, not a checked proof. What is missing in Lean:

1. *The projection bound* above, for $J$ cells with $J$ growing with $n$. This is short.
2. *The variance given the number of observations*: $\mathbb E\operatorname{Var}(Y_j\mid\nu_j)\ge(V(L)-\varepsilon)N_x$. `rough_cell` has the joint limit law of $Y_j$ and $\nu_j$, but a limit law does not control conditional variances. Apply the twin argument of [`Window.lean`](../lean/VarLower/Window.lean) to two samples of the cell with the same $\nu_j$.
3. *A bound for the remainder*: $\mathbb E|R_j(X)-R_j(X^j)|^2\le CN_x$, with $C$ independent of $\lambda$. This is the hard part. By `cut_near_point` the two samples have a common cut within $k$ blocks of each end of the cell, except with probability $Ce^{-c\sqrt k}$. Then $R_j$ changes only through bins near the ends. One needs a moment bound of order $\sqrt{N_x}$, times a power of $k$, for the number of occupied bins in $k$ blocks. Lean has it for Lipschitz $f$ only ([`envelope`](../lean/CountClt/Envelope.lean)). The number of observations there is of order $kN_x$, which is too large as a bound. As in step 1 above, one also needs that the extreme count $m^\pm$ may use the common cut.
4. *From cells to the integral.* Shift the grid of cells at random and use Fatou's lemma in $x$. So limits at almost every fixed $x$ are enough, and no bound has to be uniform in $x$. Then let $\lambda\to\infty$.
5. *Fixed $n$.* `cut_near_point` and `rough_cell` are for the Poisson model. For a fixed $n$ transfer events and means in one cell with [`window_tv`](../lean/CountClt/Transfer.lean).

Together these need well over 1500 lines.

No human has read this section.
