# The sparse law, a proof for Lean

By an AI agent. Refereed: [sections 1 to 3](../reviews/sparse-lean-referee-a.md) and [sections 1, 4, 5 and 6](../reviews/sparse-lean-referee-b.md). The small repairs are in this text. **The theorem is proved in Lean now**, along these lines: `sparse_law` in [SparseMain.lean](../lean/TameBins/SparseMain.lean). The text below was written before that. The statements of the parts are in [SparseInterface.lean](../lean/TameBins/SparseInterface.lean).

This is a proof of `SparseLaw` in [Goals.lean](../lean/TameBins/Goals.lean), with the definitions of [Defs.lean](../lean/TameBins/Defs.lean). It is shorter than sections 3, 5 and 7 of [contents-tame.md](contents-tame.md) = [CT], because the claim is only in probability. It does not use [variance-tails.md](variance-tails.md) = [T] or [unbounded-densities.md](unbounded-densities.md) = [U].

Section 1 has the statement, the idea and the constants. Sections 2 to 5 have the lemmas: S (setting), D (deterministic), P (probability), A (analysis). Section 6 puts them together. Section 7 has the table of lemmas, the tasks and the size. Section 8 has the numerical checks. Section 9 has the remarks on the outline and the older notes, and the doubtful steps.

**What is already in Lean and used as a black box** (all in `oracle/lean/TameBins`):

* `few_goal : FewGoal`, few bins on a monotone piece (`FewMain.lean`),
* `IsBin`, `Bins`, `Upto` with uniqueness, locality and existence (`GreedyPoints.lean`),
* `poissonSample_le` (`GreedySample.lean`) and `gapLaw_typical` (`GreedyWindow.lean`), which contain the law $q$ and the law of large numbers,
* `NearD`, `NearD.replace`, `MeetD.mono`, `MeetD.union`, `MeetD.sum`, `MeetD.tally`, `MeetD.union_null` (`CountInterface.lean`, `NearBasic.lean`),
* `ae_links` (`FiniteMain.lean`), from best contents to near fits, and `common_tol` (`FiniteSample.lean`),
* `cdf_uniform` (`NearGlobal.lean`), the uniform bound for the empirical distribution function.

## 1. Statement, idea, constants

Write $\gamma=\frac{\sqrt e}2$ and $q_k$ for `sparse k`. So $\sum_{k\ge1}q_k=1$ and $\sum_kkq_k=2e^{-1/2}=1/\gamma$.

> **Theorem.** Let $f$ satisfy `Shape` and `LogShape`, let $D$ be a closed interval that contains the support, and let `index f = 1`. For every $\epsilon_0>0$, with a probability that tends to one, `best f D X` is not empty and all its lists $c$ satisfy
> $$\Bigl|\frac{|c|}{n\,\mathrm{farMass}(n)}-\gamma\Bigr|\le\epsilon_0,\qquad\sum_{k\ge1}|\mathrm{share}_k(c)-q_k|\le\epsilon_0 .$$

**Idea.** Far out in the heaviest ends measure places by $V$, which is $n$ times the mass from the start of the region. The observations are then points of density one on $(0,Y)$, and the distance $t$ grows at least like $e^{V/\delta}$, with $\delta$ as small as we like. Two comparisons say everything about a best histogram there.

* **It does not end a bin late** (Lemma D2). If the count $c$ since a knot satisfies $1\le c\le2\times$ (length), up to a small margin, the bin must end soon.
* **It does not end a bin early** (Lemma D3). No bin has a count above $2\times$ (length) by more than a small margin.

So the bins follow the greedy rule: end the bin at the first place with $1\le c\le2\times$ (length). This is `IsBin`. It can only go wrong if some observation is almost exactly at a half integer distance from an earlier one. This gives an explicit bad event for pairs of observations.

A block of $V$-length $T$ is bad with small probability. All probabilities of bad events are computed directly for fixed $n$. Poisson samples enter only through `poissonSample_le`, in one line of Lemma P5.

**The constants.** Everything depends on one number $\epsilon\in(0,\frac1{50}]$, a small multiple of $\epsilon_0$. Choose in this order:

| Constant | Meaning | Choice |
|---|---|---|
| $B\in\mathbb N$, $B\ge1$ | slack of the left guard | $36(2/3)^{B/2}\le\epsilon^4/24$ |
| $G=B+3$ | length of a gap | |
| $M=\lceil e^G(3/2)^{B/2}\rceil$ | number of sites for a gap in a block | |
| $T\in\mathbb N$ | length of a block | $T\ge4GM$, $2e^{-T/4}\le\epsilon^4/24$ |
| $K\in\mathbb N$ | slack of the right guard | $9\cdot2^{-K}\le\epsilon^4/24$ |
| $\mu_0\in(0,\frac14]$ | separation from half integers | $27T^2\mu_0\le\epsilon^4/24$ |
| $K_1=K+4T$ | bound for counts in a window | |
| $\nu=\mu_0/(2K_1+6)$ | tolerance in place | |
| $\mu=\nu/(T+1)$ | margin in Lemma D2 | |
| $\delta\in(0,\frac12]$ | bound for $n\,t f$ | (1.1) and (1.2) below |

Put $\rho_\delta(u)=(e^{u/\delta}-1)^{-1}$. The conditions on $\delta$ are, for **all** $u\ge\nu$,
$$
(K_1+2u)^2\rho_\delta(u)^2+2\rho_\delta(u)\,(3u+K_1+1)\le\tfrac\mu2 ,\tag{1.1}
$$
$$
(K_1+2u)^2\rho_\delta(u)+2u^2\rho_\delta(u)\le\nu .\tag{1.2}
$$
Such a $\delta$ exists. Indeed $e^x-1\ge\frac{x^3}6$ for $x\ge0$, so $\rho_\delta(u)\le6\delta^3u^{-3}$. For $u\ge\nu$ we have $K_1+2u\le(\frac{K_1}\nu+2)u$ and $3u+K_1+1\le(3+\frac{K_1+1}\nu)u$. So each term is at most a constant (depending on $K_1,\nu$) times $\delta^3$ or $\delta^6$, uniformly in $u\ge\nu$.

After $\epsilon$ all of these are fixed. Then $n\to\infty$.

## 2. Setting

### Fits

A *fit* is a $B$ with `FitD D X B`: finitely many disjoint bins $[l,r)$ with ends in $D$ that cover the observations. It is *$\tau$-near* if `NearD D f X τ B`. A place $a$ is a *knot* of $B$ if no bin has it in its interior (`IsKnot`). So a place in a gap between bins is a knot too. I write $P$ for a fit, since $B$ is a constant here.

Let $N[a,b)$ be the number of observations in $[a,b)$. A bin with $c$ observations and $y=n\int_a^bf$ contributes `binValue` $=n^{-2}e$ with the *cost*
$$
e=\frac{c^2-2cy}{b-a}=\frac{c(c-2y)}{b-a}\ \ge\ -\frac{y^2}{b-a}.\tag{2.1}
$$
It is $0$ if $c=0$. By `NearD.replace`, if a part of a $\tau$-near fit between two knots is replaced by other bins which cover the same interval, then the sum of the costs decreases by at most $n^2\tau$. (`NearD.replace` wants the old bins to cover the interval too. Fill gaps with empty bins, which cost nothing.) *So a fit is not $\tau$-near if some replacement lowers the cost by more than $n^2\tau$.* All replacements below use knots between two old ones. These are in $D$, since $D$ is an interval.

**S1 (from best contents to fits).** This is `ae_links`: almost surely `best f D X` is not empty, and for $c\in$ `best f D X` and $\tau>0$ there is a $\tau$-near fit with $|c|$ occupied bins, of which $c.\mathrm{count}(k)$ have $k$ observations, for every $k\ge1$.

**S2 (reflection).** Let $\tilde f(x)=f(-x)$. Almost surely, for every $\tau>0$ and every $\tau$-near fit $P$ of $X$ for $(f,D)$ there is a $2\tau$-near fit $\tilde P$ of $-X$ for $(\tilde f,-D)$, such that the occupied bins of $P$ and $\tilde P$ contain the same sets of observations (by index).

**Lemma S2'.** *Let $C$ be a fit of $X$ with knots in $D$, let no observation be an end of $D$, and let $\kappa>0$. There is a fit $C'$ of $-X$ with knots in $-D$, and a bijection $e\mapsto e'$ from $C$ to $C'$, such that $X_i\in e$ if and only if $-X_i\in e'$, and the sum of `binValue` over $C'$, with $\tilde f$, is at most the sum over $C$ plus $\kappa$.*

*Proof.* Let $\mathcal K$ be the finite set of the knots of $C$. For $\eta>0$ put $\varphi(k)=-k+\eta$, and $\varphi(k)=\min(-k+\eta,-m)$ if $D$ has a least element $m$. Let $\eta$ be smaller than all differences of two knots and all positive numbers $k-X_i$.

* $\varphi(k)\in-D$. (If $D$ has no least element, it is unbounded below, since it is closed. Otherwise $-k\le\varphi(k)\le-m$.)
* $\varphi$ is strictly decreasing on $\mathcal K$: for $k<k'$ we have $\varphi(k')\le-k'+\eta<-k\le\varphi(k)$.
* $X_i\ge k$ if and only if $-X_i<\varphi(k)$. If $X_i\ge k$, then $-X_i<-k+\eta$, and $-X_i<-m$ since $X_i\in D$, $X_i\ne m$. If $X_i<k$, then $\varphi(k)\le-k+\eta<-X_i$.

Map $[l,r)$ to $[\varphi(r),\varphi(l))$. The observations stay the same. The lengths and the masses converge as $\eta\to0$. So the sum changes by at most $\kappa$ for small $\eta$. $\square$

*Proof of S2.* Let $\kappa=\frac\tau2$ and let $\tilde P$ be the image of $P$. Let $C$ be any fit of $-X$. Use S2' for $C$ too, which gives a fit $C'$ of $X$. With $L$ for the sums, $L(\tilde P)\le L(P)+\kappa\le L(C')+\tau+\kappa\le L(C)+2\tau$. Almost surely no observation is an end of $D$. $\square$

The last observation of a bin of $\tilde P$ is minus the **first** observation of the bin of $P$. The map $X\mapsto-X$ takes `samples f n` to `samples f̃ n` and is a measurable equivalence. So it keeps the outer measure of every set.

### Far frames

**Definition.** A *far frame* consists of a density $f$ with a domain $D$, $n\ge1$, $\delta\in(0,\frac12]$, a reference point $z$, and a region $R=(r_0,r_1)$ with $z\le r_0<r_1\le\infty$, such that $f$ is positive and continuous on $R$, and
$$
n\,(x-z)f(x)\le\delta\qquad\text{for }x\in R.
$$
Put $t(x)=x-z$, $V(x)=n\int_{r_0}^xf$ for **all** real $x$ (negative to the left of $r_0$), and $Y=\lim_{x\uparrow r_1}V(x)$. So $V$ is nondecreasing on the line and maps $R$ increasingly onto $(0,Y)$. And $R\subset D$, since $f>0$ on $R$. For a bin $[a,b)$, wherever it is, $y=V(b)-V(a)$. For $0<v<Y$ let $V^{-1}(v)$ be the point in $R$.

There are two cases: an end at $+\infty$, with $z=0<r_0$ and $r_1=\infty$, and the right side of a pole $z$, with $r_0=z$ and $r_1<\infty$. In both cases $t$ and $V$ grow to the right. So at a pole $V$ grows away from the pole. The other ends come from S2.

In the language of `GreedyWindow.lean`: $V=G-a$ with the time $G=n\cdot$`lawTime` and $a=n\Pr(X_1\le r_0)$.

**S3 (growth).** For $x<x'$ in $R$: $t(x')\ge t(x)\,e^{(V(x')-V(x))/\delta}$. For $x\in R$ and finite $x'\ge r_1$: $t(x')\ge t(x)\,e^{(Y-V(x))/\delta}$.

*Proof.* $V(x')-V(x)=\int_x^{x'}n\,t f\,\frac{ds}{t(s)}\le\delta\log\frac{t(x')}{t(x)}$. The second claim is a limit, since $t$ increases. $\square$

**This, and that $f$ is a density, is all that section 3 uses.** In particular $n\,tf$ need not be monotone.

### Greedy bins

Let $\Xi\subset(0,Y)$ be the finite set of the $V(X_i)$ with $X_i\in R$. I write $\#I$ for the number of points of $\Xi$ in $I$. So $\#(s,t]$ is `count Ξ s t`. A *greedy bin* from $s$ is `IsBin Ξ s t c`: $t$ is the first place with $1\le\#(s,t]\le2(t-s)$, and $c=\#(s,t]$. A *greedy point* is a $u$ with `Bins Ξ 0 l u` for some list $l$.

**S4.** Let `IsBin Ξ s t c`.

1. For $1\le k<c$: $\#(s,s+\frac k2]\ge k+1$.
2. $t=s+\frac c2$, or $c=1$ and $t$ is the first point of $\Xi$ after $s$, $t>s+\frac12$.
3. If $s'\ge s$ and $1\le\#(s,s']\le2(s'-s)$, then $t\le s'$.

*Proof.* 3 is the definition. 1. We have $s+\frac k2<s+\frac c2\le t$ (`half_le`). So $(s,s+\frac k2]$ is not allowed, and its count is $0$ or at least $k+1$. If it is $0$, then the first point $\xi$ after $s$ has $\xi-s>\frac12$. So $(s,\xi]$ is allowed with the count $1$, and $c=1$, a contradiction. 2. Let $t>s+\frac c2$. For $s+\frac c2<t'<t$ we have $\#(s,t']\le c<2(t'-s)$ and $(s,t']$ is not allowed. So $\#(s,t']=0$. So all $c$ points are at $t$, and $c=1$. $\square$

## 3. Deterministic lemmas

A far frame is fixed, and a sample for which the $V(X_i)$ with $X_i\in R$ are different. "Occupied" means that there is an observation in the bin. The constants are as in section 1.

### No bin from outside reaches deep into the region

Let $h=\frac{\epsilon Y}2$. Assume for a number $E>0$
$$
\bigl|N[a,b)-(V(b)-V(a))\bigr|\le E\quad\text{for all real }a<b,\tag{3.1}
$$
$$
E\le\frac h3,\qquad\frac{2n^2}{e^{h/\delta}-1}\le\frac{h^2}{16} .\tag{3.2}
$$

**Lemma D1.** Let $w=V^{-1}(h)$. Let a fit have a bin $[l,r)$ with $l<r_0$ and $V(r)\ge\epsilon Y$. Then it is not $\tau$-near for $\tau<\frac{h^2}{16n^2t(w)}$.

*Proof.* $l<r_0<w<r$. By S3 $t(r)\ge t(w)e^{h/\delta}$, also if $r\ge r_1$, since $Y-h\ge h$. Put a knot at $w$. The new right part $[w,r)$ costs at most $\frac{n^2}{t(r)-t(w)}$, and the old bin at least $-\frac{n^2}{t(r)-t(w)}$, as $r-l\ge r-w$. The difference is at most $\frac{h^2}{16t(w)}$, by (3.2).

*Case 1: $l\ge z-t(w)$.* The left part $[l,w)$ has $y=V(w)-V(l)\ge h$, and its count $c$ has $|c-y|\le E\le\frac y3$. So $c\ge\frac23y$, $2y-c\ge\frac23y$, and $c(c-2y)\le-\frac49y^2\le-\frac{h^2}4$. The length is at most $2t(w)$. So it costs at most $-\frac{h^2}{8t(w)}$.

*Case 2: $l<z-t(w)$.* Put a second knot at $z$. The part $[z,w)$ has $y\ge h$, since $z\le r_0$, and the length $t(w)$. As before it costs at most $-\frac{h^2}{4t(w)}$. For $[l,z)$ let $c_0,y_0$ be count and mass. If $c_0\le2y_0$ the cost is at most $0$. Otherwise $0<c_0-2y_0\le E-y_0$ and $c_0\le y_0+E$. So $c_0(c_0-2y_0)\le E^2-y_0^2\le\frac{h^2}9$, and the length is at least $t(w)$. The sum is at most $-\frac{h^2}{8t(w)}$.

In both cases the cost changes by at most $-\frac{h^2}{8t(w)}+\frac{h^2}{16t(w)}=-\frac{h^2}{16t(w)}$. $\square$

This lemma replaces [U, Lemma 4] for poles, and the fixed interval $K$ of [T].

### No late end

**Lemma D2.** Let $a\ge r_0$ be a knot of a fit $P$, $a\in D$, and $w\in R$, $w>a$. Put $A=V(w)-V(a)$, $c=N[a,w)$, and let
$$
c\ge1,\qquad c\le2A-\mu(1+A).
$$
Let $[l,r)$ be the first occupied bin of $P$ with $l\ge a$. Assume that $r>w$. Put
$$
c'=N[w,r),\quad y'=V(r)-V(w),\quad\rho=\frac{t(w)}{t(r)-t(w)} .
$$
If $c'^2\rho^2+2\rho\,(y'+c'+1)\le\frac\mu2$, then $P$ is not $\tau$-near for $\tau<\frac\mu{2n^2t(w)}$.

*Proof.* The first observation in $[a,\infty)$ is left of $w$ and lies in $[l,r)$. So $l<w$, and all bins of $P$ between $a$ and $l$ are empty. Replace the bins between $a$ and $r$ by $[a,w)$ and $[w,r)$. The cost changes by
$$
\frac{c(c-2A)}{t(w)-t(a)}+\Bigl[\frac{c'(c'-2y')}{\Delta'}-\frac{(c+c')(c+c'-2y'-2y_1)}{\Delta}\Bigr],
$$
$\Delta'=t(r)-t(w)$, $\Delta=t(r)-t(l)\ge\Delta'$, $y_1=V(w)-V(l)\in[0,A]$.

*First term.* $c-2A\le-\mu(1+A)$ and $0<t(w)-t(a)\le t(w)$, since $t(a)\ge0$. So it is at most $-\frac{c\mu(1+A)}{t(w)}$.

*Bracket.* $\frac1{\Delta'}-\frac1\Delta=\frac{t(w)-t(l)}{\Delta\Delta'}\le\frac{t(w)}{\Delta'^2}$. So the bracket is at most
$$
\frac{c'^2t(w)}{\Delta'^2}+\frac{c'(c'-2y')-(c+c')(c+c'-2y'-2y_1)}\Delta
\le\frac{c'^2\rho^2}{t(w)}+\frac{2cy'+2(c+c')A}{\Delta'} ,
$$
because the second numerator is $-c^2-2cc'+2cy'+2(c+c')y_1$. As $c\ge1$, $2cy'+2(c+c')A\le2c(1+A)(y'+c'+1)$. So the bracket is at most $\frac{c(1+A)}{t(w)}[c'^2\rho^2+2\rho(y'+c'+1)]\le\frac{c\mu(1+A)}{2t(w)}$.

The sum is at most $-\frac{c\mu(1+A)}{2t(w)}\le-\frac\mu{2t(w)}$. $\square$

$A$ may be large here. This is needed in Lemma D5, where the knot $a$ may be far to the left.

### No early end

**Lemma D3.** Let $[l,r)$ be an occupied bin of a fit $P$, $r_0\le l$, $r\in R$, with
$$
N[l,r)\ge2(V(r)-V(l))+2\nu .
$$
Let $[g,e)$ be the first occupied bin of $P$ with $g\ge r$ and $V(e)\ge V(r)+\nu$. Assume that it exists, and that $V(e)-V(g)\le\frac12$ or $t(g)\le\frac12t(e)$. Put $u=V(e)-V(r)$, $C=N[l,e)$, $\rho=\frac{t(r)}{t(e)-t(r)}$. If $C^2\rho+2u^2\rho\le\nu$, then $P$ is not $\tau$-near for $\tau<\frac\nu{n^2t(r)}$.

*Proof.* Replace the bins between $l$ and $e$ by the one bin $[l,e)$. It costs at most $\frac{C^2}{t(e)-t(l)}\le\frac{C^2}{t(e)-t(r)}=\frac{C^2\rho}{t(r)}$. The old bins between $l$ and $e$:

* $[l,r)$ costs at least $\frac{2\nu}{t(r)-t(l)}\ge\frac{2\nu}{t(r)}$.
* An occupied bin between $r$ and $g$ has $V$-length $y<\nu\le\frac12$ and $c\ge1\ge2y$. So its cost is not negative. Empty bins cost $0$.
* $[g,e)$: if $V(e)-V(g)\le\frac12$ the cost is not negative, for the same reason. Otherwise it is at least $-\frac{(V(e)-V(g))^2}{t(e)-t(g)}\ge-\frac{2u^2}{t(e)}\ge-\frac{2u^2\rho}{t(r)}$.

So the cost changes by at most $\frac1{t(r)}(C^2\rho+2u^2\rho-2\nu)\le-\frac\nu{t(r)}$. $\square$

### Good blocks

For $j\ge0$ let block $j$ be $[jT,(j+1)T)$.

**Definition.** Block $j$, with $b=jT$, is *good* if

* (G1) there is an $x=b+iG$, $0\le i<M$, with $\#(x,x+G)=0$ and $\#[a,x]\le\frac32(x-a)+B$ for all $a\in[0,x]$,
* (G2) $\#[b+\frac T4,b+\frac T2)\ge1$ and $\#[b+\frac T2,b+\frac{3T}4)\ge1$,
* (G3) $\#[b,b+u]\le K+2u$ for all $u\ge0$,
* (G4) $|\xi-\xi'-\frac k2|>\mu_0$ for all $\xi\ne\xi'$ in $\Xi\cap[b,b+2T]$ and all $k\in\mathbb Z$.

In a good block fix the first such $x=x_j$, and let $\tau_j$ be the first point of $\Xi$ after $x_j$. As $MG\le\frac T4$, (G2) gives $b\le x_j$ and $b+4\le x_j+G\le\tau_j<b+\frac T2$.

**Assumption (H).** (3.1) and (3.2) hold, and with $\rho=(e^{\epsilon Y/\delta}-1)^{-1}$
$$
n^2\rho^2+2\rho(2n+1)\le\tfrac\mu2,\qquad3n^2\rho\le\nu,\qquad e^{\epsilon Y/\delta}\ge2.\tag{3.3}
$$
$P$ is a $\tau_*$-near fit with
$$
\tau_*=\frac1{2n^2t^*}\min\Bigl(\frac{h^2}{16},\frac\mu2,\nu\Bigr),\qquad t^*=t\bigl(V^{-1}((1-\tfrac\epsilon2)Y)\bigr).
$$

**Lemma D4 (both rules in a window).** Assume (H). Let (G3) hold at $b=jT$, and let $b+2T\le(1-\epsilon)Y$.

1. Let $a\ge r_0$ be a knot of $P$ in $D$, and let $V(w)\in[b,b+2T]$, $w>a$, $1\le N[a,w)\le2A-\mu(1+A)$ with $A=V(w)-V(a)$. Then the first occupied bin $[l,r)$ of $P$ with $l\ge a$ has $V(r)<V(w)+\nu$.
2. Let $b>0$, and let $[l,r)$ be an occupied bin of $P$ with $V(l)\ge b$, $l\ge r_0$. Let there be a $\xi\in\Xi$ with $V(r)+\nu\le\xi\le b+2T$. Then $N[l,r)<2(V(r)-V(l))+2\nu$.

*Proof.* 1. Suppose $V(r)\ge V(w)+\nu$, and use Lemma D2.

* If $r<r_1$, put $u=V(r)-V(w)\ge\nu$. By S3 $\rho\le\rho_\delta(u)$. By (G3) $c'\le K+2(2T+u)=K_1+2u$. So (1.1) is the condition of Lemma D2.
* If $r\ge r_1$, then $t(r)\ge t(w)e^{\epsilon Y/\delta}$, and $c',y'\le n$. So (3.3) is the condition.

2. Suppose not, and use Lemma D3. The observation at $\xi$ lies in an occupied bin whose right end is above $\xi\ge V(r)+\nu$. So $[g,e)$ exists and $V(g)\le\xi\le b+2T$. In particular $g\in R$.

* If $e<r_1$ and $V(e)-V(g)>\frac12$, then $t(e)\ge e^{1/(2\delta)}t(g)\ge2t(g)$. Moreover $\rho\le\rho_\delta(u)$ and $C\le K+2(2T+u)=K_1+2u$. Use (1.2).
* If $e\ge r_1$, then $t(e)\ge e^{\epsilon Y/\delta}t(g)\ge2t(g)$, and $C,u\le n$. Use (3.3). $\square$

### Common knots

Say that $P$ is *aligned* at $s\in(0,Y)$ with error $\theta$, if $P$ has a knot $a\in R\cap D$ with $|V(a)-s|\le\theta$, and the observations of $R$ left of $a$ are exactly those with $V(X_i)\le s$.

**Lemma D5.** Let block $j$ be good.

1. Assume (H), $jT\ge\epsilon Y$ and $(j+2)T\le(1-\epsilon)Y$. Then $P$ is aligned at $\tau_j$ with error $2\nu$.
2. $\tau_j$ is a greedy point.

*Proof.* Write $x=x_j$, $\tau=\tau_j$, $p=V^{-1}(x)$. Points of $\Xi\cap[b,b+2T]$ have distances above $\mu_0>2\nu$.

*1.* If a bin of $P$ has $p$ in its interior, let $a$ be its left end. Otherwise let $a=p$. So $a$ is a knot. In the first case $a\ge r_0$ by Lemma D1, since $x\ge\epsilon Y$. In both cases $a\in D$, as an end of a bin or since $R\subset D$. Let $V(w)=x+B$. Then $c:=N[a,w)=\#[V(a),x]\le\frac32(x-V(a))+B$.

*If $c\ge1$:* with $A=x-V(a)+B$ and $\mu\le\frac14$
$$
2A-\mu(1+A)\ge\tfrac74A-\tfrac14\ge\tfrac32(x-V(a))+\tfrac74B-\tfrac14\ge c .
$$
(If $a=r_0$, an observation exactly at $r_0$ is in $[a,w)$ and not in $\Xi$, so $c$ can be larger by one. Then $V(a)=0$, and $x\ge jT\ge\epsilon Y>0$ gives $x\ge T\ge16$. So $2A-\mu(1+A)\ge\frac74(x+B)-\frac14\ge\frac32x+B+1\ge c$.) By Lemma D4(1) the first occupied bin $[l,a')$ with $l\ge a$ has $V(a')<x+B+\nu$. An observation in $[a,w)$ is in $[a,p]$. The bin that contains it starts at $a$, in both cases. So this is the first occupied bin, and $a'>p$. So $V(a')$ is in the gap.

*If $c=0$* put $a'=a$.

In both cases $a'$ is a knot, $V(a')\le x+B+\nu$, and no observation lies in $[a',V^{-1}(\tau))$. Let $V(w')=\tau+\nu$. Then $N[a',w')=1$ and $A'=V(w')-V(a')\ge\tau-x-B\ge G-B=3$. So $2A'-\mu(1+A')\ge\frac74A'-\frac14\ge1$. By Lemma D4(1) the first occupied bin after $a'$ ends at $r$ with $V(r)<\tau+2\nu$. It contains the observation at $\tau$ and no later one. So $\tau<V(r)$, and $P$ is aligned at $\tau$ with the knot $r$.

*2.* The set $\Xi$ is finite and every greedy bin has a point. So there is a last greedy point $s\le x$. Let $s'$ be the end of its greedy bin, so $s'>x$. (It exists by `exists_isBin`, because of $\tau$.) If $\#(s,x]=0$, then $\tau$ is the first point after $s$ and $\tau-s\ge G>\frac12$, so $s'=\tau$ by S4(3) and S4(2). Now let $\#(s,x]\ge1$. Put $k=\lceil2(x-s)\rceil+B$. Then $x<s+\frac k2\le x+\frac{B+1}2<x+G$. So $1\le\#(s,s+\frac k2]=\#(s,x]\le\frac32(x-s)+B\le k$. By S4(3) $s'\le s+\frac k2\le x+\frac{B+1}2$. The next point of $\Xi$ after $s'$ is $\tau$, and $\tau-s'\ge G-\frac{B+1}2>\frac12$. So the next greedy bin ends at $\tau$. $\square$

### One greedy step

**Lemma D6.** Assume (H), $jT\ge\epsilon Y$, $(j+2)T\le(1-\epsilon)Y$, and let blocks $j$ and $j+1$ be good. Let $s$ be a greedy point with $\tau_j\le s<\tau_{j+1}$, and `IsBin Ξ s t c`. Let $P$ be aligned at $s$ with error $\theta$, $\theta+3\nu\le\mu_0$. Then the first occupied bin of $P$ after the knot of the alignment contains exactly the observations with $V(X_i)\in(s,t]$, and $P$ is aligned at $t$ with error $\theta+2\nu$, by the right end of this bin.

*Proof.* Let $b=jT$. By Lemma D5(2) $\tau_{j+1}$ is a greedy point. So $t\le\tau_{j+1}<b+\frac{3T}2$. By (G2) for block $j+1$ there is a $\xi''\in\Xi$ with $b+\frac{3T}2\le\xi''<b+\frac{7T}4$. By (G4) $\xi''>\tau_{j+1}+\mu_0\ge t+\theta+3\nu$.

(a) *Differences.* By S4(2) each greedy point after $\tau_j$ is a point of $\Xi$, or a multiple of $\frac12$ after the one before. So $s=\xi'+\frac m2$ with an integer $m\ge0$ and $\xi'\in\Xi$, $\tau_j\le\xi'\le s$. By (G4), for every $\xi\in\Xi$ with $s<\xi\le b+2T$ and every integer $k$: $|\xi-s-\frac k2|>\mu_0$. Moreover $\#(t,t+\mu_0]=0$. If $t=s+\frac c2$ this is the same statement. If $t\in\Xi$ it is (G4) with $k=0$.

(b) *Not late.* Let $a$ be the knot of the alignment and $V(w)=t+\theta+\nu$. Then $N[a,w)=c$ by (a). For $A=V(w)-V(a)$ we have $A\ge t-s+\nu\ge\frac c2+\nu$ and $A\le\frac{3T}2+2\mu_0\le2T+1$. So $2A-\mu(1+A)\ge c+2\nu-\mu(2T+2)=c$. By Lemma D4(1) the next occupied bin $[l,r)$ has $V(r)<t+\theta+2\nu$. Let $c_1$ be its count. By (a) $c_1\le c$.

(c) *Not early.* $V(r)+\nu\le\xi''$ and $V(l)\ge V(a)\ge s-\theta\ge b$. So Lemma D4(2) applies:
$$
c_1<2(V(r)-V(l))+2\nu\le2(V(r)-s)+2\theta+2\nu,\qquad V(r)>s+\tfrac{c_1}2-\theta-\nu .
$$
Suppose $c_1<c$. Let $\xi$ be the point number $c_1+1$ of $\Xi$ after $s$. Its observation is not in $[a,r)$, so $\xi\ge V(r)>s+\frac{c_1}2-\mu_0$. By (a) $\xi>s+\frac{c_1}2$. So $\#(s,s+\frac{c_1}2]\le c_1$. This contradicts S4(1). So $c_1=c$.

(d) *Place.* If $t=s+\frac c2$, then $V(r)>t-\theta-\nu$ by (c). If $t\in\Xi$, then $V(r)>t$, since the observation at $t$ is in $[l,r)$. With (b) $|V(r)-t|\le\theta+2\nu$. $\square$

### Matching

Let $\mathcal J=\{j\ge0:\ jT\ge\epsilon Y,\ (j+3)T\le(1-\epsilon)Y\}$.

**Lemma D7.** Assume (H), $j\in\mathcal J$, and blocks $j$ and $j+1$ good. The occupied bins of $P$ whose last observation has $V\in(\tau_j,\tau_{j+1}]$ contain the same sets of observations as the greedy bins whose last point is in $(\tau_j,\tau_{j+1}]$.

*Proof.* Start at $\tau_j$ with $\theta=2\nu$ (Lemma D5) and use Lemma D6 again and again, until the greedy bins reach $\tau_{j+1}$. This takes at most $\#[b,b+2T]\le K+4T=K_1$ steps, since each greedy bin has a point. Before the step number $i\le K_1$ the error is $2\nu i$, and $2\nu K_1+3\nu\le\mu_0$. No other occupied bin of $P$ has its last observation in $(\tau_j,\tau_{j+1}]$, since knots are not inside bins. $\square$

**Lemma D8 (count).** Assume (H). Call block $j$ *calm*, if $j-1,j\in\mathcal J$ and blocks $j-1,j,j+1$ are good. Let $T_1=(1-\epsilon)Y$, and let $\mathcal G$ be the list with `Upto Ξ T₁ 𝒢`. Let $g_k$ be `sizeCount 𝒢 k`. Let $P_k$ be the number of bins of $P$ with $k$ observations whose last observation lies in $R$. Then
$$
\sum_{k\ge1}|P_k-g_k|\le2\,\#\{\xi\in\Xi:\ \xi\text{ is not in a calm block}\}.
$$

*Proof.* A point $\xi$ of the calm block $j$ lies in $(\tau_{j-1},\tau_j]$ or in $(\tau_j,\tau_{j+1}]$. By Lemma D7 a bin of $P$ with last observation $\xi$ has the same observations as a greedy bin with last point $\xi$, and conversely. By Lemma D5(2) such a greedy bin lies between $\tau_{j-1}$ and $\tau_{j+1}\le T_1$. So a greedy bin that ends after $T_1$ has no last point in a calm block. So the two families differ only in bins whose last observation is not in a calm block. Different bins of one family have different last observations. $\square$

**Interface of this section (Theorem D).** *For every far frame, every sample with different values $V(X_i)$ in $R$, and constants with the inequalities of section 1, if (3.1), (3.2) and (3.3) hold, then there is a $\tau>0$ such that every $\tau$-near fit satisfies the inequality of Lemma D8.*

## 4. Probability

Let $X_1,\dots,X_n$ be iid with density $f$, for a far frame. The far frame enters only through P0.

**P0.** For Borel sets $I\subset(0,Y)$: $n\Pr(X_1\in R,\ V(X_1)\in I)=|I|$. (By the definition of $V$ for $I=(0,v]$. Or by `map_scaled_cdf`.)

**P1 (products).** For measurable $g\ge0$: $\ \mathbb E\prod_ig(X_i)=(\mathbb Eg(X_1))^n\le\exp\bigl(n\,\mathbb E(g(X_1)-1)\bigr)$.

With $g=\theta\ge1$ on a set and $1$ elsewhere this gives $\Pr(\#I\ge m)\le\theta^{-m}e^{(\theta-1)|I|}$. With $g=0$ on it: $\Pr(\#I=0)=(1-\frac{|I|}n)^n\le e^{-|I|}$.

### Bad blocks

Let $b=jT$ and $b+2T<Y$. Let $\mathcal B_j$ be the union of these events. Each is a finite union of measurable events about counts and pairs.

* $\mathcal B^1$: none of the intervals $(b+iG,b+iG+G)$, $0\le i<M$, is empty.
* $\mathcal B^2$: there are $i<M$ and an integer $m$, $0\le m\le x:=b+iG$, such that $\#(x,x+G)=0$ and $\#[\max(0,x-m-1),x]>\frac32m+B$.
* $\mathcal B^3$: $\#[b+\frac T4,b+\frac T2)=0$ or $\#[b+\frac T2,b+\frac{3T}4)=0$.
* $\mathcal B^4$: there is an integer $m$, $0\le m\le Y$, with $\#[b,b+m+1]>K+2m$.
* $\mathcal B^5$: there are $i<i'\le n$ and $k\in\mathbb Z$ with $X_i,X_{i'}\in R$, $V(X_i),V(X_{i'})\in[b,b+2T]$ and $|V(X_i)-V(X_{i'})-\frac k2|\le\mu_0$.

**Lemma P2.** Off $\mathcal B_j$ block $j$ is good. If $n\ge2G^2$, then
$$
\Pr(\mathcal B_j)\le\beta:=36\bigl(\tfrac23\bigr)^{B/2}+2e^{-T/4}+9\cdot2^{-K}+27T^2\mu_0\le\frac{\epsilon^4}6 .
$$

*Proof.* *Good.* Off $\mathcal B^1$ some site $x$ has an empty gap. For $a\in[0,x]$ take $m=\lfloor x-a\rfloor$. Off $\mathcal B^2$ $\#[a,x]\le\frac32m+B\le\frac32(x-a)+B$. This is (G1). For (G3) take $m=\lfloor u\rfloor$ if $u\le Y$. For $u>Y$ use $u=Y$, since there are no points beyond $Y$. (G2) and (G4) are clear.

*$\mathcal B^1$.* Let $Z$ be the number of empty intervals and $g=\frac Gn\le\frac12$. The indicators have the mean $(1-g)^n$, and the product of two of them has the mean $(1-2g)^n\le(1-g)^{2n}$. So $\operatorname{Var}Z\le\mathbb EZ$ and $\Pr(Z=0)\le\frac1{\mathbb EZ}$. As $\log(1-g)\ge-g-g^2$ for $g\le\frac12$, $(1-g)^n\ge e^{-G-G^2/n}\ge\frac12e^{-G}$. So $\mathbb EZ\ge\frac M2e^{-G}\ge\frac12(\frac32)^{B/2}$, and $\Pr(\mathcal B^1)\le2(\frac23)^{B/2}$.

*$\mathcal B^2$.* Fix $x$ and $m$. Let $I$ be the interval of length at most $m+1$. Use P1 with $g=0$ on the gap, $g=\frac32$ on $I$, and $g=1$ elsewhere. The event has probability at most $(\frac23)^{\frac32m+B}e^{-G+(m+1)/2}$. The sum over $m\ge0$ is $e^{-G}(\frac23)^B\frac{e^{1/2}}{1-e^{1/2}(2/3)^{3/2}}\le17e^{-G}(\frac23)^B$. (The ratio is $0.8975$.) There are $M\le2e^G(\frac32)^{B/2}$ sites. So $\Pr(\mathcal B^2)\le34(\frac23)^{B/2}$.

*$\mathcal B^3$.* At most $2e^{-T/4}$ by P1.

*$\mathcal B^4$.* P1 with $\theta=2$: at most $\sum_{m\ge0}2^{-K-2m}e^{m+1}=\frac{e\,2^{-K}}{1-e/4}\le9\cdot2^{-K}$.

*$\mathcal B^5$.* By P0 the expected number of pairs is at most $\frac12\bigl|\{(v,v')\in[0,2T]^2:|v-v'-\frac k2|\le\mu_0\text{ for some }k\}\bigr|$. At most $8T+3$ values of $k$ occur, as $|k|\le4T+2\mu_0$. For given $v$ and $k$ the set of $v'$ has length at most $2\mu_0$. So the bound is $\frac12\cdot2T(8T+3)\,2\mu_0\le27T^2\mu_0$. $\square$

**Lemma P3 (few observations in blocks that are not calm).** Let $n\ge2G^2$, and let $\mathcal N$ be the sum of $\#[jT,(j+1)T)$ over those $j$ with $j-1,j\in\mathcal J$ for which $\mathcal B_{j-1}\cup\mathcal B_j\cup\mathcal B_{j+1}$ occurs. Then $\mathbb E\mathcal N\le\sqrt{6\beta}\,Y$ and $\Pr(\mathcal N>\epsilon Y)\le\epsilon$.

*Proof.* $\mathbb E(\#I)^2\le|I|^2+|I|\le2T^2$ for a block $I$. By Cauchy and Schwarz each term has mean at most $\sqrt{3\beta}\sqrt{2T^2}$, and there are at most $\frac YT$ terms. Then Markov's inequality with $\sqrt{6\beta}\le\epsilon^2$. $\square$

**Lemma P4 (all count errors).** Off an event of probability at most $2\lceil n^{1/3}\rceil e^{-2n^{1/3}}$, (3.1) holds with $E=4n^{2/3}$.

*Proof.* `cdf_uniform` with $N=\lceil n^{1/3}\rceil$ and $\varepsilon=n^{-1/3}$ bounds the error of `below X t` by $2n^{2/3}$, for all $t$ at once. $N[a,b)$ is a difference of two values. $\square$

### From fixed $n$ to exponential gaps

**Lemma P5.** Let $0<T'\le\frac n2$ and $T'\le Y$, and let $p$ be **any** property of sets of real numbers. Then, for outer measures,
$$
\Pr\bigl(p(\Xi\cap(0,T'])\bigr)\le C_0\;\mathtt{gapLaw}\{w:\ p(\mathtt{points}\,w\cap(0,T'])\},
$$
with the constant $C_0$ of `poisson_atom_bounds` (`Count/Atoms.lean`).

*Proof.* Let $\mathbf u$ be the uniform law on $(0,T']$, which is `unif T'`. Let $H$ be a measurable set of batches that contains $\{x:p(\mathrm{range}\,x.2)\}$ and has the same outer measure under `poissonSample (unif T') T'`. Let $H_k\subset\mathbb R^k$ be its part with $k$ points.

Let $A\subset\{1,\dots,n\}$ have $k$ elements. By P0 and independence, on the event that exactly the observations with index in $A$ have $X_i\in R$, $V(X_i)\le T'$, the vector $(V(X_i))_{i\in A}$ has the law $(\frac{T'}n)^k(1-\frac{T'}n)^{n-k}\,\mathbf u^k$. (This is the statement of `sub_law` in `NearLaw.lean`, with $V$ in place of an affine map.) The set $\Xi\cap(0,T']$ is the range of this vector. So
$$
\Pr\bigl(p(\Xi\cap(0,T'])\bigr)\le\sum_{k=0}^n\binom nk\Bigl(\frac{T'}n\Bigr)^k\Bigl(1-\frac{T'}n\Bigr)^{n-k}\mathbf u^k(H_k).
$$
Compare with the Poisson weights of mean $T'$:
$$
\frac{\binom nk(\frac{T'}n)^k(1-\frac{T'}n)^{n-k}}{e^{-T'}T'^k/k!}
=\frac{e^{-(n-T')}(n-T')^{n-k}/(n-k)!}{e^{-n}n^n/n!}\le C_0 .
$$
On the right is the Poisson probability of $n-k$ for the mean $n-T'\ge\frac n2$, over that of $n$ for the mean $n$. This is what `poisson_atom_bounds` compares. So the sum is at most $C_0$ times the measure of $H$ under `poissonSample (unif T') T'`, and `poissonSample_le` finishes the proof. $\square$

*Remark.* `window_le` and `greedy_window` are the same for a Poisson sample. One could go from there to fixed $n$ with `iid_transfer`. But that needs a measurable statistic that is independent of the rest. P5 avoids this, and it needs no `turn`.

**Lemma P6 (greedy bins of the sample).** Let there be far frames with $n\to\infty$, $Y=Y_n\to\infty$, $\frac{Y_n}n\to0$. Let $T_1=(1-\epsilon)Y$. For every $\eta>0$ and $k_0$ the probability of `¬Typical η k₀ T₁ (Ξ ∩ Ioc 0 T₁)` tends to $0$. Off this event, with $\mathcal G$ and $g_k$ as in Lemma D8,
$$
\bigl||\mathcal G|-\gamma T_1\bigr|\le\eta T_1,\qquad|g_k-\gamma q_kT_1|\le\eta T_1\quad(1\le k\le k_0).
$$

*Proof.* Lemma P5 with $T'=T_1$ and `gapLaw_typical`. The list in `Typical` is $\mathcal G$, by `Upto.congr` and `Upto.unique`. $\square$

### One end

**Proposition P7.** Let $\epsilon\in(0,\frac1{50}]$ and take the constants of section 1. Let there be far frames for the same $f$, $D$, $\delta$, $z$, with $n\to\infty$, $\frac{Y_n}n\to0$ and $Y_n\ge n^{9/10}$. For $n\ge n_0$, off a set of outer measure at most $2\epsilon$, there is a $\tau>0$ such that every $\tau$-near fit satisfies $\sum_k|P_k-g_k|\le8\epsilon Y_n$, with $P_k,g_k$ as in Lemma D8.

*Proof.* For large $n$ (3.2) and (3.3) hold with $E=4n^{2/3}$, since $Y_n\ge n^{9/10}$, and $n\ge2G^2$. Take the event of Lemma P4, $\{\mathcal N\le\epsilon Y\}$, and that the $V(X_i)$, $X_i\in R$, are different. The first two fail with probability at most $2\epsilon$ for large $n$, and the last one holds almost surely. Use Theorem D.

If $\xi\in\Xi$ is not in a calm block, then it is counted in $\mathcal N$, or its block $j$ does not have $j-1,j\in\mathcal J$. In the second case $\xi<\epsilon Y+2T$ or $\xi\ge(1-\epsilon)Y-3T$. By (3.1) there are at most $2\epsilon Y+5T+2E\le\frac52\epsilon Y$ such points, for large $n$. So the sum is at most $2(\epsilon Y+\frac52\epsilon Y)=7\epsilon Y$. $\square$

### One statement for one end (`FrameGoal`)

This combines P6 and P7. Let $\epsilon>0$ be the number in `FrameGoal`. Put $\epsilon'=\min(\frac\epsilon{12},\frac1{50})$. Choose the constants of section 1 for $\epsilon'$. They give $\delta=\delta(\epsilon')$, before $f$, $D$, $z$ and the frames are named. Choose $k_0$ with $\sum_{k>k_0}q_k\le\epsilon'$, and $\eta=\frac{\epsilon'}{2k_0+1}$. Let $T_1=(1-\epsilon')Y$. Off the bad events of P6 and P7:

1. $\sum_k|P_k-g_k|\le8\epsilon'Y$.
2. $\sum_{k\le k_0}|g_k-\gamma q_kT_1|\le k_0\eta T_1$.
3. $|\mathcal G|=\sum_{k\ge1}g_k$, since each greedy bin has a point (`IsBin.pos`). So
$$
\sum_{k>k_0}g_k\le(\gamma+\eta)T_1-\sum_{k\le k_0}g_k\le\gamma T_1\sum_{k>k_0}q_k+(k_0+1)\eta T_1 .
$$
4. So $\sum_{k\ge1}|g_k-\gamma q_kT_1|\le\bigl((2k_0+1)\eta+2\gamma\epsilon'\bigr)T_1\le3\epsilon'Y$.
5. $\sum_k\gamma q_k(Y-T_1)=\gamma\epsilon'Y\le\epsilon'Y$.

The sum is at most $12\epsilon'Y\le\epsilon Y$. The bad set has outer measure at most $2\epsilon'$ from P7, plus a number that tends to zero from P6. So it is at most $3\epsilon'\le\epsilon$ for large $n$. The threshold for $n$ may depend on the frames. `FrameGoal` allows this, since its last `∀ᶠ n` comes after them. $\square$

This uses $\sum_{k\ge1}q_k=1$, which is `hasSum_sparse` in `GreedyNumbers.lean`.

## 5. Analysis

### Ends

Let $f$ satisfy `Shape`, with the finite set $Z$. Let $\mathcal E$ be the finite set of the following places $e$, with the distance $t_e$ and $u=|\log t_e|$:

* $+\infty$ or $-\infty$, if $f$ is not zero near it, $t_e=|x|$,
* one side of a point $z$, if $f$ is unbounded on this side of $z$, $t_e=|x-z|$.

The points $z$ that occur are exactly the points of `poles f`. Near $e\in\mathcal E$ $f$ is `Curved`: it is not zero there, and a constant is excluded, since $f$ is integrable, or unbounded. So $f$ is $C^1$, positive and monotone near $e$, and it decreases in $t_e$ with $f'\ne0$: at $\pm\infty$ because it is integrable, at $z$ because it is unbounded.

Write $\psi_e(u)=t_ef$ as a function of $u$. So $\psi_e>0$ is $C^1$ for large $u$, the law of $X$ is $\psi_e(u)\,du$ near $e$, and $\int^\infty\psi_e<\infty$.

**Lemma A1.** $-\frac{u\psi_e'(u)}{\psi_e(u)}$ has a limit $p_e\in[1,\infty]$ as $u\to\infty$.

*Proof.* Let $\theta=$ `order f t_e`. Then $\frac{d(t_ef)}{dt_e}=f(1-\theta)$. At $\pm\infty$ $u=\log t_e$, so $-\frac{u\psi'}\psi=u(\theta-1)$. At $z$ $u=-\log t_e$, so $-\frac{u\psi'}\psi=u(1-\theta)$. By `LogShape` both have a limit. If the limit were below some $\alpha\in(0,1)$, then $u^\alpha\psi_e$ would increase far out. So $\psi_e\ge cu^{-\alpha}$, which is not integrable. $\square$

**Lemma A2 (comparison).** If $\alpha<p_e$, then $u^\alpha\psi_e(u)$ decreases for $u\ge u_0(\alpha)$. If $\alpha>p_e$, it increases for $u\ge u_0(\alpha)$. (The sign of the derivative of $\alpha\log u+\log\psi_e$.) $\square$

**Lemma A3.** If `index f = 1`, then $p_e=1$ for some $e\in\mathcal E$.

*Proof.* Otherwise there is an $\alpha>1$ with $\alpha<p_e$ for all $e$. So $\psi_e\le Cu^{-\alpha}$ near $e$. Let $0<q<\min(1,\alpha-1)$. Near $e$ `ell f` is at most $u+C$, and $\int^\infty(u+C)^q\psi_e\,du<\infty$. The rest of the line, up to a set on which $f=0$, is a bounded set on which $f$ is bounded. There $(\mathrm{ell}\,f)^q\le C(1+\sum_{z\in poles}|x-z|^{-1/2})$, which is integrable. So $\mathbb E\,\mathrm{ell}(X)^q<\infty$, and the index is at least $1+q$. $\square$

Let $\mathcal E_1=\{e:p_e=1\}$. Choose disjoint neighbourhoods $O_e=\{u>u_e\}$, $e\in\mathcal E$, with $u_e\ge1$ so large that the following holds on $O_e$, and even on $\{u>u_e'\}$ for some $u_e'<u_e$:

* $f$ is as above on $O_e$, and $\frac12t_e\le d\le t_e$ on $O_e$, where $d(x)$ is the distance to $\{0\}\cup$ `poles f`,
* for $e\in\mathcal E_1$: $u^{5/4}\psi_e$ increases and $u^{1/2}\psi_e$ decreases on $O_e$,
* for $e\notin\mathcal E_1$: $\psi_e\le C_eu^{-\alpha}$ on $O_e$, with one $\alpha\in(1,2)$ for all these $e$.

### The size of the far region

Let $e\in\mathcal E_1$. $\psi_e$ decreases strictly to $0$ on $O_e$. For $\lambda>0$ and $n\ge n_0(\lambda)$ let $u_\lambda=u_\lambda(n)>u_e$ be the solution of $n\psi_e(u_\lambda)=\lambda$, and
$$
R^e_\lambda=\{u>u_\lambda\}=\{x\in O_e:n\,t_ef<\lambda\},\qquad Y^e_\lambda=n\int_{u_\lambda}^\infty\psi_e\,du .
$$

**Lemma A4.** For fixed $\lambda>0$, as $n\to\infty$:

1. $u_\lambda\to\infty$, $\ Y^e_\lambda/n\to0$, $\ u_\lambda/Y^e_\lambda\to0$.
2. For every $\zeta\in(0,1)$: $Y^e_\lambda\ge n^{1-\zeta}$ for large $n$.
3. For fixed $0<\lambda<\lambda'$: $0\le Y^e_{\lambda'}-Y^e_\lambda\le\lambda'u_\lambda$. So $Y^e_{\lambda'}/Y^e_\lambda\to1$.
4. Let $v_k=u_e+k\log2$. Then $\displaystyle\sum_{k\ge0,\ v_k\le u_\lambda}(n\psi_e(v_k))^{2/3}\le10\lambda^{2/3}u_\lambda$.

*Proof.* 1. The first two claims are clear. Let $\eta\in(0,1)$. For large $n$ Lemma A2 with $\alpha=1+\eta$ gives $\psi_e(v)\ge\psi_e(u_\lambda)(u_\lambda/v)^{1+\eta}$ for $v\ge u_\lambda$. So $Y^e_\lambda\ge n\psi_e(u_\lambda)\frac{u_\lambda}\eta=\frac{\lambda u_\lambda}\eta$.

2. $\psi_e\ge cu^{-1-\zeta/2}$ far out. So $\frac\lambda n\ge cu_\lambda^{-1-\zeta/2}$ and $u_\lambda\ge(\frac{cn}\lambda)^{1/(1+\zeta/2)}$. By 1. $Y^e_\lambda\ge u_\lambda$ for large $n$. And $\frac1{1+\zeta/2}>1-\zeta$.

3. $n\psi_e\le\lambda'$ on $[u_{\lambda'},u_\lambda]$.

4. $u^{5/4}\psi_e$ increases. So $n\psi_e(v)\le\lambda(\frac{u_\lambda}v)^{5/4}$ for $u_e<v\le u_\lambda$, and in the limit at $v=u_e$. The sum is at most $\lambda^{2/3}u_\lambda^{5/6}\sum v_k^{-5/6}$. The term $k=0$ is at most $1$. For $k\ge1$ $v_k^{-5/6}\le\frac1{\log2}\int_{v_{k-1}}^{v_k}v^{-5/6}dv$, which adds up to at most $\frac6{\log2}u_\lambda^{1/6}\le9u_\lambda^{1/6}$. $\square$

This is all of Karamata's theorem that is used. The term $v_0=u_e$ in 4 is allowed because of $u_e'<u_e$.

**The far frame.** For $e\in\mathcal E_1$ and $\lambda=\delta$ the region $R=R^e_\delta$ is a far frame, after a reflection if $e=-\infty$ or if $e$ is a left side. At $+\infty$: $z=0$, $r_0=e^{u_\delta}$, $r_1=\infty$. At the right side of $z$: $r_0=z$, $r_1=z+e^{-u_\delta}$. By Lemma A4 $Y=Y^e_\delta$ satisfies the conditions of P6 and P7.

### farMass

**Lemma A5.** For every fixed $\delta\in(0,\frac12]$: $\ \displaystyle\frac{n\,\mathrm{farMass}(n)}{\sum_{e\in\mathcal E_1}Y^e_\delta(n)}\to1$.

*Proof.* Let $F_n=\{x:n\,d(x)f(x)\le1\}$.

* *$e\in\mathcal E_1$.* As $\frac12t_e\le d\le t_e$ on $O_e$, $R^e_1\subset F_n\cap O_e\subset R^e_3$ for large $n$. By Lemma A4(3) $\frac{nP(F_n\cap O_e)}{Y^e_\delta}\to1$.
* *$e\in\mathcal E\setminus\mathcal E_1$.* $F_n\cap O_e\subset\{n\psi_e\le2\}$. With $U=n^{1/2}$ $\ nP(F_n\cap O_e)\le2U+n\int_U^\infty C_eu^{-\alpha}du\le C(n^{1/2}+n^{1-(\alpha-1)/2})$. By Lemma A4(2) this is $o(Y^{e'}_\delta)$ for $e'\in\mathcal E_1$.
* *The rest.* Up to a set on which $f=0$ it is a bounded set $Q$ with $f\le C$ on $Q$. On $F_n$ $nf\le\frac1d\le\sum_s\frac1{|x-s|}$, over $s\in\{0\}\cup$ `poles f`. So $nP(F_n\cap Q)\le\int_Q\min\bigl(nC,\frac1d\bigr)dx=O(1+\log n)$. $\square$

### Few bins elsewhere

**Lemma A6.** Let $W_n$ be the complement of $\bigcup_{e\in\mathcal E_1}R^e_\delta$. Then `MeetD D f n W_n κ_n` holds with numbers $\kappa_n$ such that $\kappa_n/Y^e_\delta\to0$ for all $e\in\mathcal E_1$.

*Proof.* Up to a set on which $f=0$ and a null set (`MeetD.union_null`), $W_n$ is covered by the following sets. Add up the bounds with `MeetD.union` and `MeetD.sum`. `few_goal` is used on each piece.

* *Bounded part.* Finitely many bounded intervals on which $f$ is bounded and a `MonoPiece`. (Cut the intervals of `pieces` at the borders of the $O_e$. A `Curved` function is monotone, by `Nice.monotone` in `ExhaustSmall.lean`. On such an interval it is bounded, because it is bounded near both ends.) They give $Cn^{2/3}$.
* *$e\in\mathcal E_1$, $u_e<u\le u_\delta$.* Use the dyadic shells of `shells_top` and `shells_zero`, which are $v_k<u<v_{k+1}$. Take those with $v_k\le u_\delta$. For the shell $(v,2v)$ in $t_e$ (length) $\times\sup f=v\,f(v)=\psi_e(|\log v|)$. At $\pm\infty$ this is $\psi_e(v_k)$, at a pole it is $\psi_e(v_{k+1})\le\psi_e(v_k)$. So `few_goal` and Lemma A4(4) give at most $C\delta^{2/3}u_\delta$.
* *$e\in\mathcal E\setminus\mathcal E_1$.* Let $U=n^{1/6}$. The shells with $v_k\le U$ give at most $C(U+1)n^{2/3}\le C'n^{5/6}$, because $\psi_e$ is bounded on $O_e$. The rest has in the mean at most $n\int_U^\infty C_eu^{-\alpha}du\le Cn^{1-(\alpha-1)/6}$ observations. Use `MeetD.tally`.

By Lemma A4, parts 1 and 2, all this is $o(Y^e_\delta)$. $\square$

Flat pieces need no separate treatment, since `MonoPiece` allows constants. So `FlatGoal` and `ExhaustGoal` are not needed.

## 6. Proof of the theorem

The proof uses `FrameGoal` (sections 3 and 4) and `EndsGoal` (section 5). Let $\epsilon_0>0$ and $\theta>0$. Take $N$, $s$, $z$ from `EndsGoal`. They come before $\delta$, and this order is needed. Put
$$
\epsilon=\min\Bigl(\frac{\epsilon_0}{12},\frac1{10},\frac\theta{N+1}\Bigr).
$$
Take $\delta$ from `FrameGoal` for $\epsilon$, then the regions and $\kappa$ from `EndsGoal` for this $\delta$. Write $\mathcal Y=\sum_iY_i$ and $W$ for the complement of the regions. Let $P^i_k$ be the counts of `FrameGoal` for the region $i$, in the reflected picture if $s_i=-1$.

* *Bad sets.* The map $X\mapsto-X$ is a measurable equivalence that takes `samples f n` to `samples f̃ n`. So it keeps outer measures of all sets, and the bad set of region $i$ has outer measure at most $\epsilon$. The event that more than $\epsilon\mathcal Y$ bins meet $W$ has probability at most $\frac{\kappa_n}{\epsilon\mathcal Y}\le\epsilon$ for large $n$ (Markov's inequality, see below). In all this is at most $(N+1)\epsilon\le\theta$.
* *Bins.* A bin with observations in one region $i$ only and none in $W$ is counted once in $\sum_iP^i_k$. An occupied bin is counted at most twice, once by its first and once by its last observation. The regions are disjoint intervals. A bin that meets two of them contains all points between two neighbouring ones. So there are at most $N-1$ such bins. For a $\tau$-near fit for $c$ from `ae_links` this gives
$$
\sum_{k\ge1}|c.\mathrm{count}(k)-\gamma q_k\mathcal Y|\le\epsilon\mathcal Y+\epsilon\mathcal Y+(N-1)\le3\epsilon\mathcal Y .
$$
* *Number.* $\bigl||c|-\gamma\mathcal Y\bigr|\le3\epsilon\mathcal Y$. As $\frac{\mathcal Y}{n\,\mathrm{farMass}(n)}\to1$, the first claim holds with $4\epsilon\le\epsilon_0$ for large $n$.
* *Shares.* $|c|\ge(\gamma-3\epsilon)\mathcal Y\ge\frac12\mathcal Y$. So
$$
\sum_{k\ge1}|\mathrm{share}_k(c)-q_k|\le\frac{3\epsilon\mathcal Y+|\gamma\mathcal Y-|c||}{|c|}\le12\epsilon\le\epsilon_0 .\qquad\square
$$

The tolerances: S2 doubles $\tau$. So take half of the $\tau$ of `FrameGoal`, and then `common_tol` for all $i$ and for $W$.


*Markov's inequality.* `MeetD` gives an integrable $U$ with mean at most $\kappa_n$, and does not say $U\ge0$. But almost surely there is a $\tau$-near fit for every $\tau>0$ (`ae_links`), so $U\ge0$ almost surely. (This is the step `hU0` in `few_pieces`.)

## 7. Table, tasks, size

### Lemmas

| Lemma | Says | Needs | In the repo |
|---|---|---|---|
| S1 | From best contents to near fits | | **done**, `ae_links` |
| S2 | Reflection of near fits | S2' | new |
| S3 | Growth of $t$ in $V$ | | new, small |
| S4 | Facts on a greedy bin | | new, small, from `IsBin`, `IsBin.half_le`, `exists_isBin` |
| D1 | No bin from outside reaches deep | S3 | new, with `NearD.replace` |
| D2 | No late end | (2.1) | new, with `NearD.replace` |
| D3 | No early end | (2.1) | new, with `NearD.replace` |
| D4 | D2 and D3 in a window | D2, D3, S3, (1.1), (1.2), (3.3) | new |
| D5 | Common knots | D1, D4, S4 | new |
| D6 | One greedy step | D4, D5(2), S4 | new |
| D7, D8 | Matching and count | D5, D6 | new, with `Upto.unique`, `Bins.append` |
| P0 | Law of $V(X)$ | | `map_scaled_cdf`, `cdf_diff` |
| P1 | Products | | new, small |
| P2, P3 | Bad blocks | P0, P1 | new. `tally_moments` for moments |
| P4 | All count errors | | `cdf_uniform`, almost done |
| P5 | Fixed $n$ against exponential gaps, any property | P0 | new. `poissonSample_le`, `poisson_atom_bounds`, and `sub_law`, `slice_sum` as models |
| P6 | Law of large numbers for the sample | P5 | `gapLaw_typical`, `Upto.congr`, `Upto.unique` |
| P7 | One end | D8, P2, P3, P4 | new |
| A1, A2 | $\psi$ is regular | | new. `TameEnds.lean` and `ExhaustEnds.lean` treat four kinds of ends at once |
| A3 | Index one means a critical end | A1, A2 | new. `ExampleIndex.lean` has similar steps. `MomentMain.lean` has `ell_eq_sum`, `measurable_ell`, `Shape.near_end` |
| A4 | Karamata, elementary | A2 | new |
| A5 | farMass | A4 | new |
| A6 | Few bins elsewhere | A4 | new. `few_goal`, `shells_top`, `shells_zero`, `Nice.monotone`, `MeetD.*` |
| Section 6 | The theorem | S1, S2, P6, P7, A3, A5, A6 | new, with `common_tol` |

`greedy_window` and `window_le` are not used directly. Their ingredients `gapLaw_typical` and `poissonSample_le` are.

### Four independent tasks

First fix one file with the definitions: far frame, $V$, $\Xi$, good block (G1 to G4), the list $\mathcal G$ (by `Upto`), the counts $P_k$, and the constants as one structure with the inequalities of section 1 as fields. Then:

**Task 1, deterministic (S3, S4, D1 to D8).** Interface: Theorem D at the end of section 3. It speaks of `NearD`, `Upto` and a finite point set only. No probability, no analysis. D1, D2 and D3 are one use of `NearD.replace` and inequalities between real numbers. They can be done first and alone.

**Task 2, probability (P0 to P6).** Interface: (a) *the measurable events $\mathcal B_j$ have probability at most $\beta$, block $j$ is good off $\mathcal B_j$, and $\Pr(\mathcal N>\epsilon Y)\le\epsilon$*, (b) *P4*, (c) *P5 for any property $p$, and P6*. It needs from a far frame only P0. So it can be stated for iid variables with a map to $\mathbb R$ that has the density $\frac1n$ on $(0,Y)$. Parts (a) and (c) are independent of each other.

**Task 3, analysis (A1 to A6).** Interface: *there is a finite nonempty set $\mathcal E_1$ of ends, and for each $\delta\in(0,\frac12]$ and large $n$ disjoint regions $R^e$ which are far frames up to reflection, with $Y^e/n\to0$, $Y^e\ge n^{9/10}$, Lemma A5, and Lemma A6.* The regions depend on $\delta$, so the statement has to be for all $\delta$.

**Task 4, assembly (S2, P7, section 6).** Interface: `SparseLaw`, from the three others as hypotheses. S2 can be done first and alone.

### Size

| Part | Lines of Lean, a guess |
|---|---:|
| Definitions | 150 |
| Task 1 | 1200 to 1900 |
| Task 2 | 800 to 1300, of which P5 and P6 about 300 |
| Task 3 | 1100 to 1700 |
| Task 4 | 600 to 1000 |
| **Sum** | **3900 to 6100** |

The greedy law (2479 lines in the files `Greedy*.lean`) and `few_goal` are not in this sum.

## 8. Numerical checks

Scratch programs, not kept. The optimizer is a shortest path from right to left over the observations with both counts and many free knots. The costs are scaled by $t$, in 80 bit numbers. Here $n\,t f\equiv\delta$, so $t=e^{V/\delta}$.

| What | Result |
|---|---|
| `sparse` for $k<60$, from the first passage probabilities of the half integer walk | agrees up to $2\cdot10^{-18}$ |
| Greedy bins per unit of length, exponential gaps, $1.2\cdot10^6$ units | $0.8240\pm0.0007$, predicted $0.8244$ |
| Shares for $k\le5$, fixed $n=2\cdot10^5$, $Y=4000$, 12 samples | $0.910,0.046,0.019,0.010,0.005$, predicted $0.910,0.046,0.019,0.010,0.006$ |
| Share of the greedy bins that are bins of the best fit, $\delta=0.3,0.1,0.03,0.01$, coarse grid | $0.83,0.95,0.985,0.990$ |
| Complete agreement on $(0,12)$ if observations keep $8\delta$ off half integer distances, $\delta=0.003,0.0015$, fine grid | all 23 samples. The ends differ by at most $3\delta$ |
| The same without the separation | 153 of 157 samples |
| Largest count minus twice the length in the 23 samples (Lemma D3) | negative |
| Common knot with $B=1$, $G=4$, the left part conditioned on the guard | forced in all 165 cases with $\delta\le0.03$. It failed in 8 of 85 cases with $\delta=0.1$, always with an observation within $0.06$ after $\tau$ |
| The bounds for the bracket in Lemma D2 and for the change in Lemma D3 | no violation in 400,000 and in up to 300,000 random configurations |
| Probability that the left guard fails, $B=1,3,6$ | $0.35,0.077,0.008$, below the bound $17(2/3)^B$ |
| Probability that the right guard fails, $K=3,6$ | $0.016,0.0003$, below $9\cdot2^{-K}$ |
| Pairs near half integer distances, $T=5$, $\mu_0=0.001$ | $0.21$, below $27T^2\mu_0=0.68$ |
| The ratio of weights in Lemma P5, $n$ up to $10^4$, $T'\le\frac n2$ | about $(1-\frac{T'}n)^{-1/2}$, at most $1.42$ |
| $u_\delta/Y$ for $\psi=\frac1{u\log^2u}$, $\delta=0.1$, $n=10^{20},10^{60},10^{200}$ | $0.24,0.077,0.022$. So it tends to $0$, but slowly |

Two warnings. With a coarse grid the fine test gave wrong disagreements. The best end of a bin is about $\delta$ after the greedy end, and these delays add up from bin to bin. This is the additive error in Lemma D6, and it is real. And the last row shows that the limit is far away for real sample sizes.

Not checked numerically: Lemma D1, Lemmas A5 and A6, and the constants of section 1 as a whole. With them $\delta$ is astronomically small, so the final statement cannot be simulated with these constants.

## 9. Remarks

### Where this differs from the outline

* **(b), (f).** Bad events are bounded for fixed $n$ by the product formula P1 and second moments. Only the law of large numbers is transferred. The factor is a constant for any property of the observations in a region of mass at most $\frac12$.
* **(c).** The pattern has a guard on the left inside the region only. The bulk, and the other side of a pole, are excluded by Lemma D1. The region is so large ($Y\ge n^{9/10}$) that the crude error $4n^{2/3}$ of all counts suffices. No fixed interval $K$, no [U, Lemma 4].
* **(d).** No "for almost every configuration". The exceptional configurations are pairs of observations at a distance within $\mu_0$ of a half integer. The greedy bins do not occur in this event, and there is no question of measurability.
* **(e).** No stationarity. Every block has the same bound $\beta$ for fixed $n$.
* **(a), a gap that needs a repair.** For ends with $1<p_e\le\frac32$ the bound of `FewGoal` cannot be summed over all shells, since $\int^\infty\psi^{2/3}du$ may be infinite. Stop at $u=n^{1/6}$ and count the observations beyond.
* **(g).** Nothing about unbounded bins is needed, since only near fits with finite knots occur. All new knots lie between two old ones, so $D$ does not matter.

### The older notes

I found no error in [CT, sections 3, 5 and 7] for index one, nor in [T, Lemma 4], in the parts that I read for this. I did not check the parts that this proof does not use. One remark: [CT, Lemma 9] bounds the later bins of a best histogram one by one. Lemma D3 avoids this, because bins of $V$-length at most $\frac12$ never have negative cost.

### Steps that I am least sure of

1. **Lemma D5(1).** The two cases for the knot $a$, and an observation exactly at $p$. The argument is short, but the half-open bins matter there.
2. **Lemma D6 (c) and (d).** (G4) excludes ties only for observations in the window $[b,b+2T]$. I checked that all points that occur are in it.
3. **S2.** Settled by Lemma S2', from the referee.
4. **Lemma P5.** The law of the times of the observations in the region is `sub_law` with a map that is not affine. So its proof has to be repeated for a general map.
5. **Lemma A6.** The list of sets that cover $W_n$ is easy to say and long to formalize. The estimate for Task 3 is the least reliable one.
