# How many knots, and where, before seeing the data

*Written by an AI agent. Another AI agent refereed the proofs, and its objections are worked in, but it has not reread the repairs. No human has read this. The literature check was a short search, so nothing here is claimed to be new.*

## The answer

Estimate a density $f$ on $[0,1]$ by least squares with a spline of order $s$, whose pieces have degree $s-1$. Histograms are $s=1$, continuous lines $s=2$, smooth quadratics $s=3$.
The knots are fixed before the data, and $f$ is known when they are chosen. Should they be equally spaced?

* **If $f$ has $s$ square integrable derivatives**, equal knots have the best rate $n^{-2s/(2s+1)}$. Uneven knots gain a constant factor, often 5 to 30 percent and more if $f$ has a narrow peak.
* **At a pole, a jump, a kink or a fractional zero** equal knots usually lose the rate, and free knots usually do not. One number $a$ describes all four cases, see [Theorem 2](#2-equal-against-free-knots).
* **The exception is a jump in exactly the derivative that may jump at a knot**: a jump for histograms, a kink for lines. Then one knot in the right place is enough, and the best number of equal knots nearly always has one close enough.
* **About $n^{1/(2s+1)}$ knots are enough in every case**, so fewer for higher degree. Near a singular point they go at distances proportional to $(j/m)^{(2s+1)/(1+a)}$.

| | Result | Status |
|:--|:--|:--|
| [Theorem 1](#1-one-formula) | The constants for $f\in H^s$ | Paper, from older notes. Lean for $s=1$ |
| [Theorem 2](#2-equal-against-free-knots) | The rates at singular points | Paper. Lean for $s=1$ at a pole |
| [Theorem 3](#the-exception-a-knot-on-the-singular-point) | The exception | Paper |
| [Section 3](#3-how-many-knots-and-where) | Number and places | Paper, and a calculation |

## Setting

* $V$ is the space of splines of order $s$ with given knots: polynomials of degree below $s$ on each cell, with $s-2$ continuous derivatives (for $s=1$ no condition). The estimate $\hat g$ is the
  least squares fit, $\int\hat g\,v=\frac1n\sum v(X_i)$ for all $v\in V$. The loss is $L=\int(\hat g-f)^2$.
* **Equal knots** means $m$ equal cells, with the $m$ that has the least mean loss. **Free knots** means the infimum of the mean loss over all knots. Both may use $f$ and $n$, but not the sample.
* $H^s$ is the set of functions with $\int|f^{(s)}|^2<\infty$.
* Let $P$ be the projection on $V$, and $K_V(x)=\sum e_i(x)^2$ for an orthonormal basis $e_i$ of $V$. Then
$$\mathbb E L=\underbrace{\int(f-Pf)^2}_{\text{bias}}+\underbrace{\frac1n\Bigl(\int K_Vf-\int(Pf)^2\Bigr)}_{\text{noise}}.\tag{1}$$

## 1. One formula

**The natural length.** On a cell of length $h$ the spline misses $f$ by about $|f^{(s)}|h^s$, and the standard error of its height is about $\sqrt{f/(nh)}$. They are equal at
$$\ell=\Bigl(\frac f{n\,f^{(s)2}}\Bigr)^{1/(2s+1)}.$$
For $s=1$ this is the natural length of [histograms](https://github.com/JonasMoss/phorogram/blob/main/oracle/survey.md#1-the-natural-length). Only the derivative and the exponent change. Put
$$J_s=\int\bigl(f^s|f^{(s)}|\bigr)^{2/(2s+1)},\qquad R_s=\int|f^{(s)}|^2,\qquad C_s=\frac{2s+1}{2s}(2s\,b_s)^{1/(2s+1)},\quad b_s=\frac{|B_{2s}|}{(2s)!},$$
where $B_{2s}$ is a Bernoulli number.

| | Histogram | Lines | Quadratics |
|:--|--:|--:|--:|
| $b_s$ | $\frac1{12}$ | $\frac1{720}$ | $\frac1{30240}$ |
| $C_s$ | 0.825 | 0.442 | 0.345 |
| Best cell, in natural lengths | 1.8 | 2.8 | 3.4 |

> **Theorem 1** (**Paper**). *Let $f\in H^s$ be a density on $[0,1]$ that is not a polynomial of degree below $s$. With equal knots*
> $$n^{2s/(2s+1)}\min_m\mathbb EL\to C_s\,R_s^{1/(2s+1)}.$$
> *For a continuous $q>0$ place the knots so that there are about $n^{1/(2s+1)}q(x)$ per unit length at $x$. The limits of $n^{2s/(2s+1)}\mathbb EL$ for such $q$ have the infimum $C_sJ_s$.*

* **Proof.** Theorem 3 and formula (3) of [the Sobolev note](notes/ordinary-sobolev.md). With $q$ fixed the limit is $\int(b_s|f^{(s)}|^2q^{-2s}+fq)$. Minimize over constants $q$, or at each $x$. For equal knots no other $m$ can win: as $m\to\infty$ the bias is about $b_sR_sm^{-2s}$ and the noise about $\frac mn$, and for each fixed $m$ the bias is positive.
* **All knots.** That no choice of knots at all has a smaller limit is known for $s=1$ (**Lean**, [`equal_free`](https://github.com/JonasMoss/phorogram/blob/main/oracle/lean/Survey/EqualFree.lean) compares $J$ and $R$, and [the entry](https://github.com/JonasMoss/phorogram/blob/main/oracle/entries/oracle-loss.md) has the limits), and for $s=2$ if $f\in H^3$
  (**Paper**, [Theorem 1 here](notes/spline-knots.md)). For $s\ge3$ it is open.
* **Lines may as well be continuous.** On equal cells the best separate lines for a parabola already meet at the knots. So for $s=2$ allowing jumps does not lower the leading bias, and it costs two coefficients per cell. The constant rises from $0.442$ to $0.770$.

## 2. Equal against free knots

### Smooth densities

By Hölder's inequality $J_s\le R_s^{1/(2s+1)}$, with equality exactly if $f^{(s)2}$ is proportional to $f$. The ratio $J_s/R_s^{1/(2s+1)}$ is the loss with the best density $q$ of knots divided by the loss with equal knots, for large $n$:

| $f$ | Histogram | Lines | Quadratics |
|:--|--:|--:|--:|
| $3x^2$ | 1.00 | 0.93 | exact |
| Beta(2,2) | 0.72 | 0.98 | exact |
| Beta(4,8) | 0.85 | 0.85 | 0.77 |
| $N(.5,.15^2)$ | 0.89 | 0.92 | 0.93 |
| $.7\,N(.3,.1^2)+.3\,N(.75,.03^2)$ | 0.74 | 0.64 | 0.59 |
| $.9$ uniform $+\,.1\,N(.5,.02^2)$ | 0.32 | 0.28 | 0.28 |

*Exact* means that $f$ is itself a quadratic. The normal densities are cut off at 0 and 1. ([Calculation](explore/review/ratio.py).) So uneven knots pay if $f$ has features of very different width.

### Singular points

**Definition.** $f$ has a *singular point of order $a$* at $x_0$ if near $x_0$
$$f(x)=A_-(x_0-x)_+^a+A_+(x-x_0)_+^a+g(x),\qquad -\tfrac12<a<s-\tfrac12,$$
where the first two terms are not together a polynomial, and $g$ is a finite sum of such terms with larger exponents and a function in $H^s$. At an end of the interval there is only one term.

| | $a$ |
|:--|:--|
| Pole $x^{-\beta}$ with $\beta<\frac12$ | $-\beta$ |
| Jump | $0$ |
| Zero like $x^a$ with $a$ not an integer | $a$ |
| Kink | $1$ |
| Jump in the $k$-th derivative | $k$ |

For $a\le-\frac12$ we have $\int f^2=\infty$. For $a>s-\frac12$ the term is in $H^s$. At $a=s-\frac12$ equal knots lose only a power of $\log n$. The histogram for $\sqrt x$ below is such a case.

> **Theorem 2** (**Paper**). *Let $f$ have one singular point, of order $a$, and let $f\in H^s$ away from it. Assume that $f^{(s)}$, taken away from $x_0$, is not zero almost everywhere.*
>
> 1. ***Equal knots.*** *The mean loss has the order* $n^{-\frac{1+2a}{2+2a}}$, *unless $a=s-1$ and $x_0$ is inside the interval.*
> 2. ***Free knots.*** *It has the order*
> $$n^{-\frac{2s}{2s+1}}\ \text{ if }a>-\tfrac1{2s+2},\qquad n^{-\frac{2s}{2s+1}}\log n\ \text{ if }a=-\tfrac1{2s+2},\qquad n^{-\frac{1+2a}{1+a}}\ \text{ if }a<-\tfrac1{2s+2}.$$
> 3. ***One rule for free knots.*** *These orders are reached by $m$ cells on each side of $x_0$, with $m$ of the order $n^{1/(2s+1)}$ and knots at distances proportional to*
> $$\Bigl(\frac jm\Bigr)^{\frac{2s+1}{1+a}},\qquad j=0,\dots,m.$$

"Order" means between two positive constants times the expression, for large $n$. With several singular points the smallest $a$ decides, and the rule is used at each. For equal knots this assumes that none of them is of the kind excluded in part 1.

**What it says.**

* **Equal knots do not profit from degree.** Their exponent does not contain $s$: $\frac12$ at a jump, and less at a pole.
* **Free knots always win**, by a power of $n$, for every $a<s-\frac12$.
* Both points have the exception of part 1, which is [below](#the-exception-a-knot-on-the-singular-point).
* **At strong poles degree does not help either.** For $a<-\frac1{2s+2}$ the exponent with free knots is twice that of equal knots, and the same for all $s$. For $s=1$ this is [Theorem 8.3 of the survey](https://github.com/JonasMoss/phorogram/blob/main/oracle/survey.md#8-rough-densities) (**Lean**).
* **The rule has a simple meaning** where $f$ itself is of the order $|x-x_0|^a$, as at a pole, a jump or a zero. The cell next to $x_0$ holds about one observation, and the $j$-th one about $j^{2s}$. At a kink with $f(x_0)>0$ the cells hold more.

**In numbers** ([calculation](explore/poles.py), no simulation; equal grids with more than 800 cells are extrapolated). Loss with equal knots divided by loss with knots at $(j/m)^\kappa$, both with the best $m$ and the second with the best $\kappa$ on a short list:

| $f$ proportional to | $n$ | Histogram | Lines | Quadratics |
|:--|--:|--:|--:|--:|
| $x^{-0.1}$ | $10^3$ | 1.5 | 1.4 | 1.1 |
| | $10^5$ | 3.3 | 4.7 | 4.2 |
| $x^{-0.2}$ | $10^3$ | 1.9 | 2.0 | 1.7 |
| | $10^5$ | 5.2 | 7.2 | 6.6 |
| $x^{-0.35}$ | $10^3$ | 2.1 | 2.1 | 2.0 |
| | $10^5$ | 5.2 | 5.6 | 5.2 |
| $\sqrt x$ | $10^3$ | 1.3 | 1.7 | 1.2 |
| | $10^5$ | 1.4 | 3.1 | 3.0 |

**Placement can beat degree.** For $x^{-0.2}$ and $n=10^5$, a histogram with 31 graded bins has mean loss $0.0009$. Continuous lines on 117 equal cells have $0.0030$.

### The exception: a knot on the singular point

A spline of order $s$ may have a jump in its derivative number $s-1$ at a knot. If $f$ has such a jump at $x_0$ and a knot is there, the jump costs nothing. For a histogram this is a jump of $f$, and for lines a kink.
With equal knots $x_0$ is a knot if $mx_0$ is an integer. The best $m$ can use this.

> **Theorem 3** (**Paper**). *Let $f\in H^s$ except for a jump in $f^{(s-1)}$ at $x_0\in(0,1)$. Let $R_s$ be the integral of $|f^{(s)}|^2$ away from $x_0$, and $R_s>0$.*
>
> 1. *If $x_0$ is rational, equal knots have the same limit as without the jump:* $n^{2s/(2s+1)}\min_m\mathbb EL\to C_sR_s^{1/(2s+1)}$.
> 2. *If $s\ge2$, this also holds for every irrational $x_0$ with $|x_0-\frac pq|\ge cq^{-3+\varepsilon}$ for all fractions $\frac pq$ and some $c,\varepsilon>0$. These are almost all $x_0$, and all irrational algebraic numbers.*
> 3. *If $s=1$, then for almost all $x_0$ the mean loss is $O\bigl(n^{-2/3}(\log n)^{1/3+\varepsilon}\bigr)$ for every $\varepsilon>0$. It is $O(n^{-2/3})$ if the continued fraction of $x_0$ has bounded terms, as for $\frac{\sqrt5-1}2$.*

**This is a fact about the oracle, not advice.** It picks $m$ to put a knot almost exactly on $x_0$. For a typical $m$ the loss is that of Theorem 2 with $a=s-1$, so the exponent is $\frac{2s-1}{2s}$.
The table has the exponent of the mean loss between $n=10^5$ and $10^6$ ([calculation](sim/singular/hit.py), [output](sim/singular/hit.txt)). *Typical* is the least value of the loss averaged over $m,\dots,1.25m$.

| | $x_0$ | Best $m$ | Typical $m$ | Theorems 3 and 2 |
|:--|:--|--:|--:|:--|
| Histogram, jump | $\frac12$ | 0.66 | 0.53 | 0.67 and 0.50 |
| | $\frac{\sqrt5-1}2$ | 0.68 | 0.54 | |
| Lines, kink | $\frac12$ | 0.79 | 0.73 | 0.80 and 0.75 |
| | $\frac{\sqrt5-1}2$ | 0.81 | 0.74 | |
| Quadratics, kink | $\frac12$ | 0.75 | 0.74 | 0.75, no exception |
| Lines, jump | $\frac12$ | 0.50 | 0.50 | 0.50, no exception |

## 3. How many knots, and where

**Smooth densities.** The best number of cells is about $n^{1/(2s+1)}\int a_f$, with density proportional to $a_f$:
$$a_f=\Bigl(\frac{2s\,b_s\,f^{(s)2}}f\Bigr)^{1/(2s+1)}.$$
This is the $q$ that minimizes the limit in Theorem 1. If $a_f$ is not continuous and positive, or has an infinite integral, use one that is and has nearly the same limit. Higher degree needs fewer knots. For $N(.5,.15^2)$ the formula gives:

| $n$ | Histogram | Lines | Quadratics |
|--:|--:|--:|--:|
| $10^3$ | 18 | 7 | 5 |
| $10^5$ | 83 | 17 | 9 |

**A wrong number.** With $x$ times the best number of cells, the limit is multiplied by $\frac{2sx+x^{-2s}}{2s+1}$. So too few knots is worse than too many, and more so for higher degree.

| | Histogram | Lines | Quadratics |
|:--|--:|--:|--:|
| Half as many | 1.7 | 3.6 | 9.6 |
| Twice as many | 1.4 | 1.6 | 1.7 |

**Singular points.** Use the rule in Theorem 2. The number of knots has the same order $n^{1/(2s+1)}$ as for smooth densities, also where $J_s=\infty$.

* *At a pole, or a zero where $a$ is not an integer,* this is the same recipe as $a_f$. If $f$ is of the order $|x-x_0|^a$, then $a_f$ is of the order $|x-x_0|^{(a-2s)/(2s+1)}$, and its integral of the order $|x-x_0|^{(1+a)/(2s+1)}$.
* *At a jump or a kink* $a_f$ does not help. Away from $x_0$ the derivative $f^{(s)}$ does not show that there is one, so $a_f$ puts no extra knots there.

## Proofs of Theorems 2 and 3

Constants $c,C>0$ do not depend on $n$ or the knots. Write $\operatorname{dist}_I$ for the distance in $L^2(I)$ to polynomials of degree below $s$. Knots are counted with multiplicity, at most $s$, so discontinuous pieces are covered too.

### Three lemmas

> **Lemma 1 (upper bounds).** *Let the lengths of neighbouring cells have bounded ratios, and let all interior knots be simple. Then $K_V\le C/h$ on a cell of length $h$. And some $Qf\in V$ has $\int_I(f-Qf)^2\le C\operatorname{dist}_{\tilde I}(f)^2$ on each cell $I$, where $\tilde I$ is $I$ with $s$ more cells on each side.*

*Proof.* These are standard facts about B-splines. Each coefficient of $v\in V$ is at most $Ch^{-1/2}\|v\|_{L^2}$ with the norm over the support of its B-spline. So $v(x)^2\le\frac Ch\int v^2$, and $K_V(x)$ is the largest value of $v(x)^2/\int v^2$.
The same coefficient functionals define $Q$. It is local, bounded in $L^2$, and $Qv=v$ for all $v\in V$, so also for polynomials of degree below $s$. $\square$

> **Lemma 2 (bias from below).** *Let $I$ have length $u$, and let $f^{(s)}=\psi+e$ on $I$, where $\psi$ has one sign and $|\psi|\ge d>0$. There is $\varepsilon>0$, which depends on $s$ only, such that if $\int_Ie^2\le\varepsilon d^2u$, every function with $k$ polynomial pieces of degree below $s$ on $I$ has squared error at least $c\,d^2u^{2s+1}k^{-2s}$ on $I$.*

*Proof.* Cut $I$ also into $k$ equal parts. This only lowers the error, and gives at most $2k$ pieces, of lengths $v_i\le u/k$. Let $M\ge0$ be a smooth bump on a piece. Then $M^{(s)}$ is orthogonal to polynomials of degree below $s$, and
$|\int fM^{(s)}|=|\int f^{(s)}M|$. Hence $\operatorname{dist}(f)\ge c\,d\,v_i^{s+1/2}-Cv_i^s\|e\|$ with norms over the piece. Since $(x-y)_+^2\ge\frac12x^2-y^2$, the sum of the squares is at least
$c\,d^2\sum v_i^{2s+1}-C(u/k)^{2s}\varepsilon d^2u$. By convexity $\sum v_i^{2s+1}\ge u^{2s+1}(2k)^{-2s}$. Take $\varepsilon$ small. $\square$

> **Lemma 3 (noise from below).** *Let $I_1,I_2,\dots$ be disjoint intervals with $k_i$ knots inside $I_i$, and $f\ge c_i$ on $I_i$. Then the noise in (1) is at least $\frac1n\bigl(\sum_ic_i(k_i-s)_+-\int f^2\bigr)$.*

*Proof.* Any $s+1$ consecutive knots inside $I_i$ give a B-spline in $V$ that is zero outside $I_i$. So $V$ contains a space $W_i$ of dimension at least $(k_i-s)_+$ of functions that live on $I_i$. These spaces are orthogonal, so
$K_V\ge\sum_iK_{W_i}$, and $\int K_{W_i}f\ge c_i\dim W_i$. Also $\int(Pf)^2\le\int f^2$. $\square$

### Theorem 2, upper bounds

Put $m$ cells on each side of $x_0$, with knots at distances proportional to $(j/m)^\kappa$ for some $\kappa\ge1$. If a side is missing, leave it out. The $j$-th cell has distance about $(j/m)^\kappa$ and length about $h_j=j^{\kappa-1}m^{-\kappa}$, and neighbouring lengths have bounded ratios.

*Bias.* Treat the terms of $f$ separately. A function in $H^s$ gives at most $C\max h_j^{2s}\le Cm^{-2s}$ by Lemma 1. Take a term of order $a$. Its $s$-th derivative at distance $t$ is at most $Ct^{a-s}$. For $j>s+1$ Lemma 1 gives
$$Ch_j^{2s+1}\Bigl(\frac jm\Bigr)^{2\kappa(a-s)}=Cm^{-\kappa(1+2a)}\,j^{\kappa(1+2a)-2s-1}.$$
The first cells have distance at most $Cm^{-\kappa}$ and give $\int_0^{Cm^{-\kappa}}t^{2a}dt\le Cm^{-\kappa(1+2a)}$. So the bias is at most
$$C\bigl(m^{-2s}+m^{-\kappa(1+2a)}\bigr),\quad\text{with a factor }\log m\text{ if }\kappa(1+2a)=2s.$$

*Noise.* By Lemma 1 it is at most $\frac Cn\sum_j\frac1{h_j}\int_{I_j}f\le\frac Cn\sum_j\bigl(1+(j/m)^{\kappa a}\bigr)$. So it is at most
$$\frac Cn\bigl(m+m^{-\kappa a}\bigr),\quad\text{with a factor }\log m\text{ if }\kappa a=-1.$$

*Equal knots* have the same bounds as $\kappa=1$, though $x_0$ need not be a knot: bias at most $Cm^{-(1+2a)}$ and noise at most $Cm/n$. Take $m$ of the order $n^{1/(2+2a)}$.

*The rule* has $\kappa=\frac{2s+1}{1+a}$ and $m$ of the order $n^{1/(2s+1)}$. Here $\kappa(1+2a)>2s$ and $\kappa a>-1$ are both the same as $a>-\frac1{2s+2}$. In that case the bias is at most $Cm^{-2s}$ and the noise at most $Cm/n$. At equality both have the logarithm. If $a<-\frac1{2s+2}$, put
$\delta=m^{-\kappa}$, which has the order $n^{-1/(1+a)}$. Then the bias is at most $C\delta^{1+2a}$, and the noise at most $C\delta^a/n$, which has the same order. $\square$

### Theorem 2, lower bounds

**Equal knots.** Away from $x_0$ the density is continuous, so $f\ge c$ on some interval. By Lemma 3 the noise is at least $(cm-C)/n$.

*The bias is at least $cm^{-(1+2a)}$.* Let $h=1/m$ and look at the cells within distance $h$ of $x_0$. In the unit $h$ the knots there have distance one. The singular part is $h^a\phi$, where $\phi(t)=A_-(-t)_+^a+A_+t_+^a$. The distance in $L^2(-1,1)$ from $\phi$ to splines
with knots in $\delta+\mathbb Z$ has a positive lower bound over $\delta\in[0,1]$. Otherwise splines with such knots would tend to $\phi$ in $L^2$. Their knots do not merge, so $\phi$ would itself be such a spline. Then $a$ is an integer, $\phi$ has a jump in its derivative number $a$, and a spline can have this only if
$a=s-1$, the excluded case. At an end of the interval there is one cell, and $\phi=t^a$ with $a$ not an integer is not a polynomial. So the squared distance to the singular part is at least $ch^{1+2a}$. The function $g$ is within $o(h^{a+1/2})$ of a polynomial in $L^2$ there, so it does not matter.
For the finitely many small $m$ the bias is positive, since $f\notin V$.

Together the loss is at least $cm^{-(1+2a)}+(cm-C)/n$, and the minimum over $m$ has the order claimed.

**Free knots, the exponent $\frac{2s}{2s+1}$.** Where $f=0$ on a set of positive measure, $f^{(s)}=0$ almost everywhere on that set. So $f^{(s)}\ne0$ on a set of positive measure where $f>0$. Take a small interval $I$ around a Lebesgue point of $f^{(s)}$ there, in the $L^2$ sense, with $f\ge c$ on $I$. Lemma 2 applies with a constant $\psi$.
If $I$ has $k$ knots inside, the loss is at least $c(k+1)^{-2s}+(c(k-s)_+-C)/n\ge cn^{-2s/(2s+1)}$ for large $n$.

**Free knots at a pole.** Let $a<0$ and $A_+>0$, the other side being the same. Put $\delta=n^{-1/(1+a)}$ and $I=(x_0,x_0+\delta)$.

* If $I$ has at most $s$ knots inside, there are at most $s+1$ pieces on it. By Lemma 2 on the right half of $I$, with $\psi$ the $s$-th derivative of $A_+(x-x_0)^a$, the bias is at least $c\delta^{2(a-s)}\delta^{2s+1}=c\delta^{1+2a}$.
* If it has more, there is a B-spline in $V$ on $I$, where $f\ge c\delta^a$. By Lemma 3 the noise is at least $(c\delta^a-C)/n$, which has the order $\delta^{1+2a}$.

So the loss is at least $cn^{-(1+2a)/(1+a)}$.

**The logarithm at $a=-\frac1{2s+2}$.** Let $I_i$ be the points with distance between $2^{-i-1}$ and $2^{-i}$ from $x_0$ on the side with $A_+>0$, and $k_i$ the number of knots inside. For large $i$ Lemmas 2 and 3 give a loss of at least
$$\sum_i\Bigl(c(k_i+1)^{-2s}\,2^{-i(1+2a)}+\frac cn(k_i-s)_+2^{-ia}\Bigr)-\frac Cn.$$
Each term is at least a constant times $2^{-i(1+2a)/(2s+1)}\,(2^{-ia}/n)^{2s/(2s+1)}$, as long as $n2^{-i(1+a)}$ is large. For this $a$ the powers of two cancel, since $1+2a+2sa=0$. So each term is at least $cn^{-2s/(2s+1)}$, and there are at least $c\log n$ of them. $\square$

*In Lemma 2 the part $e=g^{(s)}$ is small enough near $x_0$:* a term with exponent $a'>a$ has a derivative of smaller order, and a function in $H^s$ has $\int_{I_i}|g^{(s)}|^2\to0$, while $d^2u$ is at least of the order $2^{-i(1+2a-2s)}\to\infty$.

### Theorem 3

Let $h=1/m$ and let $\delta h$ be the distance from $x_0$ to the nearest knot, so $\delta$ is the distance from $mx_0$ to the nearest integer. Write $f=g+A(x-x_0)_+^{s-1}$ with $g\in H^s$.

**Lower bound.** It is enough to find the bias when $V$ gets one more function $\psi=(x-x_0)_+^{s-1}$, since this only lowers it. It is then the squared distance from $g$ to $V+\operatorname{span}\psi$, which is
$$\|g-Pg\|^2-\Bigl(\int(g-Pg)\,w\Bigr)^2,\qquad w=\frac{\psi-P\psi}{\|\psi-P\psi\|},$$
or $\|g-Pg\|^2$ if $\psi\in V$. We show that the last square is $o(h^{2s})$.

* *$P$ decays.* For equal knots, if $v$ is zero outside some cells, then $Pv$ has norm at most $Ce^{-ck}\|v\|$ more than $k$ cells away from them. This is a standard fact, since the inverse of a banded matrix with bounded condition number decays like this.
* *$w$ is concentrated at $x_0$.* The function $\psi-Q\psi$ is zero more than $s+1$ cells from $x_0$. Its norm is at most $C\|\psi-P\psi\|$, since $\psi-Q\psi=(1-Q)(\psi-P\psi)$. And $\psi-P\psi=(1-P)(\psi-Q\psi)$. So for each $\eta>0$ there is a $K$, the same for all $m$, such that $w$ has norm at most $\eta$ outside the $K$ cells around $x_0$.
* *$g-Pg$ is small there.* We have $g-Pg=(1-P)(g-Qg)$, and on each cell $g-Qg$ has norm at most $Ch^s$ times that of $g^{(s)}$ on the cells nearby. By the decay, $g-Pg$ has norm $o(h^s)$ on the $K$ cells, because $\int|g^{(s)}|^2$ over a shrinking interval tends to zero.

The norm of $g-Pg$ is at most $Ch^s$ in all, and $\eta$ is arbitrary. So the last square is $o(h^{2s})$, and the bias is at least that of $g$ up to $o(h^{2s})$. The noise has the same limit as in Theorem 1. So the limit cannot be below $C_sR_s^{1/(2s+1)}$.

**Upper bound, $s\ge2$.** Let $b$ be the knot nearest to $x_0$. The function $(x-x_0)_+^{s-1}-(x-b)_+^{s-1}$ has at distance $t>h$ to the right of $b$ the form of $(b-x_0)(s-1)(x-b)_+^{s-2}$ plus terms with higher powers of $b-x_0$.
Lemma 1 therefore gives $\psi$ a distance of at most $C\delta h\cdot h^{s-2}\cdot h^{1/2}=C\delta h^{s-1/2}$ from $V$. This is $o(h^s)$ if $\delta=o(m^{-1/2})$. Then the bias is that of $g$ up to $o(h^{2s})$. So we need an $m$ with this property close to the best number $m_*$ for $g$, where close means $m/m_*\to1$.

* *Rational $x_0=\frac pq$.* Take $m$ a multiple of $q$. Then $\delta=0$. This works for $s=1$ too.
* *Irrational $x_0$.* Let $\frac{p_k}{q_k}$ be the continued fraction approximations, so $|x_0-\frac{p_k}{q_k}|<\frac1{q_kq_{k+1}}$. Among any $q_k$ consecutive $m$, some $mx_0$ is within $\frac2{q_k}$ of an integer, since $j\frac{p_k}{q_k}$ takes every multiple of $\frac1{q_k}$ modulo one. Let $L=\eta m_*$ and
  $q_k\le L<q_{k+1}$. The condition on $x_0$ gives $q_{k+1}\le Cq_k^{2-\varepsilon}$, so $\frac2{q_k}\le CL^{-1/(2-\varepsilon)}=o(m_*^{-1/2})$. Hence there is a good $m$ between $m_*$ and $(1+\eta)m_*$. Let $\eta\to0$.

Almost every $x_0$ meets the condition by Khinchin's theorem, and algebraic numbers do by Roth's theorem.

**Upper bound, $s=1$.** The cell with the jump adds at most $C\delta h$ to the bias, up to terms of order $h^2$. Let $M=n^{1/3}$, $q_k\le M<q_{k+1}$ and $\rho=q_{k+1}/q_k$.

* A multiple $m$ of $q_k$ between $M$ and $2M$ has $\delta h\le|x_0-\frac{p_k}{q_k}|<\frac1{q_kq_{k+1}}=\frac\rho{q_{k+1}^2}$.
* And $m=q_{k+1}$ has $\delta h<\frac1{q_{k+1}^2}$ and noise at most $\frac{q_{k+1}}n$.

With $y=q_{k+1}/M\ge1$ the better of the two has loss at most $Cn^{-2/3}\bigl(1+\min\{\rho y^{-2},y\}\bigr)\le Cn^{-2/3}(1+\rho^{1/3})$. If the terms of the continued fraction are bounded, so is $\rho$. For almost all $x_0$ we have $\rho\le C(\log q_k)^{1+\varepsilon}$ by Khinchin's theorem. $\square$

## What is open

* **The constant at singular points.** For $a>-\frac1{2s+2}$ we have $J_s<\infty$, and free knots should have the limit $C_sJ_s$. **Conjecture** for $s\ge2$. For $s=1$ compare [Theorem 8.1](https://github.com/JonasMoss/phorogram/blob/main/oracle/survey.md#8-rough-densities), which is for bins chosen after the data.
* **All knots for $s\ge3$.** Is $C_sJ_s$ the best limit over all choices of knots?
* **Lean.** For $s\ge2$ and $f\in H^s$ only the order $n^{-2s/(2s+1)}$ is in Lean, for equal knots and for the best ones ([Theorem 1 (a) on hindsight](hindsight.md#1-the-rate-does-not-change)). The constants are not. Theorem 2 needs only Lemmas 1 to 3. Lemmas 2 and 3 are short, and Lemma 1 needs the B-spline basis.

What changes if the knots may depend on the sample is in [the next entry](hindsight.md).

## Earlier work

* **Agarwal and Studden** ([1980](https://doi.org/10.1214/aos/1176345203)), Theorem 3.1, have the limit behind Theorem 1 for regression, with the same $b_s$, for $f^{(s)}$ continuous. They also choose design, knots and number together.
* **Huang and Studden** (1990) have the knot density for density estimation, see the [comparison](paper/prior-art.md).
* **Approximation without noise.** The knot density $|f^{(s)}|^{2/(2s+1)}$ is classical: Burchard and Hale (1975), Barrow and Smith (1978), [Pence (1987)](https://doi.org/10.1016/0021-9045(87)90109-2). Knots at $(j/m)^\kappa$ for functions like $x^a$ are also standard there. We have not traced who was first.
* We did not search for Theorems 2 and 3 in particular.
