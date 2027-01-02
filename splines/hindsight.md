# Choosing the knots after seeing the data

*Written by an AI agent. Another AI agent refereed the proofs, apart from those of Theorem 1 (a) and Proposition 3, which are in Lean, and its objections are worked in, but it has not reread the repairs. No human has read this. The literature check was a short search, so nothing here is claimed to be new.*

## The answer

Estimate a density $f$ on $[0,1]$ by least squares with a spline of order $s$ (degree $s-1$). Suppose the knots may depend on the sample and on $f$, so an oracle picks the knots that are best for this very sample.
How much better is that than the [best knots fixed before the data](knots.md)?

* **Only by a constant factor.** The rate stays the same for every degree, also at poles, jumps and kinks.
* **The factor is smaller for higher degree and for smoother pieces:** about 3.7 for histograms, 2.4 for separate lines, 2.0 for separate quadratics and 1.5 for continuous lines.
* **The loss has a limit** of the same form as before the data, $C^*J_s\,n^{-2s/(2s+1)}$. We can prove this for separate pieces of any degree and for continuous lines.
* **About $n^{1/(2s+1)}$ knots are enough, as before the data.** For lines, about 0.45 per natural length come within 2 percent of the best known. That is 1.3 to 1.5 times as many as before the data. Histograms need three times as many.

| | Result | Status |
|:--|:--|:--|
| [Theorem 1 (a)](#1-the-rate-does-not-change) | For $f\in H^s$ the oracle and the best knots fixed before the data both have the order $n^{-2s/(2s+1)}$ | Lean |
| [Theorem 1 (b)](#1-the-rate-does-not-change) | At a singular point too they have the same order | Paper |
| [Theorem 2](#2-the-limit) | The limit $C^*J_s$ | Paper |
| [The constants](#2-the-limit) | The factors above | Simulation |
| [Proposition 3](#continuous-pieces-can-copy-separate-ones) | Smooth splines are at least as good as separate pieces | Lean |
| [Theorem 4](#3-how-many-knots) | The order of the number of knots | Paper |
| [Section 4](#4-a-fixed-list-of-allowed-knots) | A fixed list of allowed knots | Simulation |

For $s=1$ most of this is in **Lean**, see [the best partition](https://github.com/JonasMoss/phorogram/blob/main/oracle/entries/oracle-loss.md).

This is a benchmark and not an estimator, since it uses $f$. A rule that sees only the sample can match it in the limit, see [learning the knots](learning.md).

## Setting

* A **family** is one of these. *Separate pieces* of order $s$: polynomials of degree below $s$ on each cell, with no condition at the cuts. *Smooth splines* of order $s$: the same with $s-2$ continuous derivatives.
  For $s=1$ both are histograms. For $s=2$ we say separate and continuous lines.
* $V$ is the space for given knots, $P$ the projection on $V$, and $\hat g$ the least squares fit. So $\int\hat g\,v=\frac1n\sum v(X_i)$ for $v\in V$. The loss is $L=\int(\hat g-f)^2$.
* $L_*$ is the infimum of $L$ over all finite sets of knots, for the given sample.
* The noise is $\xi=dF_n-f\,dx$, so $\int v\,\xi=\frac1n\sum v(X_i)-\int vf$.
* $J_s=\int(f^s|f^{(s)}|)^{2/(2s+1)}$, and the natural length is $\ell=(f/(nf^{(s)2}))^{1/(2s+1)}$, as in [knots](knots.md#1-one-formula). At a singular point, $f^{(s)}$ means the derivative away from it.

For fixed knots, $\hat g-f=P\xi-(f-Pf)$, and the two parts are orthogonal. So
$$L=\int(f-Pf)^2+\|P\xi\|^2,\qquad \|P\xi\|=\sup_{v\in V,\,\|v\|=1}\int v\,\xi. \tag{1}$$
More knots never raise the first term, the **bias**, and never lower the second, the **noise**. Hindsight gains by putting knots where they catch little noise.

## 1. The rate does not change

> **Theorem 1.** *Take separate pieces or smooth splines of any order $s\ge1$.*
>
> **(a)** (**Lean**, [`separate_order` and `smooth_order`](../oracle/lean/SplineRule/Upper.lean)) *Let $f\in H^s$ be a density that is not a polynomial of degree below $s$. Let $\mathcal V$ be the family, for all finite sets of knots in $(0,1)$, and $L_V$ the loss of the fit in $V$. Then there are $c,C>0$ that depend on $f$ and $s$, with*
> $$c\,n^{-\frac{2s}{2s+1}}\le\mathbb EL_*\le\inf_{V\in\mathcal V}\mathbb EL_V\le C\,n^{-\frac{2s}{2s+1}}\qquad\text{for all large }n.$$
> *Equal knots reach the last bound, for both families* ([`equal_upper`](../oracle/lean/SplineRule/Upper.lean)).
>
> **(b)** (**Paper**) *Let $f$ have one [singular point](knots.md#singular-points), be in $H^s$ away from it, and have $f^{(s)}$ not zero almost everywhere. Then $\mathbb EL_*$ has the same order as the mean loss of the best knots fixed before the data:*
> $$n^{-\frac{2s}{2s+1}},\qquad n^{-\frac{2s}{2s+1}}\log n\ \text{ at }a=-\tfrac1{2s+2},\qquad n^{-\frac{1+2a}{1+a}}\ \text{ at a pole with }a<-\tfrac1{2s+2}.$$

*Idea.* If the loss on an interval is very small, there are many knots, since a long gap has a large bias. At every knot the fit has to follow the data. Then the noise, integrated $s$ times, is close to a polynomial at a dense set of points. But it looks like
an integrated Brownian motion, which is not a polynomial. So each natural length costs at least a constant times $f/n$, whatever the knots. For (a) one fixed test function is enough to see this. ([Proof of (a)](#proof-of-theorem-1-a), [proof of (b)](#proof-of-theorem-1-b))

**Places first, hindsight second.** Where equal knots lose the rate, well placed knots before the data win all of it back. Hindsight then adds only a constant.

## 2. The limit

**The local model.** Measure length in natural lengths and loss in units of $f/n$. Then every density looks alike in a small interval: the target is $\tau(x)=x^s/s!$ and the noise is white noise $dW$. On $[0,T]$ a space $V$ costs
$$\|\tau-P\tau\|^2+\|P\,dW\|^2 .$$
Let $c(T)$ be the least cost over all knots in $(0,T)$. It is random. Put
$$C^*=\lim_{T\to\infty}\frac{\mathbb Ec(T)}T .$$
The limit exists, because blocks can be put side by side. $C^*$ depends on the family and on nothing else.

> **Theorem 2** (**Paper**). *Take separate pieces of any order $s$, or continuous lines. Let $f\in H^s$ be a density that is not a polynomial of degree below $s$. Then*
> $$n^{2s/(2s+1)}\,\mathbb EL_*\to C^*J_s,\qquad 0<C^*<\infty.$$
> *This also holds if $f$ has one singular point of order $a>-\frac1{2s+2}$, so a weak pole, jump, kink or zero, and is otherwise in $H^s$ with $f^{(s)}$ not zero almost everywhere.*

*Idea.* Cut $[0,1]$ into blocks of $T$ natural lengths. From above, use the best knots in each block. From below, a block costs at least what it would cost if the knots next to its ends were free of noise. For separate pieces and for lines this changes the cost by less than $T$ in order. ([Proof](#proof-of-theorem-2))

For smooth splines with $s\ge3$ we have $C^*$ only as an upper bound. The lower bound has some positive constant. That the two agree is a **Conjecture**.

**The constants** ([simulation](explore/hindsight/results.md) of the local model, with exact dynamic programming except in the last row):

| | Before the data | Hindsight, $C^*$ | Ratio | Worth in sample size |
|:--|--:|--:|--:|--:|
| Histogram | 0.825 | 0.221 (0.001) | 3.7 | 7.2 |
| Separate lines | 0.770 | 0.324 (0.001) | 2.4 | 3.0 |
| Separate quadratics | 0.745 | 0.381 (0.001) | 2.0 | 2.2 |
| Continuous lines | 0.442 | at most 0.288 (0.002) | 1.5 | 1.7 |

* *Worth in sample size* is the ratio to the power $\frac{2s+1}{2s}$: before the data one needs that many times as many observations for the same loss.
* The natural length depends on $s$, so constants can be compared across rows only for the two kinds of lines. There, continuity lowers the loss by 43 percent before the data, and by about 11 percent with hindsight.
* The search for continuous lines may miss the best knots. So $C^*$ may be a little lower.

**How soon?** Separate lines on real samples, with $f$ known and cuts on a fine grid ([code](sim/hindsight/limit.cpp), [output](sim/hindsight/limit-ratio.txt)). The table has the mean loss divided by $0.324\,J_2\,n^{-4/5}$, with standard errors between 0.02 and 0.07:

| $f$ | $n=10^3$ | $10^4$ | $10^5$ | $10^6$ |
|:--|--:|--:|--:|--:|
| Beta(4,4) | 0.66 | 0.82 | 0.96 | 1.04 |
| $3x^2$ | 0.94 | 0.94 | 0.92 | 1.03 |
| Kink, $\propto e^{-4\lvert x-1/2\rvert}$ | 0.98 | 1.00 | 1.05 | 1.08 |

The grid raises the loss a little. For the kink at $n=10^6$ the ratio falls from 1.10 to 1.05 when the grid is four times finer.

**An explicit bound.** For separate lines $C^*>0.0429$ (**Paper**, from a constant in **Lean**). *Proof.* The noise is at least that of the histogram on the same cells. And $h^4\ge\mu h^2-\frac{\mu^2}4$ for every $\mu>0$. So the cost of a partition is at least that of a histogram with bias $\frac{\mu h^3}{720}$ per cell, less
$\frac{\mu^2}{2880}T$. The histogram constant exceeds $0.11826$ ([`sharpC_between`](https://github.com/JonasMoss/phorogram/blob/main/oracle/lean/BrownianRange/Main.lean)). By scaling $C^*\ge(\frac\mu{60})^{1/3}\cdot0.11826-\frac{\mu^2}{2880}$. Take the best $\mu$. $\square$

### Continuous pieces can copy separate ones

> **Proposition 3** (**Lean**, [`smooth_copies`](../oracle/lean/SplineRule/Copy.lean)). *Let $s\ge1$ and $f\in L^2$, and take any sample in $[0,1)$. Given separate pieces of order $s$ with $K-1$ cuts in $(0,1)$ and any $\varepsilon>0$, some smooth spline of order $s$ with at most $s(K-1)$ knots has a loss less than $\varepsilon$ above theirs.*
>
> *So at every sample the oracle for smooth splines is at least as good as the one for separate pieces* ([`smooth_best_le`](../oracle/lean/SplineRule/Copy.lean)).

*Proof.* Replace each cut $z$ by the knots $z-j\eta$, $j=0,\dots,s-1$. Let $A$ be the matrix with entries $j^k$, $j,k<s$. It is invertible. Put
$$D_k(x)=\eta^{-k}\sum_{j<s}(A^{-1})_{kj}\,(x-z+j\eta)_+^{s-1}.$$
Here $t_+^{s-1}$ is $t^{s-1}$ for $t\ge0$ and 0 for $t<0$, also for $s=1$. These $s$ functions span the same space as the $s$ truncated powers. By the binomial theorem $D_k(x)=\binom{s-1}k(x-z)^{s-1-k}$ exactly for $x\ge z$. To the left, $D_k$ is zero up to $z-(s-1)\eta$, and bounded in between.
So as $\eta\to0$, a basis of the smooth space tends to a basis of the space of separate pieces, at every point and boundedly. Then the Gram matrices and the sums over the sample converge, and with them the fits and the losses ([`cluster_tendsto`](../oracle/lean/SplineRule/Copy.lean)).
The knots come from the left because an observation at a cut belongs to the cell on its right. $\square$

So smoothness does not restrict an oracle that has enough knots. It only adds cheaper kinds of knots. In particular $C^*$ for smooth splines is at most $C^*$ for separate pieces (**Paper**). The best smooth spline for a sample need not exist, because two knots may want to merge.

## 3. How many knots

> **Theorem 4** (**Paper**). *Take the families and densities of Theorem 2. Let $L_K$ be the least loss with at most $K$ knots.*
>
> 1. *For every $\eta>0$ there is a $\kappa$ such that $\mathbb EL_K\le(1+\eta)\,\mathbb EL_*$ for large $n$ if $K\ge\kappa\,n^{1/(2s+1)}$.*
> 2. *If $K_n/n^{1/(2s+1)}\to0$, then $\mathbb EL_{K_n}/\mathbb EL_*\to\infty$.*

For a step function and $s=1$ this would be false: one cut per jump is enough. Here $f^{(s)}=0$ away from the jumps, so it is excluded.

*Proof.* Part 1 is the upper bound in the [proof of Theorem 2](#proof-of-theorem-2), which uses boundedly many knots in each block. Part 2: by [Lemma 2 of knots](knots.md#three-lemmas) the bias alone is at least $cK^{-2s}$. $\square$

**In numbers** (Simulation). Knots per natural length:

| | Best before the data | Within 1 to 2 percent, hindsight | Best, hindsight |
|:--|--:|--:|:--|
| Histogram | 0.55 | 1.7 | no bound, [order $n^{2/3}$ bins in all](https://github.com/JonasMoss/phorogram/blob/main/oracle/entries/best-partition.md) |
| Separate lines | 0.31 | 0.45 | about 0.6 |
| Separate quadratics | 0.21 | 0.27 | about 0.3 |
| Continuous lines | 0.35 | 0.45 | about 0.6 |

The loss in the local model if the number is limited:

| Knots per natural length | 0.25 | 0.31 | 0.35 | 0.40 | 0.45 | 0.50 |
|:--|--:|--:|--:|--:|--:|--:|
| Separate lines | 0.586 | 0.408 | 0.364 | 0.340 | 0.330 | 0.326 |
| Continuous lines, upper bounds | 0.543 | 0.366 | 0.320 | 0.300 | 0.292 | 0.289 |

**With the same number of knots as before the data, hindsight already has most of its gain.** What counts is where the knots are.

**Why histograms differ.** A new cut in a histogram costs no noise if one random function is zero there, and a path like Brownian motion has very many zeros close together. For separate pieces of order $s$, $s$ functions have to be zero at once, and near a given cut this does not happen again. So the long lists of nearly
free cuts are special to $s=1$.

**Open.** Does a finite number of knots per natural length reach $C^*$ exactly? For separate lines this is a **Conjecture**. In the simulation the best number still grows, from 0.56 to 0.62 as the grid gets 16 times finer. The extra knots are worth almost nothing: a price of $0.03$ per cell holds the number at $0.52$ and raises the loss by $0.001$.

## 4. A fixed list of allowed knots

Suppose the knots must come from an equally spaced list with $r$ places per natural length, made before the data. How much is lost? (**Simulation**, in the local model; the excess is over $C^*$.)

| $r$ | 1 | 4 | 16 |
|:--|--:|--:|--:|
| Histogram | 156% | 61% | 26% |
| Separate lines | 64% | 24% | 10% |
| Separate quadratics | 38% | 15% | 6% |
| Continuous lines | 19% | 4% | 0%, by definition |

For continuous lines the value at $r=16$ is the one we use for $C^*$, and the other entries have errors of about 2 points. Paired runs suggest about 2% at $r=4$.

**Continuous lines hardly notice the list.** Four places per natural length cost only a few percent. The reason is how the loss changes when a knot moves by $\delta$. If the fit jumps at the knot, the noise changes like Brownian motion, by about $\sqrt\delta$. If the fit is continuous there, the change is smooth to first order.

**Conjecture.** For separate pieces the excess has the order $r^{-1/2}$, as for histograms. For continuous lines it first falls like $r^{-3/2}$. But some best knots lie in merged pairs, where the fit jumps. Hence $r^{-1/2}$ should return for very long lists, with a small constant.
The fitted exponents are 0.6 for histograms and separate lines, 0.7 for separate quadratics and 1.6 for continuous lines. The last one is from runs with a price of 0.1 per knot. Without a price the error of the search hides it.

## Proofs

Constants $c,C>0$ depend only on $s$ unless we say so. Write $\|\cdot\|_I$ for the norm in $L^2(I)$.

### Proof of Theorem 1 (a)

This is the proof in Lean. The constants depend on $f$, and no limit theorem is used. The middle inequality is clear.

**From above: equal knots.** Cut $[0,1]$ into $K$ blocks of $2s$ equal cells. By Taylor's formula
$$f(y)=p(y)+(-1)^s\int_y^1\frac{(t-y)^{s-1}}{(s-1)!}f^{(s)}(t)\,dt$$
with a polynomial $p$ of degree below $s$. In each block replace the measure $f^{(s)}dt$ by point masses at $s$ of the knots, with the same moments of order $0,\dots,s-1$. This gives a smooth spline $v$.
The kernel, as a function of $t$, is zero or a polynomial of degree below $s$ on each block that does not contain $y$. So only the block of $y$ adds to the error, and ([`exists_spline`](../oracle/lean/SplineRule/Upper.lean))
$$\int(f-v)^2\le(1+s(2s)^s)^2K^{-2s}\int(f^{(s)})^2 .$$
The mean square of the noise is at most $2s^3K/n$, as in [Proposition 6 on learning](learning.md#5-the-pilot-is-better-than-the-spline), since smooth splines are separate pieces too. Take $K$ of the order $n^{1/(2s+1)}$.

The rest is the lower bound.

**One window.** Let $[l,l+u]$ be an interval where $\mu\le f\le F$ and $f^{(s)}$ is close to a number $D\ne0$ in mean square. Cut it into $q$ intervals of length $\Lambda$, and each of these into $2s$ blocks of length $\delta$. Let $h$ be the fit and $\lambda^2=\int_l^{l+u}(h-f)^2$.

*A block without a knot.* There $h$ is a polynomial of degree below $s$, so $\lambda^2\ge B=c\,D^2\delta^{2s+1}$ ([`long_cell`](../oracle/lean/SplineRule/Window.lean)).

*A knot in every block.* Let $G$ be the $s$-fold integral of $dF_n-h\,dx$ from 0. It is zero at every knot, see [Lemma 1 on learning](learning.md#3-only-the-derivative-of-order-s-matters).

1. In each of the $q$ intervals, the first integral of $dF_n-h\,dx$ differs from its value at the start by at most $S+\sqrt u\,\lambda$, where $S$ is the largest noise $|\int_\beta^x\xi|$ from the start $\beta$ of one of them to a point $x$ in it. So $G$ is within $\Lambda^{s-1}(S+\sqrt u\,\lambda)$ of a polynomial of degree below $s$.
2. That polynomial is small at $s$ separated knots, so it is small everywhere, and so is $G$ ([`gap_small`](../oracle/lean/SplineRule/Window.lean)).
3. Let $w(x)=(x-l)^s(x-l-u)^s$ on the window and 0 outside. Integrate by parts $s$ times: $\int w\,(dF_n-h\,dx)=\pm\int G\,w^{(s)}$. This gives ([`window_bound`](../oracle/lean/SplineRule/Window.lean))
$$\Bigl|\int w\,\xi\Bigr|\le u^{2s}\bigl((1+K)\sqrt u\,\lambda+KS\bigr),\qquad K=(s+1)!\,(1+s(2s)^s).$$

*Take means.* The variable $\int w\,\xi$ does not depend on the knots, and its mean square is at least $c\,u^{4s}\cdot\mu u/n$. The intervals are short, so $S$ is small compared with $\sqrt{u/n}$ when $q$ is large: $\mathbb ES^2\le C\,\frac un\,q^{-1/2}$, from fourth moments. So first take $q$ large and then $nB$ large. Both cases are then in one bound, with the fourth moment of $\int w\,\xi$ for the first, and the mean of $\lambda^2$ is at least $c/n$ for the best knots ([`window_mean`](../oracle/lean/SplineRule/WindowMean.lean)).

**Many windows.** There is a point $x_0$ with $f(x_0)>0$ and $f^{(s)}(x_0)\ne0$ where $f^{(s)}$ is close to its value in mean square. For if $f^{(s)}=0$ almost everywhere where $f>0$, it is so everywhere, because almost everywhere on $\{f=0\}$ all derivatives are zero. Then $f$ is a polynomial. Put windows of length $u=An^{-1/(2s+1)}$ next to each other around $x_0$. At least a fixed share of them satisfy the condition on $f^{(s)}$, and there are of the order $n^{1/(2s+1)}$. Add their costs. $\square$

### Proof of Theorem 1 (b)

The order of the best fixed knots is [Theorem 2 on knots](knots.md#2-equal-against-free-knots), and $L_*$ is at most the loss of any fixed knots. For separate pieces take the same knots: the bias is not larger, and the noise still has the bound in [Lemma 1 of knots](knots.md#three-lemmas). The lower bound follows from a statement about one interval.

> **Lemma 1.** *There are $c,\varepsilon,N_0>0$ that depend only on $s$ with the following property. Let $I\subset[0,1]$ have length $u$ and let $\varphi,d>0$ satisfy $d^2u^{2s+1}=\varphi/n$. Assume $\varphi\le f\le4\varphi$ on $I$, and $f^{(s)}=\psi+e$ on $I$ where $\psi$ has one sign, $|\psi|\ge d$ and $\int_Ie^2\le\varepsilon d^2u$.
> Assume also $n\varphi u\ge N_0$ and $\varphi u\le1/N_0$. Then with probability at least $\frac12$, every choice of knots has $\int_I(\hat g-f)^2\ge c\,\varphi/n$.*

*Proof.* Let $D=\hat g-f$ and $\lambda=\|D\|_I$. Suppose $\lambda^2\le\gamma\varphi/n=\gamma d^2u^{2s+1}$ for a small $\gamma$.

*Gaps are short.* On an interval $G\subset I$ without knots, $\hat g$ is a polynomial. Lemma 2 of [knots](knots.md#three-lemmas) with one piece gives $\lambda^2\ge c\,d^2|G|^{2s+1}$ if $\int_Ge^2\le\varepsilon'd^2|G|$. For $|G|=\eta u$ this holds if $\varepsilon\le\varepsilon'\eta$. So there is no gap longer than $\eta u$, where $\eta$ is of the order $\gamma^{1/(2s+1)}$.

*The fit follows the data at the knots.* Let $x_0$ be the left end of $I$ and
$$N(x)=\int_{x_0}^x\frac{(x-y)^{s-1}}{(s-1)!}\,\xi(dy),\qquad U(x)=\int_{x_0}^x\frac{(x-y)^{s-1}}{(s-1)!}D(y)\,dy.$$
Take $s+1$ consecutive different knots in $I$. Their B-spline $B$ is in $V$ and is zero outside $I$. So $\int B\,D=\int B\,\xi$ by the definition of the fit. The two sides are, up to the same factor, the divided differences of $U$ and $N$ at these knots. So all divided differences of order $s$ of $N-U$ at consecutive knots are zero, and $N-U$ agrees at all knots in $I$ with one polynomial $p$ of degree below $s$.

*Compare sizes.* $|U|\le u^{s-1/2}\lambda\le\sqrt\gamma\,\sigma$ with $\sigma=u^{s-1}\sqrt{\varphi u/n}$, which is also the size of $N$. So $N/\sigma$ is within $\sqrt\gamma$ of a polynomial of degree below $s$ at points whose gaps are at most $\eta u$. (For $s=1$ an observation at a knot may count on either side. This changes $N/\sigma$ by at most $(n\varphi u)^{-1/2}$.)

*This is unlikely.* If the lemma were false, there would be $\gamma_i\to0$, $N_{0,i}\to\infty$ and matching $f$, $n$, $I$ for which it happens with probability at least $\frac12$. Rescale $I$ to $[0,1]$. The distribution functions of $f$ on $I$, divided by $\varphi u$, have slopes between 1 and 4. Along a subsequence they converge uniformly to some $\Lambda$. Then $N/\sigma$ converges in law, uniformly, to the
$(s-1)$-fold integral $G$ of $W(\Lambda(x))$. Choose versions that converge almost surely. Polynomials of degree below $s$ that are bounded on a dense enough set of points lie in a compact set, so with probability at least $\frac12$ the limit $G$ is a polynomial. But $W\circ\Lambda$ is almost surely not a polynomial. $\square$

**A weak singular point, $a>-\frac1{2s+2}$.** There is a set of positive measure, away from the singular point, where $f>0$ and $f^{(s)}\ne0$. Around a Lebesgue point of $f^{(s)}$ there, in the $L^2$ sense, take a small interval where $f$ is almost constant and cut it into intervals of the length $u$ in Lemma 1, with $\psi$ constant.
There are at least $cn^{1/(2s+1)}$ of them, for a $c$ that depends on $f$. At least half satisfy the condition on $e$. Each has expected loss at least $c/n$. So $\mathbb EL_*\ge cn^{-2s/(2s+1)}$.

**At a pole.** Let $A_+>0$ and let $I_\delta=(x_0+\delta,x_0+2\delta)$ with small $\delta$. There $f$ is of the order $\varphi=c\,\delta^a$, and $|f^{(s)}|$ of the order $d=c\,\delta^{a-s}$, apart from a part $e$ that is small as in [the proof there](knots.md#theorem-2-lower-bounds). Let $K=n\delta^{1+a}$, which has the order of the expected number of observations in $I_\delta$.
Lemma 1 wants $u=c\,\delta K^{-1/(2s+1)}$. This fits into $I_\delta$ about $cK^{1/(2s+1)}$ times. Since $\int_{I_\delta}e^2$ is small compared with $d^2\delta$, at least half of these intervals satisfy the condition on $e$. Also $n\varphi u\ge cK^{2s/(2s+1)}$. So if $K$ is at least some constant $K_0$, the expected loss on $I_\delta$ is at least
$$c\,K^{1/(2s+1)}\,\frac{\delta^a}n .$$

* *For $a<-\frac1{2s+2}$* take $K=K_0$. Then $\delta$ has the order $n^{-1/(1+a)}$, and the bound has the order $\delta^a/n$, which is $n^{-(1+2a)/(1+a)}$.
* *For $a=-\frac1{2s+2}$* take $\delta=2^{-i}$. The bound is $cn^{-2s/(2s+1)}$ for each $i$, since $\frac{1+a}{2s+1}+a=0$. At least $c\log n$ values of $i$ have $K\ge K_0$. Add them. $\square$

### Proof of Theorem 2

**The relaxed cost.** For knots $Z$ in $(0,T)$ let $V_0\subset V$ be the functions that are zero before the first and after the last knot. Put
$$\tilde c(T)=\inf_Z\bigl(\|\tau-P\tau\|^2+\|P_{V_0}dW\|^2\bigr).$$
So the noise next to the ends is free, and $\tilde c(T)\le c(T)$. Adding a polynomial of degree below $s$ to $\tau$ changes nothing. So blocks can be moved.

* *$\mathbb Ec(S+T)\le\mathbb Ec(S)+\mathbb Ec(T)$.* Put a full break at $S$. For continuous lines this is a limit of allowed knots, as in Proposition 3.
* *$\mathbb E\tilde c(S+T)\ge\mathbb E\tilde c(S)+\mathbb E\tilde c(T)$.* Restrict to the two blocks. The bias adds up. The spaces $V_0$ for the two blocks are orthogonal and both lie in $V_0$ for the whole interval.

So $\mathbb Ec(T)/T$ and $\mathbb E\tilde c(T)/T$ both have limits, and $\mathbb E\tilde c(T)\le TC^*\le\mathbb Ec(T)$ once the limits agree.

> **Lemma 2 (the ends do not matter).** *For separate pieces and for continuous lines, $\mathbb Ec(T+2)\le\mathbb E\tilde c(T)+o(T)$.*

*Proof.* Take $W$ on $[-1,T+1]$ and knots $Z=\{z_1<\dots<z_k\}$ in $(0,T)$ with relaxed cost at most $\tilde c(T)+1$. Use the same knots on $[-1,T+1]$, where the space is called $V'$. Let $H\ge1$ be at least the length of every cell in $[0,T]$. A cell of length $h$ has bias at least $c\,h^{2s+1}$, so we can take
$H^{2s+1}\le C(1+\tilde c(T))$, and $\mathbb EH^{2s+1}\le CT$ for $T\ge1$.

The space $V_0$ is the same for $V$ and $V'$. Let $E$ be its orthogonal complement in $V'$. Then the cost of $V'$ is its bias plus $\|P_{V_0}dW\|^2+\|P_E\,dW\|^2$. We need that the bias has grown by $o(T)$, and that the last term is $o(T)$, both in the mean.

*Brownian motion.* Let $Q$ be the supremum of $|W(x)-W(0)|/(1+|x|)^{3/4}$ and of $|W(x)-W(T)|/(1+|x-T|)^{3/4}$ over all $x$. It has all moments, and its law does not depend on $T$.

*Separate pieces.* The bias of an end cell grows from $b\,h^{2s+1}$ to $b\,(h+1)^{2s+1}$, which adds at most $CH^{2s}$. The space $E$ consists of the polynomials on the two end cells, and has dimension at most $2s$. A polynomial with norm one on a cell of length at least one is at most $C$, and has total variation at most $C$. Integrate by parts: $|\int v\,dW|\le CQH^{3/4}$.
So $\|P_EdW\|^2\le CQ^2H^{3/2}$. By Hölder's inequality the means are $O(T^{2s/(2s+1)})$ and $O(T^{3/(4s+2)})$.

*Continuous lines, the bias.* Let $v=P\tau$ on $[0,T]$ and $r=\tau-v$. For all knots, the projection on continuous lines raises the supremum norm by a factor of at most 3. To see this, let $v$ be the projection of $g$, and look at the knot, or end, where $|v|$ is largest. With $h,h'$ the cells there, orthogonality to the hat function gives $2(h+h')|v_i|\le3(h+h')\sup|g|+(h+h')|v_i|$. Apply this to $\tau$ minus its interpolant, which is at most $H^2/8$. Hence $|r|\le CH^2$. Let $v'\in V'$ agree with $v$ on $[z_1,z_k]$. On the first cell $[-1,z_1]$ continue the line of $v$ if $z_1\ge1$. Then $r$ is a quadratic polynomial with second derivative one on $[0,z_1]$, bounded by $CH^2$, so it
is at most $CH^2$ on $[-1,0]$ too. If $z_1<1$, take the line through $v(z_1)$ with the slope of $\tau$ there. Then $|\tau-v'|\le CH^2$ on a cell of length at most two. In both cases the bias grows by at most $CH^4$. The other end is the same.

*Continuous lines, the noise.* Here $V'$ has dimension $k+2$ and $V_0$ has dimension $k-2$ if $k\ge2$, so $E$ has dimension at most 4. Let $v\in E$ have norm one and values $v_i=v(z_i)$. For $1<i<k$ it is orthogonal to the hat function at $z_i$. With $h,h'$ the lengths of the cells at $z_i$ this says
$$h\,v_{i-1}+2(h+h')\,v_i+h'\,v_{i+1}=0,\qquad\text{so}\quad|v_i|\le\tfrac12\max(|v_{i-1}|,|v_{i+1}|).$$
Start at $i$ and go to the larger neighbour, again and again. The values at least double, so the walk never turns, and it ends at $1$ or $k$. Hence $|v_i|\le2^{-\min(i-1,k-i)}\max(|v_1|,|v_k|)$. The end cells have length at least one, so $|v_1|,|v_k|\le2$, and $v$ is at most 2 at $-1$ and $T+1$. Now integrate by parts, with $W-W(0)$ up to the middle knot and
$W-W(T)$ after it. The point $z_i$ is at most $iH$ from $0$. So
$$\Bigl|\int v\,dW\Bigr|\le CQ\sum_{i\ge0}2^{-i}\bigl(1+(i+1)H\bigr)^{3/4}\le CQH^{3/4},$$
and $\|P_EdW\|^2\le CQ^2H^{3/2}$ as before. For $k<2$ the space $V_0$ is zero and $V'$ has dimension at most 3, and the same bounds hold. $\square$

So $\mathbb Ec(T)/T$ and $\mathbb E\tilde c(T)/T$ have the same limit $C^*$. It is finite. It is positive by Lemma 1, whose proof works for the model without change.

> **Lemma 3 (boundedly many knots).** *For separate pieces and for continuous lines, and all $T,\varepsilon>0$, there is a $K$ such that every finite $Z\subset(0,T)$ contains a set $A$ of at most $K$ knots whose space has bias at most $\varepsilon$ more.*

*Proof.* Cut $[0,T]$ into intervals of length $\delta$. In each keep the first $j$ and the last $j$ knots, or all if there are at most $2j$.

*Separate pieces.* Take $j=1$. The new cells that are not cells of $Z$ have length at most $\delta$. Their bias is at most $CT\delta^{2s}$.

*Continuous lines.* Let $v$ and $r$ be as above, and $r_i=r(z_i)$. Here $|r|\le CT^2$. At a knot between two cells of length at most $\delta$, $r$ is orthogonal to the hat function. As before, now with a term for the curvature of $\tau$, $|r_i|\le\frac12\max(|r_{i-1}|,|r_{i+1}|)+C\delta^2$. So the numbers $(|r_i|-2C\delta^2)_+$ at least double along the walk, which shows that the $j$-th kept knots from either side have $|r_i|\le2^{2-j}CT^2+C\delta^2$.
Let $w$ agree with $v$, except that it is a line between the two middle kept knots. There $|\tau-w|\le2^{2-j}CT^2+C\delta^2$. So the bias grows by at most $CT(2^{-2j}T^4+\delta^4)$. Take $\delta$ small and $j$ large. $\square$

With fewer knots the noise does not grow, also in $V_0$. So with at most $K$ knots the infima $c$ and $\tilde c$ change by at most $\varepsilon$. This holds for every noise, not only for $dW$.

**Good blocks.** Let $\eta>0$. By Lebesgue's theorem there are finitely many disjoint intervals $G_j$ and numbers $\varphi_j,d_j>0$ with $|f/\varphi_j-1|\le\eta$ on $G_j$, and with the mean of $(f^{(s)}\mp d_j)^2$ over $G_j$ at most $\eta d_j^2$ for one of the signs, such that the integral defining $J_s$ is at most $\eta$ outside their union $G$. Put $u_j=(\varphi_j/(nd_j^2))^{1/(2s+1)}$ and cut $G_j$ into blocks of length $Tu_j$. A block is *good*
if the mean of $(f^{(s)}\mp d_j)^2$ over it is at most $\sqrt\eta\,d_j^2$. All but a share $\sqrt\eta$ of them are good.

Rescale a good block to $[0,T]$, and divide the loss by $\varphi_j/n$. Then $f$ becomes a polynomial of degree below $s$ plus $\pm\tau$ plus an error of norm at most $C_T\eta^{1/4}$. The mass of $\xi$ on $[0,x]$, in the new units, converges in law to $W(x)$, uniformly in $x$, as $n\to\infty$ and then $\eta\to0$.

**Lower bound.** Take any knots. On a block $I$ the function $D=\hat g-f$ satisfies $\int Dv=\int v\,\xi$ for the functions $v\in V_0$ that belong to the knots in $I$. And $\hat g$ on $I$ is in the space $V_I$ of restrictions. So the part of $D$ in $V_0$ is $P_{V_0}\xi$, and the part orthogonal to $V_I$ is that of $-f$. These are orthogonal, and
$$\int_ID^2\ge\operatorname{dist}_I(f,V_I)^2+\|P_{V_0}\xi\|^2 .$$
This is the relaxed cost of the block, for the sample. By Lemma 3 it is enough to take at most $K$ knots, up to an error $\varepsilon$. We claim that in the limit the infimum is at least $\tilde c(T)$ in law.

Choose versions for which the noise converges almost surely, and nearly best knots $Z_n$ with at most $K$ elements. A subsequence converges to $Z\subset[0,T]$, where knots may have merged. The best approximations to $\tau$ converge to functions in the space of $Z$, where a knot counts as often as knots have merged there, but at most $s$ times. So the limit of the bias is at least that of $Z$. Each B-spline of $Z$ is a limit in $L^1$ of
B-splines $v_n$ of $Z_n$ with bounded variation. So the measures $dv_n$ converge weakly, and $\int v_n\xi=-\int\xi([0,x])\,dv_n(x)$ converges, since $W$ is continuous. B-splines whose support shrinks to a point are left out, which only lowers the noise. So the limit of the noise is at least that of $Z$. The cost of a $Z$ with merged knots is a limit of costs of sets without, hence at least $\tilde c(T)$.

By Fatou's lemma the expected loss on a good block is at least $(\mathbb E\tilde c(T)-o(1))\,\varphi_j/n$. Add the blocks. Their number in $G_j$ is $|G_j|/(Tu_j)$, and $\varphi_j/(nu_j)=n^{-2s/(2s+1)}(\varphi_j^sd_j)^{2/(2s+1)}$. So
$$\liminf n^{2s/(2s+1)}\,\mathbb EL_*\ge\frac{\mathbb E\tilde c(T)-o(1)}T\,(J_s-o(1))\qquad\text{as }\eta,\varepsilon\to0.$$
Let $T\to\infty$. This did not use what $f$ is like outside $G$.

**Upper bound.** Put full breaks at the ends of all good blocks. Inside a good block take the best of a finite list of knot sets for this sample. The losses for the sets in the list converge jointly in law to those in the model, with bounded second moments. So the mean of the least one converges. As the list grows, the limit decreases to $\mathbb Ec(T)$, since the cost is continuous in the knots. So the good blocks contribute at most
$\frac{\mathbb Ec(T)+o(1)}T(J_s+o(1))\,n^{-2s/(2s+1)}$.

*Bad blocks.* Let $T$ be an integer, and cut each bad block in $G_j$ into $T$ cells of length $u_j$, with separate pieces. The bad blocks are at most a share $\sqrt\eta$ of all, and $\int|f^{(s)}|^2$ over them is at most $C\sqrt\eta\,d_j^2|G_j|$. So their bias is at most $C\sqrt\eta\,u_j^{2s}d_j^2|G_j|$ and their noise at most
$C\sqrt\eta\,\frac{|G_j|}{u_j}\frac{\varphi_j}n$. Both are $O(\sqrt\eta)$ times the share of $G_j$ in $J_s\,n^{-2s/(2s+1)}$. The piece left over at the end of $G_j$ is one more such block, which does not matter as $n\to\infty$.

*Outside $G$*, which does not depend on $n$, take separate pieces on equal cells, with a density of cells $n^{1/(2s+1)}q$ where $q>0$ is constant on finitely many intervals. The mean loss there, times $n^{2s/(2s+1)}$, has a limit of at most $C\int(|f^{(s)}|^2q^{-2s}+fq)$. The best step function $q$ makes this at most $C\int(f^s|f^{(s)}|)^{2/(2s+1)}+\eta$, which is $o(1)$ as $\eta\to0$.

With Proposition 3 the breaks are allowed for continuous lines too. Each block has boundedly many knots, which gives Theorem 4, part 1.

**A singular point with $a>-\frac1{2s+2}$.** The lower bound holds as it stands. For the upper bound put breaks at distance $\epsilon$ from $x_0$, and use the above outside. Inside use $m$ graded cells on each side with [the rule](knots.md#singular-points), scaled to length $\epsilon$. By the same computation the bias is at most $C(\epsilon^{1+2a}+\epsilon^{2s})\,m^{-2s}$ and the noise at most
$C\epsilon^{\min(a,0)}\frac mn$. Take $m=\epsilon^\gamma n^{1/(2s+1)}$ with $\gamma>\max(-a,0)$ and $2s\gamma<1+2a$. Such a $\gamma$ exists exactly because $a>-\frac1{2s+2}$. Then $n^{2s/(2s+1)}$ times the mean loss inside is at most $C\epsilon^{\gamma'}$ with $\gamma'>0$. Let $\epsilon\to0$. $\square$

## What is open

* **Smooth splines with $s\ge3$.** Theorem 2 needs Lemmas 2 and 3 for them. The bounds for continuous lines rest on the factor $\frac12$ in the recursion, and for $s\ge3$ one needs the decay of B-spline coefficients for all knots.
* **Hindsight helps strictly.** That $C^*$ is smaller than the constant before the data is **Simulation** here. For histograms it follows from constants in Lean.
* **The exact best number of knots**, and whether a finite number per natural length reaches $C^*$.
* **The excess for a list of allowed knots**: the exponents $\frac12$ and $\frac32$.
* **Lean.** For $s\ge2$ only Theorem 1 (a) and Proposition 3 are done. Next would be the explicit bound for separate lines, which needs only the histogram constant.

## Earlier work

For histograms see [the best partition](https://github.com/JonasMoss/phorogram/blob/main/oracle/entries/oracle-loss.md). Shen, Han and Han ([2020](https://arxiv.org/abs/2004.10922)) have the minimax price of free knots, which is another question: there the knots must be found from the sample.
A short search found no result on knots chosen with both the sample and $f$ known for degree one or more. We did not search for the limit in Theorem 2 in particular.
