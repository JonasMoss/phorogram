# The view from nonlinear approximation and wavelets

*Written by an AI agent. No human has read this. A second AI agent [refereed](../reviews/approximation-referee.md) payoff 1, sections 3 and 4, and the limit in payoff 2. The coordinating AI agent checked payoffs 2 and 3.*

## The answer

**Before the data** our problem is nonlinear approximation by step functions, with a price per step. The reduction is exact up to $O(\frac1n)$, and Theorem 2.1 follows from a theorem of Burchard and Hale of 1975. The smoothness we need is the largest that steps can use. That is why there is a limit, and why Besov spaces do not fit.

**For rules** the right object is approximation by *trees*. In white noise, and for classes that are rich enough, the worst risk of the best estimator is within constants the worst cost of a tree. For single densities this is false.

**After the data** the theory has no counterpart for $C$. So this view should frame section 8 of the survey and not replace the opening.

Notation is as in the survey. $b_I$ is the Haar coefficient of $f$ on $I$, and $B_I^2=\int_I(f-\bar f_I)^2$.

## 1. Before the data: approximation with a price

The mean loss of fixed bins is exactly
$$\sum_I\Bigl(B_I^2+\frac{\bar f_I}n\Bigr)-\frac1n\sum_I\frac{p_I^2}{|I|},\qquad p_I=\int_If,$$
and the last term is at most $\frac1n\int f^2$. So for $f\in L^2$ the best fixed bins solve, up to $O(\frac1n)$, the problem of the best steps with the price $\bar f_I/n$ for the step on $I$. The local price turns $\int|f'|^{2/3}$ into $\int(f|f'|)^{2/3}$. So $f^2$ comes from squared error and Poisson noise together.

**Is a local price known?** For wavelet terms, yes. Restricted approximation counts terms with a weight ([Cohen, DeVore and Hochmuth 2000](https://doi.org/10.1007/s003659910004), not read; [Hernández and Vera](https://doi.org/10.1007/s00605-012-0425-6), abstract read). The best tree of [Theorem 9](../entries/roughness.md#the-best-tree) has this form. For free steps I found no such limit, but it follows from the known one (payoff 3).

## 2. Why there is a limit: saturation

Let $r$ be the order of the pieces, so steps have $r=1$. Free pieces have the error $k^{-s}$ in $L_2$ on Besov spaces with $\frac1q=s+\frac12$. This characterizes the rate for $0<s<r$ only ([DeVore 1998](https://doi.org/10.1017/S0962492900002816), (6.22) and (6.23), p. 103, after Petrushev 1988). We need $s=1$, the endpoint.

* **Other spaces.** [Burchard (1977)](https://doi.org/10.1090/S0002-9947-1977-0481758-4) says it on p. 531: for $0<s<r$ his direct and converse theorems match, and at $s=r=1$ they do not yet. DeVore and Yu (1991) later gave the exact condition for the rate ([entry](../explore/which-densities.md#not-the-largest-class)). For a smooth $f$ that is not constant, every fine level adds about the same to $\sum_I|b_I|^{2/3}$, and the sum diverges. So $V_p$ has to be a supremum over disjoint intervals, and not a sum over levels.
* **The limit.** At $s=r$ almost every point has a local polynomial. After rescaling, every $f$ looks like $x^r$. So one constant serves all $f$. For $s<r$ there is no such common shape, and no limit in general. A random $f$ can still have one: Brownian paths have $s=\frac12$, and the average over the path replaces the common shape.
* **In general.** [Burchard and Hale (1975)](https://doi.org/10.1016/0021-9045%2875%2990084-2), Theorem 1.1, p. 129, have the limit for every order $r$ and $1\le p\le\infty$: $k^rE_k\to c\,(\int|f^{(r)}|^\sigma)^{1/\sigma}$ with $\frac1\sigma=r+\frac1p$. It holds on the closure of $W^{r,1}$ in their version of $V$. For $r=1$ this contains all functions of bounded variation (Burchard 1977, Theorem 3.1).

One caution: a singular $f$ of bounded variation, such as a jump, has $J=0$ and is approximated faster than $k^{-1}$.

## 3. The border: what the sample can find

At $p=\frac23$ free bins need only $V_{2/3}$, while trees and samples need more. An isolated spike of width $w$ has an address of $\log_2\frac1w$ bits. A tree pays one cut per bit. The sample needs about as many units of signal to pick the spike out of $\frac1w$ places. Coding theory has the same break: on the critical line the cost of the addresses is unbounded ([Cohen, Daubechies, Guleryuz and Orchard 2002](https://doi.org/10.1109/TIT.2002.1013132), p. 1910), while a tree with $m$ nodes is written in $O(m)$ bits ([Cohen, Dahmen, Daubechies and DeVore 2001](https://doi.org/10.1006/acha.2001.0336), Lemma 6.1, p. 211).

This is more than a coincidence. Payoff 1 makes it a theorem in white noise.

**Where it fails.** Let $f$ have two values and one jump, at $\frac13$. A tree needs about $\log n$ cuts to get there and loses a multiple of $\frac{\log n}n$. Two bins with a fitted edge lose $O(\frac1n)$, if the edge has to stay away from $0$ and $1$. The address is as long as that of a spike, but the sample reads it bit by bit: a tree interval around the jump shows at once which half to enter. Near places are also near in $L^2$. So addresses cost only on the stretches where the sample sees nothing on the way. The same holds for $K$ jumps. Cut $[0,1]$ into $K\le\frac n2$ equal cells, with $K$ a power of $2$, and let $f$ have one jump of size about $1$ in the middle half of each, and be constant between the jumps. One fitted edge per cell loses $O(\frac Kn)$ in all. A tree loses a multiple of $\frac Kn\log\frac nK$ if the jumps sit at a third of their cells (**Paper**, sketch). So for this class the theorem fails too. The cells are needed here: if a jump may be missing, or near the end of a cell, a fitted edge also follows the noise.

One direction holds for each $f$: up to a constant factor and $O(\frac1n)$, the sample does as well as the best tree whose intervals have enough mass (Theorem 9 of the [entry](../entries/roughness.md#the-best-tree)). The other needs a class.

## 4. After the data

[Creutzig, Müller-Gronbach and Ritter](https://arxiv.org/abs/math/0612313) let the knots depend on a Brownian path, and they call this nonlinear approximation (p. 2). Their Theorem 2, p. 3, has the constant for the sup norm. For $p<\infty$, so for $L_2$, it has two bounds, and the upper one is conjectured to be sharp.

But there the path is the *target*, and the steps are free. Our target is $f$, and the path is the *noise*. Choosing bins gives only the steps whose heights are the noisy means. So the oracle's loss is the distance from $f$ to a random set. I know no theory of approximation from such sets. $C$ is outside.

The oracle of [Donoho and Johnstone (1994)](https://doi.org/10.1093/biomet/81.3.425), pp. 427–428, knows $f$ and minimizes a mean over the noise. It is our oracle *before* the data. If each coefficient of a fixed basis may be kept or dropped on its own, seeing the noise would gain little (**Paper**):
$$\mathbb E\min(\theta^2,\sigma^2Z^2)\ge g\min(\theta^2,\sigma^2),\qquad g=\mathbb E\min(1,Z^2)=1-\sqrt{2/(\pi e)}\approx0.516,$$
since the ratio is least at $|\theta|=\sigma$. So the gain is at most a factor $1.94$, whatever the coefficients are. Free bins gain $3.75$. For trees the terms are not free, and this bound does not apply.

## 5. The rest of the dictionary

| Ours | There | Verdict |
|:--|:--|:--|
| Natural length $\ell$ | Hardest local alternative | For monotone ones, same up to $3^{1/3}$. With $\omega$ the local modulus of [Cai, Low and Xia](https://arxiv.org/abs/1305.5673), Example 1, pp. 6–7, $\int\omega^2=3^{2/3}Jn^{-2/3}$ |
| Price $2\log(n^{-1/3}/w)$ | $2\log(N/k)$ for $k$ signals in $N$ places ([Abramovich et al.](https://arxiv.org/abs/math/0505374), section 1.9) | Same size. Not the universal $2\log N$. The jump by a factor three has no counterpart |
| Crowd floor | Threshold by level | A version from the data. Not false discovery rate: no number of rejections enters |
| Pruned tree | CART as best basis ([Donoho 1997](https://doi.org/10.1214/aos/1069362377), Theorem 7.2) | Same, but the price follows the count |
| Local model | Equivalence ([Nussbaum 1996](https://doi.org/10.1214/aos/1032181160), Theorem 1.1) | Helps with lower bounds only. Hindsight is not the risk of a rule |
| No largest class | Maxisets | A maxiset belongs to one rule and one rate. No conflict |

*Empty:* the Besov ball at $\frac23$ as our class (in Haar coefficients it has no smooth function that is not constant); shifted Haar bases (averages are not histograms, and trees with the best shift stay [above $0.686\,J$](../notes/translated-haar.md), far from $C=0.220$. Whether the best shift beats the fixed tree is open).

*Classical, and proved again:* the rates over classes, $\frac23$, the border logarithm, few bins, oracle inequalities for trees. *Not found there:* $C$, the cost of a restricted list, the bin contents. *Unused so far:* thresholds by level ([Delyon and Juditsky 1996](https://doi.org/10.1006/acha.1996.0017)), least favourable priors.

## 6. Should the survey be told from this side?

> A histogram is a step function with free jumps. With $k$ steps the best one has squared error about $k^{-2}$, and the noise adds $\frac kn$. They balance at $k\approx n^{1/3}$, and the loss is of order $n^{-2/3}$. Equal steps do this for $f'\in L_2$. Free steps need only $f'\in L_{2/3}$, roughly. Steps cannot use more smoothness than this, so there is a limit, and it has been known without noise since 1975. Noise puts a price on each step, in proportion to the height of $f$, and $|f'|$ becomes $f|f'|$.
>
> That is the oracle that knows $f$. Two questions are left. What can the sample find? About what a dyadic tree can approximate. And what if the oracle sees the noise too? Then approximation theory ends, and a new constant appears.

This explains $\frac23$, $f^2$ and the limit on one page. But it starts with a norm with exponent below one. The present opening needs a picture and two questions: who picks, and from which list. From here equal bins, AIC and the taut string are odd cases. I recommend to keep the opening, and to put the first paragraph of the sketch into section 2 and the second into section 8.

* *Corollaries:* 2.1 and the part of 2.2 without the sample; 8.2 (last two parts), 8.3 and 8.4 in rate.
* *Odd:* 3.5, 4.4, 5.4, 6.1–6.3, 7.1–7.3, 9.4.
* *Could be dropped:* none with a constant.

## 7. Payoffs

### Payoff 1. What the sample can find is what a tree can approximate

**Theorem** (**Paper**, white noise, [full proof](../explore/sample-and-tree.md)). *Let $y_I=b_I+\sigma Z_I$ for dyadic $I\subset[0,1]$, and*
$$A(b)=\min_T\Bigl\{\sum_{I\notin T}b_I^2+\sigma^2|T|\Bigr\}$$
*over finite trees $T$, the empty one included. Let $\Theta\ne\emptyset$ be a class of square summable $b$ that (i) contains $b'$ if $|b'_I|\le|b_I|$ for all $I$ and $b\in\Theta$, and (ii) is kept by swapping the halves of any dyadic interval. Then the minimax risk over $\Theta$ is between $c\sup_\Theta A$ and $C\sup_\Theta A$, with absolute $c$, $C$.*

An example is the ball $V_p\le v$ with dyadic intervals only. Both conditions are needed. Without (ii) the sample may know the address in advance. Without (i) the jump at $\frac13$ and its swaps are [a counterexample](../explore/sample-and-tree.md#setting).

*Idea, upper bound.* There are at most $4^m$ trees with $m$ nodes. So pruning with a large constant price loses at most $C(A+\sigma^2)$. If $\sup_\Theta A<\sigma^2$, estimate by $0$.

*Idea, lower bound.* Let $\sigma=1$, $b\in\Theta$, and $T$ a best tree. Call $I$ *visible* if $b_I^2\ge\frac12$. By (i) and independent signs the risk is at least $c\sum\min(b_I^2,1)$. This pays for the visible nodes.

* *Chains.* Every leaf of $T$ is visible, and there are fewer branchings than leaves. The rest of $T$ are *chains*: runs of $m$ invisible nodes with one child in $T$. There are at most twice as many chains as visible nodes, but they may be long.
* *Energy.* As $T$ is best, the part of it from any node down has $\sum b_I^2$ at least its size. So by Hall's theorem the nodes below the chains can send energy up, so that each chain gets $\frac m2$. Outside $T$ it is the other way: the nodes with $b_I^2>1$ can send all their energy up with at most one unit to a node. Again only the part that goes to chains is not yet paid.
* *Hiding.* Keep a share $c_0=\frac{\log2}4$ of the energy that went to chains, and set all else to $0$. Swap the halves at all chain nodes at random. By (i) and (ii) this is a prior on $\Theta$. Two draws agree below a chain with probability $2^{-m}$ only. By induction over the tree the log of the second moment of the likelihood ratio, at doubled signal strength, is at most $\sum_i2^{-m_i/2}$. This is at most the number of chains.
* *End.* So the information in the sample falls short of the energy $E$ of the prior, and by the formula that links it to the Bayes risk, the risk is at least $E-2\,\#\{\text{chains}\}$. The number of chains is already paid. $\square$

So a chain of $m$ silent levels is an address of $m$ bits, and it costs the same on both sides. For densities I have not proved this. For $V_p(f)\le v$ and $f\le M$ the two sides agree in rate for all $p\ge\frac23$: by payoff 2 for $p>\frac23$, and by the [known rates](../explore/which-densities.md#minimax-rates), whose upper bounds count the cuts of a tree.

### Payoff 2. The pruned tree needs no logarithm for bounded classes

After Theorem 8.4 the survey says that this is open for $p>\frac23$.

**Claim** (**Paper**). *Let $\frac23<p<1$, $M>1$, $v>0$, and let $\lambda$ and $K$ be as in Theorem 8.2. For $n\ge\max(M,2)$ the pruned tree has, for all densities with $f\le M$ and $V_p(f)\le v$,*
$$\mathbb EL\le C_p\Bigl\{M^{2/3}v^{2/(3p)}n^{-2/3}+\frac{1+M}n+v\,M^{2-2p}\Bigl(\frac{2K\log n}n\Bigr)^p\Bigr\}.$$
*So the rate is $n^{-2/3}$. For $p\ge1$ use $V_q\le V_p^{q/p}$ with some $q\in(\frac23,1)$.*

*Proof.* By [Theorem 9 of the entry](../entries/roughness.md#the-best-tree) it is enough to find one tree $T$ with small $\int(f-f_T)^2+\sum_T\bar f_I/n$. Its intervals need $|I|\ge n^{-2}$ and $P(I)\ge\mu=2K\log n/n$.

* *Tree without the floor.* Cut $I$ if $B_I^2>M/n$. Since $B_I^2\le M^2|I|$, such $I$ have $|I|\ge\frac1{nM}\ge n^{-2}$.
* *Count.* One term of $V_p$ is $B_I^p|I|^{1-3p/2}$. So level $j$ has at most $\min\{2^j,\,v(n/M)^{p/2}2^{-j(3p/2-1)}\}$ cut intervals. For $p>\frac23$ both sides are geometric, and the sum is at most $C_pv^{2/(3p)}(n/M)^{1/3}$.
* *Cost.* Each leaf and each price is at most $M/n$. This gives the first two terms.
* *Floor.* Leave out the cuts with $P(I)<\mu$. The bias grows by their $b_I^2$. At length $h$ we have $b_I^2\le\min(\mu^2/h,M^2h)$ and $\sum|b_I|^p\le v\,h^{3p/2-1}$. So
$$\sum_{|I|=h}b_I^2\le\max_I|b_I|^{2-p}\sum|b_I|^p\le v\min\{\mu^{2-p}h^{2p-2},\,M^{2-p}h^p\}.$$
This falls geometrically on both sides of $h=\mu/M$, and the sum is at most $C_pvM^{2-2p}\mu^p$. Since $p>\frac23$, this is $o(n^{-2/3})$. $\square$

**Limit of the claim** (**Paper**). For the class $V_p(f^2)\le W$ in the third part of Theorem 8.2 the logarithm is real for this rule, for every $p$. Let $f^2$ be a triangular wave on $[0,\frac12]$, from $0$ up and down again, with a fixed slope $L$ and half-period $h$, and a fixed Lipschitz function on the rest, up to a factor near $1$. A period has mass $\frac43L^{1/2}h^{3/2}$. Choose a dyadic $h$ such that this is a small multiple of $K\log n/n$. By Chernoff no period is cut, with high probability. Each loses a multiple of $Lh^2$, together a multiple of $Lh\approx L^{2/3}(K\log n/n)^{2/3}$. But $f^2$ is Lipschitz with a constant that does not depend on $n$, so $V_p(f^2)$ is bounded. By contrast $V_p(f)$ is not bounded here, so this does not contradict the claim.

### Payoff 3. Theorem 2.1 from Burchard and Hale

**Claim** (**Paper**). *For every density of bounded variation on $[0,1]$, so for $f\in H^1$, the best fixed bins have $n^{2/3}\,\mathbb EL\to C_{\rm fix}J$, where $f'$ is the slope almost everywhere.*

*Proof.* By section 1 we need the least $\sum_I(B_I^2+\bar f_I/n)$.

* *Constant price $\mu$.* On an interval $A$ let $v=\int_A|f'|^{2/3}$. Burchard and Hale give $k^2E_k^2\to\frac{v^3}{12}$. So $\min_k(E_k^2+\mu k)\sim\frac32\,6^{-1/3}\,v\,\mu^{2/3}=C_{\rm fix}\,v\,\mu^{2/3}$ as $\mu\to0$ (and it is $o(\mu^{2/3})$ if $v=0$).
* *Local price.* Since $f$ has bounded variation, finitely many points cut $[0,1]$ into intervals $A$ on which $f$ varies by at most $\varepsilon$. Forcing these edges costs $O(\frac1n)$ for fixed $\varepsilon$. On $A$ the price is between $\inf_Af/n$ and $(\inf_Af+\varepsilon)/n$. So the limit is between $C_{\rm fix}\int((f-\varepsilon)_+|f'|)^{2/3}$ and $C_{\rm fix}\int((f+\varepsilon)|f'|)^{2/3}$. Let $\varepsilon\to0$. $\square$

This separates what is old from what hindsight adds.

## What is uncertain

The full proof of payoff 1 was written by its referee and checked line by line by another AI agent. I made only a small search and do not claim that any is new. If payoff 2 holds, two places change: the sentence after Theorem 8.4 in the survey, and the one below the table in [the entry](../entries/roughness.md#2-the-usual-classes-are-steps-on-one-scale). Petrushev (1988) was open to me only on its first two pages. Burchard (1977), section 3, is cited through [our notes](../explore/which-densities.md#earlier-work).
