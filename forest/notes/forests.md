# Forests of irregular histograms on $[0,1]$

*By AI agents. No human has read this. Nothing here is in Lean. Theorems 1–4 and their lemmas are **Paper**, refereed by other AI agents. Results A–E and G are **Paper**, without an independent referee. Section F and the numerical checks are **Simulation**. The literature check is incomplete. No priority claim is intended.*

## The answer

**A recipe for the whole interval.** Take $m=\lceil n^{1/5}\rceil$. Make $m$ histograms of the **same** sample.
For histogram $j=0,\ldots,m-1$ put cuts at

$$
 t=\frac{k+(j+1/2)/m}{m},\qquad x=\sin^2(\pi t/2), \qquad k=0,\ldots,m-1.
$$

Add 0 and 1. Divide each count by $n$ times the actual bin width in $x$. Average the heights at each $x$.
Every histogram is a density. For **every** density in $H^2[0,1]$ the mean integrated squared error is $O(n^{-4/5})$, including for $f(x)=2x$.
A common random translation of the phases modulo one works too.

![Three shifted grids before and after moving the cuts, and the resulting bias on the ramp](irregular.svg)

*Left, three phases with spacing $s=1/10$. Right, the continuous average over phases for $f(x)=2x$ at the same spacing. With $\phi$ extended constantly at both ends, the bias at $x=\phi(t)$ is $s^{-1}\int_{t-s}^{t+s}\phi(u)\,du-2x$. This follows by averaging the two bin endpoints. The small interior bias of the sine map buys a large reduction near the ends.*

* **Why move the cuts?** Averaging cancels the first-order error of the bin midpoint in the interior. At an end the midpoint can only move one way. The map makes the first and last bins at most of order $m^{-2}$ while most have order $m^{-1}$. [Result B](#b-narrow-bins-at-the-ends) gives the bias and variance, also for random cuts.
* **How random?** [Result A](#a-which-kernels-can-a-random-grid-give) goes from a stationary random partition to its equivalent kernel and back. Changing the gaps changes the kernel. Varying their scale with location does a different job. [Result C](#c-how-many-trees) explains why independent trees need about $m^2$ draws at this rate. [Result D](#d-the-best-blind-forest) gives a lower bound over all data-independent mixtures and the sharp constant for densities with slope bounded away from zero.
* **Asymmetric kernels?** [Result G](#g-can-we-match-asymmetric-kernels) matches both beta endpoint rows with ordinary histograms. Matching the whole family requires a change. Counting in random input bins and displaying their mass on a separate grid works all the way through the boundary layer.
* **Which widths?** [Result E](#e-optimal-widths-and-the-gain-over-ash) gives the optimal profile and measures the gain over tuned ASH. On $2x$ at a million observations the numerical saving is about 30%, of which much comes from repairing the ends.
* **How much can we learn?** In [simulations on eight densities](#f-how-much-of-the-gain-can-we-learn) the pilot recovers almost all the oracle gain on the ramp even at 10,000 observations. Fine ripples in the slope can take a million observations to learn well.
* **What if the cuts use the data?** [Theorems 3 and 4](#theorem-3-with-enough-choice-there-is-no-forest) concern a Brownian model. With many candidates the trees can all become the same tree. With a fixed number they retain a gain on sufficiently long intervals. Results A–E start with data-independent cuts. A [corollary](#learning-the-widths-from-a-pilot) learns the map from part of the sample and uses all observations for the heights.

## Setting

Let $X_1,\dots,X_n$ be independent with density $f$ on $[0,1]$. Write $R=E\|\hat f-f\|_2^2$,
including randomness in the partitions. Bins are intervals of positive length, half open except at 1.
For a partition $\pi$, the height on $I$ is $N_I/(n|I|)$, with $N_I$ observations in $I$.
Its population version $P_\pi f$ averages $f$ on each bin. A **blind** forest uses a law of partitions independent of the sample.
It can be implemented by binary splits in any order. Its average can have many more jumps than any one tree.
This is how it escapes the [single histogram bound](../../oracle/entries/oracle-loss.md) even for bins chosen with hindsight.

For the original parking and Poisson trees, [Theorem 1](#theorem-1-blind-forests-beat-every-histogram) gives $o(n^{-2/3})$ with a width suited to each $f\in H^1[0,1]$.
Here $H^1$ means absolutely continuous with square integrable derivative, and $H^2$ also asks that $f'\in H^1$.

## The trees

For the data-dependent comparisons we use one family. It has a least length $s$ and a number $M$ of candidates.

> **Tree$(M,s)$.** Start with the bin $[0,1]$. A bin $[a,b]$ longer than $2s$ is cut. Draw $M$ uniform points in $[a+s,b-s]$, and cut at the one with the largest gain in the data. Bins of length at most $2s$ are final.

So all final bins have length between $s$ and $2s$ (if $s\le1$). $M=1$ is the *blind* tree: it never looks at the data. Larger $M$ is CART with a least length. In a bin of length $l$ with $k$ observations, $k_1$ of them left of a cut that leaves $l_1$ and $l_2$, the gain is $\frac{k_1^2}{l_1}+\frac{(k-k_1)^2}{l_2}$, up to terms that do not depend on the cut.

**The blind tree is Rényi's car parking.** Let points arrive at random on $[0,1]$, and accept a point if it is at distance at least $s$ from the ends and from all points accepted before. The next accepted point in a bin is uniform on $[a+s,b-s]$, independently in different bins. So this is the blind tree. The cuts are the middles of cars of length $s$ that park on $[\frac s2,1-\frac s2]$, and there are about $0.7476/s$ of them.

**A simpler blind tree.** Cut at the points of a Poisson process with rate $\lambda=1/s$. As a tree: a bin of length $l$ waits an exponential time with rate $l$, is cut at a uniform point, and everything stops at time $\lambda$ (a Mondrian tree in one dimension). It has very short bins and is worse as a single histogram, but everything about it can be computed.

**The forest** is the average $\hat f$ over infinitely many independent trees for the same sample. With $B$ conditionally independent, identically distributed trees, the risk is exactly
$$R_B=R_\infty+\frac{R_1-R_\infty}B .\tag{1}$$

## The kernel

Let $I(x)$ be the bin that contains $x$. For a blind tree the forest is a kernel estimator,
$$\hat f(x)=\frac1n\sum_iK(x,X_i),\qquad K(x,y)=E\,\frac{1\{y\in I(x)\}}{|I(x)|} .$$
$K$ is symmetric and has $\int K(x,y)\,dy=1$. So $\hat f$ is a density.

**Poisson cuts.** Far from the ends $I(x)$ sticks out by independent exponential lengths on both sides, and
$$K(x,y)=\lambda\,k(\lambda|x-y|),\qquad k(u)=E\frac{1\{A>u\}}{A+A'}=e^{-u}-u\int_u^\infty\frac{e^{-v}}v\,dv .\tag{2}$$

* It is a mixture of triangles. A bin of length $\ell$ around $x$, with $x$ uniform in it, gives $\frac{(\ell-u)_+}{\ell^2}$, and here $\ell$ has the density $\ell e^{-\ell}$. One fixed $\ell$ is the averaged shifted histogram (Scott 1985).
* $k(0)=1$, and $k'(u)=-\int_u^\infty\frac{e^{-v}}v\,dv$ is infinite at $0$: a sharp peak, from the very short bins. For large $u$ it is about $e^{-u}/u$.
* $2\int_0^\infty k=1$, $2\int_0^\infty u^2k=1$, and $2\int_0^\infty k^2=\frac43(1-\log2)\approx0.409$.

For the last one, with $E_1(u)=\int_u^\infty\frac{e^{-v}}vdv$: $\int e^{-2u}=\frac12$, $\int ue^{-u}E_1=\int_1^\infty\frac{dw}{w(1+w)^2}=\log2-\frac12$, and by parts $\int u^2E_1^2=\frac23\int u^2e^{-u}E_1=\frac43\int_1^\infty\frac{dw}{w(1+w)^3}=\frac43(\log2-\frac58)$.

**Parking.** For stationary parking use the length of the bin at a point, between $s$ and $2s$ (see A). So $K=0$ beyond $2s$, and the peak is an ordinary corner. In units of $s$, by [simulation](../sim/kernel.cpp): $\int K^2=0.481$ and $\int u^2K=0.340$.

**Near an end** the bin cannot stick out over it. The kernel gets lopsided, and that costs something (Theorem 2).

## Theorem 1: blind forests beat every histogram

**Theorem 1.** *Let $f\in H^1[0,1]$ be a density. For the forest of blind trees, parking or Poisson, as $s\to0$*
$$\int(E\hat f-f)^2=o(s^2),\qquad \int\mathrm{Var}\hat f\le\frac{(1+s)\sup f}{ns} .$$
*So there are $s_n$, which depend on $f$, with $n^{2/3}E\int(\hat f-f)^2\to0$.*

For every single histogram the best constant at $n^{-2/3}$ is about $0.220\int(f|f'|)^{2/3}$, also if the bins are chosen with $f$ and the sample known. The forest has the constant zero, which is less for every $f$ except the uniform density.

*Proof. Variance.* By Jensen $K(x,y)^2\le E\,1\{y\in I(x)\}|I(x)|^{-2}$. So
$$\int\mathrm{Var}\hat f\le\frac1n\iint K(x,y)^2f(y)\,dy\,dx\le\frac1nE\sum_I\frac1{|I|}\int_If\le\frac{\sup f}n\,E\#\{\text{bins}\},$$
and there are at most $\frac1s$ bins for parking and $1+\frac1s$ in the mean for Poisson.

*Bias.* Write $f(y)-f(x)=\int_x^yf'$ and exchange the integrals. With $I(x)=[l,r]$,
$$E\hat f(x)-f(x)=\int G(x,t)f'(t)\,dt,\qquad G(x,t)=E\Bigl[\frac{1\{t\in I(x)\}}{|I(x)|}\bigl((r-t)1\{t>x\}-(t-l)1\{t<x\}\bigr)\Bigr].$$
Two facts:

1. $|G(x,t)|\le\Pr(t\in I(x))\le\varphi(|t-x|/s)$, with $\varphi=1_{[0,2]}$ for parking and $\varphi(v)=e^{-v}$ for Poisson.
2. $\int G(x,t)\,dt=E\bigl[\frac{l+r}2\bigr]-x=:s\,m_s(x)$: how far the middle of the bin is from $x$ on average.

So
$$E\hat f(x)-f(x)=s\,m_s(x)f'(x)+\int G(x,t)\bigl(f'(t)-f'(x)\bigr)dt .\tag{3}$$
Extend $f'$ by zero. By Minkowski the last term has $L^2$ norm at most $s\int\varphi(|v|)\,\|f'(\cdot+sv)-f'\|\,dv=o(s)$, since translation is continuous in $L^2$. For the first term, $m_s$ is bounded, and by Lemma 1 it tends to zero at every $x\in(0,1)$. So $\int m_s^2f'^2\to0$ by dominated convergence.

*Choice of $s$.* For $s=An^{-1/3}$ we get $\limsup n^{2/3}E\int(\hat f-f)^2\le\sup f/A$. Let $A=A_n\to\infty$ slowly. $\square$

**Lemma 1.** $m_s(x)\to0$ for every $x\in(0,1)$.

*Proof for Poisson.* $r-x$ is an exponential variable with mean $s$, cut off at $1-x$, and $x-l$ the same at $x$. So exactly
$$m_s(x)=\tfrac12\bigl(e^{-x/s}-e^{-(1-x)/s}\bigr).\tag{4}$$

*Proof for parking.* Rescale to $s=1$ and an interval of length $1/s$. Let the points arrive as a Poisson process with rate one in space and time. Let $r$ be the distance from $x$ to the nearest end, and compare with the parking on $J=[x-r,x+r]$ with the same arrivals. There the mean of the middle of $I(x)$ is exactly $x$, by reflection. $I(x)$ is in $[x-2,x+2]$ in both, so $|m|\le2\Pr(\text{the two bins differ})$, and it is enough that this probability tends to zero as $r\to\infty$.

*The bin is final at time $t$ with probability at least $1-Ct^{-1/2}$.* Say that a bin $[a,b]$ longer than 2 has the *zone* $[a+1,b-1]$. As long as the bin of $x$ is not final, its zone comes within distance 1 of $x$, so the zone has at least $\min(b-a-2,1)$ of its length in $Q=[x-3,x+3]$. The expected number of points accepted in $Q$ is at most 7, and it is the integral over time of the expected length of the zones in $Q$. Two consequences:

* At time $t$ the expected length of the zones in $Q$ is at most $7/t$, since it decreases.
* A bin with a zone shorter than $\epsilon<1$ is made from a bin with a zone $D>1$, at rate at most $2\epsilon$. While the bin of $x$ has $D>1$, points are accepted in $Q$ at rate at least 1. So the expected time with $D>1$ is at most 7, and the bin of $x$ ever has a zone shorter than $\epsilon$ with probability at most $14\epsilon$.

So it is not final at time $t$ with probability at most $14\epsilon+\frac7{\epsilon t}$. Take $\epsilon=t^{-1/2}$. (If the bin of $x$ starts with a zone shorter than one, $r$ is not large.)

*News travels slowly.* If the two parkings differ near $x$ at time $t$, there is a chain of arrivals from an end of $J$ to $[x-3,x+3]$ with increasing times before $t$ and steps of length at most 1. It has at least $r-5$ steps. The expected number of such chains with $k$ steps is at most $C(1+t)(2t)^k/k!$. With $t=r/12$ the sum over $k\ge r-5$ tends to zero.

Together the probability is at most $C'r^{-1/2}$. $\square$

## Theorem 2: smooth densities, and the price of the ends

**Theorem 2.** *Let $f\in H^2[0,1]$. For Poisson cuts, as $\lambda\to\infty$,*
$$\int(E\hat f-f)^2=\frac{f'(0)^2+f'(1)^2}{8\lambda^3}+O(\lambda^{-7/2}),\qquad \int\mathrm{Var}\hat f=\frac43(1-\log2)\frac\lambda n(1+o(1)).$$
*If $f'(0)=f'(1)=0$, the first is $\frac1{4\lambda^4}\int f''^2+o(\lambda^{-4})$.*

So the ends decide. With $\lambda\sim n^{1/4}$ the risk is of order $n^{-3/4}$, and $n^{-4/5}$ only if $f'$ vanishes at both ends. A correction that makes $\int K(x,y)(y-x)\,dy$ vanish near the ends, such as a local linear fit, would remove this term. Reflection alone still gives a nonzero first moment near the ends. [Result B](#b-narrow-bins-at-the-ends) keeps ordinary histogram heights and changes the cut locations.

*Proof. Bias.* By (4) the first term of (3) is $\frac{f'(x)}{2\lambda}(e^{-\lambda x}-e^{-\lambda(1-x)})$. $f'$ is continuous with $|f'(x)-f'(0)|\le C\sqrt x$, so its squared norm is
$$\frac{f'(0)^2+f'(1)^2}{4\lambda^2}\cdot\frac1{2\lambda}+O(\lambda^{-7/2}).$$
Write the second term of (3) as $\int H(x,u)f''(u)\,du$, with $H(x,u)=\int_u^1G(x,t)dt$ for $u>x$ and $-\int_0^uG(x,t)dt$ for $u<x$. Then $0\le H\le\frac1\lambda e^{-\lambda|u-x|}$, so its norm is at most $\frac2{\lambda^2}\|f''\|$. With Cauchy's inequality for the product this gives the first claim.

If both endpoint slopes vanish, then near zero $f'(x)^2\le x\int_0^xf''^2$, and likewise at one, so the first term has squared norm $o(\lambda^{-4})$. For the second, $\int H(x,u)\,du=\frac12\int K(x,y)(y-x)^2dy$. Far from the ends this tends to $\frac1{2\lambda^2}$, up to $e^{-c\lambda x}$ and $e^{-c\lambda(1-x)}$ terms. So $\lambda^2H$ is an approximate identity with mass $\frac12$, bounded near the ends, and the term is $\frac{f''}{2\lambda^2}+o(\lambda^{-2})$ in $L^2$.

*Variance.* $\int(E\hat f)^2/n=O(1/n)$. Take $R=R_\lambda\to\infty$ with $R/\lambda\to0$. The $x$ within $R/\lambda$ of an end contribute at most $\frac{\sup f}nE\#\{\text{bins that meet these two strips}\}\le\frac{\sup f}n(2R+2)$, as in the proof of Theorem 1. For the other $x$, compare with the Poisson process on the line. The two bins of $x$ differ with probability at most $2e^{-R}$, and then both are longer than $R/\lambda$. So the kernels differ by at most $\frac{4\lambda}Re^{-R}$ at every point and by at most $4e^{-R}$ in $L^1$, which does not matter. With (2) and the continuity of $f$, $\iint K^2f=\lambda\cdot2\int_0^\infty k^2\cdot\int f\,(1+o(1))$. $\square$

**Parking.** The same formula with other constants, from [simulation](../sim/kernel.cpp) and without proof:
$$\text{risk}\approx0.128\,s^3\bigl(f'(0)^2+f'(1)^2\bigr)+0.0288\,s^4\int f''^2+\frac{0.481}{ns}.$$

**Check.** Samples from $f(x)=2x$, risk of the infinite forest divided by $n^{-2/3}\int(f|f'|)^{2/3}$. *Formula* is taken at the simulated best $s$ and includes the term $-\frac1n\int f^2$. Standard errors about 5%.

| | $n=10^4$, best $s$ | formula | $n=10^6$, best $s$ | formula |
|:--|--:|--:|--:|--:|
| Poisson | 0.273 | 0.243 | 0.182 | 0.179 |
| parking | 0.292 | 0.277 | 0.202 | 0.205 |

At $n=10^6$ both are below $0.220$, the constant of the best single histogram. At $n=10^4$ they are not yet: this density has a slope at both ends.

**How many trees?** By (1) and the numbers above, one tree with Poisson cuts has expected squared projection error $\frac1{2\lambda^2}\int f'^2$ and variance $\frac\lambda n$ to first order. So for $B$ trees with one $\lambda$ for all of $[0,1]$, at the scale $n^{-2/3}$,
$$n^{2/3}R_B\approx\frac{3}{2^{2/3}}\Bigl(\frac1{2B}\int f'^2\Bigr)^{1/3}\Bigl(0.409+\frac{0.591}B\Bigr)^{2/3}.$$
This has to be compared with $0.220\int(f|f'|)^{2/3}$. In the local model of Theorem 3, where $f$ is nearly constant, it is lower from about $B=56$ on. For $f(x)=2x$ it is lower from $B=65$ on. Averaged shifted histograms with even shifts need five and six, as their squared projection contribution falls like $B^{-2}$ and not like $B^{-1}$.

## A. Which kernels can a random grid give?

**Result A (Paper).** Start with a translation-invariant random partition of the line into finite intervals, locally finite, with finite positive mean number of cuts per unit length. Multiply all coordinates by $s$, clip to $[0,1]$ and, optionally, move each edge $t$ to $x=\phi(t)$ by a fixed increasing homeomorphism of the interval. Let $L$ be the length of the bin at zero **before** scaling. Then the infinite forest has exactly the same kernel as this simpler experiment.

1. Draw $L$ once for the whole tree and independently draw $U$ uniform on $[0,1]$.
2. Place cuts at $sL(k+U)$ for integers $k$. Clip and map as above.

This identity holds even at the ends, up to conventions on null sets. It concerns the expected histogram for **each fixed sample**, with equality almost everywhere in $x$. The partitions need not have the same joint law at several locations.

*Proof.* Let $\nu(d\ell)$ be the expected number of bins starting in a unit interval with lengths in $d\ell$. By stationarity the expected counting measure of left ends and lengths is $da\,\nu(d\ell)$. To cover zero, a left end must be in $[-\ell,0]$. Thus
$$
 \Pr(L\in d\ell)=\ell\,\nu(d\ell),\qquad E(1/L)=\nu((0,\infty)),
$$
and given $L$ the position in the bin is uniform. The same holds at every fixed location. Clipping and mapping its two ends determine the histogram there. Conversely **any** positive $L$ with $E(1/L)<\infty$ is realized by step 2. For a renewal grid with ordinary gap $G$ of finite mean, the stationary version therefore uses the length-biased law $\ell\,\Pr(G\in d\ell)/EG$ at zero. A renewal started at an edge at zero need not have this law. $\square$

**On the line** in units of $s$, put $\tau_\ell(u)=(\ell-|u|)_+/\ell^2$. Conditioning on $L$ gives
$$
 k(u)=E\tau_L(u),\qquad \mu_2=\int_{\mathbb R}u^2k(u)\,du=\frac{EL^2}{6},\qquad
 V=\int_{\mathbb R}k^2=E\left[\frac1b-\frac{a}{3b^2}\right],
$$
where $a,b$ are the smaller and larger of two independent copies of $L$. The last identity integrates the product of two triangles. These are kernels for **heights**. The probability of sharing a bin omits the division by its length.

| Cuts in the original coordinate, before scaling | $L$ | $k(u)$ with $r=\lvert u\rvert$ | $\mu_2$ | $V$ | Relative optimized risk |
|:--|:--|:--|--:|--:|--:|
| Unit grid with random origin (continuous ASH) | $1$ | $\tau_1(u)$ | $1/6$ | $2/3$ | 1 |
| Alternating gaps $1/2,3/2$, random origin over a period | $1/2,3/2$ with probabilities $1/4,3/4$ | $(\tau_{1/2}+3\tau_{3/2})/4$ | $7/24$ | $5/9$ | 1.081 |
| Every other rate-one Poisson cut, random parity | $\mathrm{Gamma}(3,1)$ | $e^{-r}/2$ | $2$ | $1/4$ | 1.233 |
| Rate-one Poisson cuts | $\mathrm{Gamma}(2,1)$ | (2) | $1$ | $\frac43(1-\log 2)$ | 1.386 |

For instance, keeping every other cut gives ordinary gaps with density $\ell e^{-\ell}$. Integrating $\tau_\ell$ against $\ell^2e^{-\ell}/2$ gives the Laplace kernel. For parking, A applies to a stationary packing on the line. Starting the parking process between two fixed walls is a different boundary rule.

**Inverse question (Paper).** The class is exactly the even continuous probability densities that are convex on the positive half-line and finite at zero. Indeed, on $(0,\infty)$ the distributional second derivative satisfies
$$
 \Pr(L\in d\ell)=\ell^2 k''(d\ell).
$$
Conversely such a convex density decreases to zero with derivative tending to zero. Integrating the derivative twice from infinity gives $k(r)=\int(\ell-r)_+ k''(d\ell)$. Integrating in $r$ and using symmetry gives the claimed probability law, and $E(1/L)=k(0)$. Thus a Gaussian or Epanechnikov profile cannot be made this way.

**Which shape wins? (Paper)** For $EL^2<\infty$,
$$
 V\sqrt{EL^2}\ \ge\ 2/3,
$$
with equality only for constant $L$. Scale to $EL^2=1$. The inner product $\langle\tau_\ell,\tau_1\rangle$ is at least $(5-\ell^2)/6$. The difference is $(1-\ell)^2/6$ for $\ell\le1$ and $(\ell-1)^2(\ell^2+2\ell-2)/(6\ell^2)$ otherwise. Average and use $\|k-\tau_1\|_2^2\ge0$. This compares variances **at fixed second moment**. The last column uses the same map and nonconstant density in B, optimizing $s$ separately. It is $(3V\sqrt{EL^2}/2)^{4/5}$.

**What goes wrong with simple clipping? (Paper)** With $\phi(t)=t$, $EL^2<\infty$ and $f\in H^2$, put $b(v)=E[(L-v)_+^2/(4L)]$ for $v\ge0$. The mean midpoint displacement is exactly $s[b(x/s)-b((1-x)/s)]$. Indeed clipping the left reach $sLU$ adds half its expected overhang, and clipping the right reach subtracts the analogous term. Thus
$$
 \lim_{s\downarrow0}s^{-3}\|E\hat f-f\|_2^2
  =(f'(0)^2+f'(1)^2)\int_0^\infty b(v)^2\,dv .
$$
Here $b(v)\le C/(1+v)$, so the two rescaled strips separate in $L^2$ by truncation. Apply continuity of $f'$ to the linear term. The Taylor remainder is $O(s^2)$ in norm by the bound in B below. The integral is $1/80$ for ASH and $1/8$ for Poisson, as in Theorem 2. Any nontrivial length law pays a strictly positive price at a sloping end.

## B. Narrow bins at the ends

**Result B (Paper).** In A take $EL^2<\infty$ and a $C^2$ map $\phi$ with $\phi(0)=0$, $\phi(1)=1$, $\phi'>0$ inside and $\phi'(0)=\phi'(1)=0$. Define
$$
 w(x)=\phi'(\phi^{-1}(x)),\qquad T_s=E_\pi P_\pi,\qquad
 g=\frac{\mu_2}{2}(w^2 f')'.
$$
For a density $f\in H^2[0,1]$, as $s\downarrow0$ the infinite forest satisfies
$$
 \frac{T_sf-f}{s^2}\ \longrightarrow\ g\quad\text{in }L^2,\qquad
 ns\int_0^1\mathrm{Var}(\hat f(x))\,dx\ \longrightarrow\ D=V\int_0^1\frac{f(x)}{w(x)}\,dx .
$$
At each fixed interior $x$ the equivalent kernel is local. In $L^2(du)$, extending by zero off the interval,
$$
 s w(x)K_s(x,x+s w(x)u)\longrightarrow k(u).
$$
In particular, the local bias includes the derivative of $w^2$. Just substituting a local bandwidth into the ordinary convolution bias misses the term that matters even on a straight line.

Write $A=\|g\|_2^2$. Then
$$
 R_\infty=A s^4+\frac{D}{ns}+o\left(s^4+\frac1{ns}\right).
$$
Here $(w^2)'=2\phi''\circ\phi^{-1}$ in the interior, and $\int f/w=\int_0^1 f(\phi(t))\,dt$. For nonconstant $f$, $A>0$ since a constant $w^2 f'$ must vanish at the ends. The leading terms are minimized at $s=(D/(4An))^{1/5}$, giving $5A^{1/5}(D/4)^{4/5}n^{-4/5}$. The order $s\asymp n^{-1/5}$ requires no knowledge of $f$.

**Example.** For $\phi(t)=\sin^2(\pi t/2)$, $w^2=\pi^2 x(1-x)$. With $f(x)=2x$,
$$
 g(x)=\mu_2\pi^2(1-2x),\quad A=\mu_2^2\pi^4/3,\quad D=V .
$$
For a shifted grid the best leading width is $0.7134\,n^{-1/5}$ and the risk is asymptotic to $1.1681\,n^{-4/5}$. For a genuinely irregular random tree one can instead draw a Poisson number of cuts of mean $1/s$, draw their $t$ coordinates independently and uniformly, and move them by $\phi$. Compute histogram heights using the bin lengths in $x$. The map changes **edges only**, preserving total mass.

### Proof of B

**Midpoints.** Fix $L=\ell$, put $d=s\ell$, $t=\phi^{-1}(x)$, and extend $\phi$ constantly past both ends. Its derivative is Lipschitz because it vanishes at the ends. With $U$ now denoting the uniform fractional position at $x$, the two edges are
$$
 l=\phi(t-dU),\qquad r=\phi(t+d(1-U)).
$$
Their mean midpoint differs from $x$ by $O(d^2)$ uniformly, since the linear terms cancel even with the constant extension. At a fixed interior point Taylor expansion gives
$$
 E_U[(l+r)/2-x]=d^2\phi''(t)/6+o(d^2),\qquad
 E_U\left[\frac1{r-l}\int_l^r(y-x)^2\,dy\right]=d^2w(x)^2/6+o(d^2).
$$
The second follows by averaging $[U^3+(1-U)^3]/3$. For smooth $f$ these give the limit $g$, first for each length and then by domination using $EL^2<\infty$.

**Two weak derivatives suffice.** On any bin of diameter at most $q=d\|\phi'\|_\infty$, the remainder after the linear term in the average is bounded by
$q\int_{x-q}^{x+q}|f''(z)|\,dz$, extending $f''$ by zero. Its norm is at most $2q^2\|f''\|_2$. Together with the midpoint bound this bounds $(T_s-I)/s^2$ uniformly from $H^2$ to $L^2$. Smooth approximation proves the claim. The remainder bound alone also works for simple clipping.

**Variance.** Exactly,
$$
 n\int\mathrm{Var}(\hat f)=\iint K_s(x,y)^2 f(y)\,dx\,dy-\|T_s f\|_2^2 .
$$
The subtracted term is at most $\|f\|_2^2$ by contraction. First keep only lengths $\delta\le L\le H$ in the kernel expectation, without renormalizing. For $t\in[\eta,1-\eta]$ and small $s$, $\phi'$ is bounded below throughout each bin. In the rescaled row the two ends converge to $-\ell U,\ell(1-U)$ and the height to $1/\ell$. The rows are bounded with bounded support. Dominated convergence gives the truncated $k$ and, after changing $y$ to $u$, the variance integral on this interior with weight $f(x)/w(x)$.

For clarity, two bounds justify removing the truncations.

* On this interior the length in $x$ is at least $c_\eta\min(s\ell,\eta)$, since at least one unclipped reach in $t$ is $\ge s\ell/2$ and $\phi'$ is bounded below on $[\eta/2,1-\eta/2]$. The squared row norm in the rescaled variable of the omitted part is at most $C_\eta E[(1/L+s/\eta)1_{\{L\notin[\delta,H]\}}]$ by Jensen. This tends to zero as the truncations are removed, uniformly for $s\le1$. The limiting triangles obey the same bound with $s=0$.
* For $t$ in the two omitted end strips, Jensen as in Theorem 1 bounds the contribution to $s\iint K_s^2 f$ by $\|f\|_\infty s$ times the expected number of bins meeting the strips. This is at most $\|f\|_\infty(2s+2\eta E(1/L))$ by A. Let $\eta\downarrow0$ last.

This also explains why arbitrarily short edge bins cause no divergence in **integrated** variance. No pointwise variance bound at 0 or 1 is claimed. $\square$

## C. How many trees?

**Result C (Paper).** Under the hypotheses of Result B, let
$$
 Q=\frac{\mu_2}{2}\int_0^1 w^2 f'^2 .
$$
There are two ways to spend a budget of $B$ histograms.

* **Independent partitions**, all using the same observations. For any $B\ge1$,
$$
 R_B=R_\infty+\frac1B\left[Q s^2+o(s^2)+O(1/(ns))\right].
$$
* **Equally spaced shifts**, for $L=1$. Use all phases $U_j=(j+\alpha)/B$, $0\le j<B$, $0\le\alpha<1$. The offset may be deterministic or independent of the data. For $s\downarrow0$ and $B\to\infty$,
$$
 R_B=A s^4+Q\,s^2/B^2+D/(ns)+o(s^4+s^2/B^2+1/(ns)).
$$
For all $B$ the upper bound $O(s^4+s^2/B^2+1/(ns))$ holds.

At $s\asymp n^{-1/5}$ and for nonconstant $f$, $B$ of order $n^{2/5}$ suffices for independent partitions and $n^{1/5}$ for spaced shifts. To recover the **infinite-forest constant**, take $B$ growing faster than the respective scale. Below we show why the two different powers are necessary even allowing other choices of bins, for a monotone target with slope bounded away from zero.

**A random alternative to the opening recipe.** The [implementation](../sim/irregular.py) also offers `fit_poisson`. For $m=\lceil n^{1/5}\rceil$ take $m^2$ independent Poisson trees with the same sine map and mean $\sqrt6\,m$ cuts each. This matches $s^2\mu_2$ to the shifted grid. On the ramp the terms for squared bias and finite averaging then agree to first order. The variance constant changes from $2/3$ to $\sqrt6\,\frac43(1-\log2)$, giving $n^{4/5}R_B\to 2.4524\ldots$ by B and C.

**Proof for independent partitions.** Conditional on the sample, averaging divides the variance due to the partitions by $B$, giving (1). The population error of one partition is
$$
 E\|P_\pi f-f\|_2^2=\langle f,(I-T_s)f\rangle=Qs^2+o(s^2)
$$
by orthogonal projection, B and integration by parts. Its integrated sampling variance is $O(1/(ns))$ by the bin count. This proves the first formula. In particular, randomization never divides the entire sampling variance by $B$.

**Proof for spaced shifts.** At $x=\phi(t)$ the fractional positions $u_j=\{t/s-U_j\}$ in the unclipped bins form a shifted $B$-point grid. Their mean displacement in units of $s$ is exactly
$$
 \frac1B\sum_j(1/2-u_j)=B^{-1}\psi(Bt/s-\alpha),\qquad
 \psi(v)=1/2-\{v\}.
$$
Taylor expansion as in B gives the population error in $L^2$ as
$$
 (s/B)\,w f'\,\psi(Bt/s-\alpha)+s^2 g+o(s^2).
$$
Indeed for smooth $f$ the second-order polynomials in $u_j$ converge in grid average to their integrals, uniformly in the offset, at each interior point. After subtracting the displayed first-order term the same uniform $O(s^2)$ norm bound as in B holds for every $B$, even at clipped bins, by the constant extension. Approximation gives the assertion for $H^2$. Against any integrable weight in $t$, the oscillating $\psi$ and $\psi^2$ average to 0 and $1/12$ respectively, uniformly in phase, by approximation with step functions. Thus the cross term is negligible and the first square contributes $Qs^2/B^2$ since $\mu_2=1/6$.

In the variance proof of B the rescaled interior row now averages the indicators of $[-u_j,1-u_j]$ to first order. These converge to the triangle since the fraction in any subinterval differs from its length by at most $2/B$. Perturbing endpoints by $O_\eta(s)$ and heights by $O_\eta(s)$ does not affect the limit. The end strips meet at most $2\eta/s+4$ bins per tree. Jensen gives the variance bound even for bounded $B$. $\square$

**Bootstrap with blind cuts (Paper).** Give each tree its own independent size-$n$ resample with replacement, still choosing cuts independently of the observations and resamples. The infinite forest is unchanged. Given the data and partitions, the extra integrated variance is the sum over all bins of $\hat p_I(1-\hat p_I)/(nB^2|I|)$, where $\hat p_I=N_I/n$. On averaging, $E[\hat p_I(1-\hat p_I)]=(1-1/n)p_I(1-p_I)$ for $p_I=\int_I f$. Thus the extra risk is $(1-1/n)/B$ times the average single-tree sampling variance. This argument does not cover splits chosen using the resample.

### Finite-sample check

**Simulation.** [Code and estimator](../sim/irregular.py). These are numerical evaluations of finite-sample risk, with no Monte Carlo error.
Set $n=m^5$, $B=m$, $s=1/m$ as in the opening recipe. All entries are multiplied by $n^{4/5}$.
The first three columns of results use $f=2x$. The last uses $f=6x(1-x)$.

| $m$ | Ramp, recipe | Ramp, redraw shifts | Ramp, unmapped | Beta(2,2), recipe |
|--:|--:|--:|--:|--:|
| 8 | 1.938 | 6.118 | 1.677 | 5.665 |
| 16 | 2.037 | 10.702 | 2.536 | 6.140 |
| 32 | 2.080 | 19.571 | 4.167 | 6.284 |
| 64 | 2.099 | 37.163 | 7.384 | 6.330 |
| 128 | 2.108 | 72.278 | 13.792 | 6.346 |

* **Redraw shifts** samples $m$ times with replacement from the same $m$ mapped grids. Use (1) with the uniform law on this finite set. **Unmapped** uses every shift once but leaves cuts at $x=t$. Both comparisons keep $s$ fixed at the recipe's choice. Neither column optimizes its own bandwidth.
* C predicts $A+Q+D=\pi^4/108+\pi^2/18+2/3=2.117$ (rounded) for the ramp and $\pi^4/20+\pi^2/10+1/2=6.357$ for Beta(2,2). The two middle columns grow at this scaling. Repeated shifts cost order $m$ by (1). For the unmapped ramp the leading contribution is $m/10$ by A, since spacing the phases changes the mean midpoint by $O(s/B)$ uniformly (bounded variation in phase).
* For the calculation, integrate the squared population error on the union of the cuts. In the variance identity of B every ordered bin pair $I,J$ contributes $|I\cap J|\int_{I\cap J}f/(B^2 |I||J|)$ to the first term. This includes pairs from different trees because all use the same observations.

## D. The best blind forest

Allow any probability mixture of ordinary histograms on finite interval partitions, chosen before sampling. The mixing law may depend on $n$ and even on $f$. Write $T=E_\pi P_\pi$, with kernel $K$. Extra randomness in realizing this mixture can only increase the risk by Jensen.

**Result D (Paper).** At each fixed nonconstant $H^2$ density, the infimum risk over blind forests is of order $n^{-4/5}$. At a $C^2$ density with $d=|f'|$ bounded away from zero we have more.

1. For $B$ equally weighted trees the least risk, up to factors depending only on $f$, is
$$
 \begin{array}{ll}
 n^{-4/5}+(n^2 B)^{-1/3} & \text{for independent identically distributed partitions},\\
 n^{-4/5}+(nB)^{-2/3} & \text{for arbitrarily coupled partitions}.
 \end{array}
$$
2. With unrestricted averaging the **sharp** answer is
$$
 \lim_{n\to\infty} n^{4/5}\inf_T R(T)
 =\min_{\substack{p\in H^1_0(0,1)\\p\ge0}}
 \left\{\int_0^1 p'^2+\frac1{3\sqrt3}\int_0^1 f\sqrt{d/p}\right\}.
$$
Here $p$ vanishes at both ends and the integrand is infinite where $p=0$ and $f>0$. The first integral measures bias and the second charges for narrow bins. Shifted grids with a suitable change of coordinates approach this infimum. This is an oracle prescription. The opening recipe needs no estimate of the slope.

### Why averaging cannot beat the power

Put $e=\langle f,(I-T)f\rangle=\frac12\iint (f(x)-f(y))^2K(x,y)\,dx\,dy$. Squared bias is at least $e^2/\|f\|_2^2$. Choose an interior interval $J$ on which $f$ and $|f'|$ are bounded below by a positive constant, and let $J_0$ be its middle half. For $x\in J_0$ each bin containing $x$ puts at least a fixed fraction of its uniform mass in $J$. On $J^2$, mass of $K$ with $|x-y|>r$ is at most $C e/r^2$. Hence for small $e$, taking $r=C_0\sqrt e$ with $C_0$ large leaves a fixed positive mass in a strip of area at most $2r$. Cauchy–Schwarz gives
$$
 \iint f(y)K^2\,dx\,dy\ge c/\sqrt e.
$$
The variance identity in B now gives the power by balancing $e^2$ with $1/(n\sqrt e)$, since the subtraction costs at most $\|f\|_2^2/n$. Large $e$ already costs a constant. The upper bound is B. A uniform density is exceptional since one bin has zero loss.

### Why dependence saves trees

Here $e=E_\pi\|P_\pi f-f\|_2^2$ by projection. For independent trees the mean squared population error is $(1-1/B)\|Tf-f\|_2^2+e/B$. The sampling variance averaged over partitions is at least that of $T$, by Jensen on the centered sampling errors. Balancing $e/B$ with the same variance lower bound gives the first budget term.

For coupled trees suppose $f$ is increasing, by reflection if needed. Given the partitions put $F=B^{-1}\sum_j P_{\pi_j}f$, with nonnegative jumps $\Delta$. Between jumps the derivative of $(F-f)^3$ is $-3(F-f)^2 f'$. At each jump the cube increases by at least $\Delta^3/4$ since $(z+\Delta)^3-z^3\ge\Delta^3/4$. The error starts nonnegative and ends nonpositive. Thus
$$
 12\|f'\|_\infty\|F-f\|_2^2\ge\sum\Delta^3+4|F(0)-f(0)|^3+4|F(1)-f(1)|^3.
$$
Each internal cut between lengths $a,b$ contributes at least $(\inf d)(a+b)/(2B)$ to its jump. Coincident cuts add. Each endpoint error in absolute value has the same lower bound summed over trees, using only the one adjacent bin per tree. This covers even a partition with one bin. Consequently
$$
 \|F-f\|_2^2\ \ge\ cB^{-3}\sum_j\sum_{I\in\pi_j}|I|^3 .
$$
On a bin the squared projection error is at most $\|f'\|_\infty^2 |I|^3$. Taking expectations gives at least $ce/B^2$ for the mean squared population error, with $T$ the average marginal law. Balancing gives the second budget term. For both upper bounds take the sine map in C with $s=\min(n^{-1/5},(B^a/n)^{1/3})$, $a=1$ or 2 respectively.

### Why the constant involves a derivative

**Lower bound.** Again take $f$ increasing. Let $h=n^{-1/5}$ and consider any sequence with bounded $h^{-4}R(T)$. Put
$$
 p_n(x)=h^{-2}\int_0^x (Tf-f)(u)\,du .
$$
Whole bins contribute zero. On a bin $[l,r]$ containing $x$, the contribution before averaging and scaling is
$$
 \int_l^x(P_\pi f-f)=\frac1{r-l}\int_l^x\int_x^r [f(v)-f(u)]\,dv\,du
 \ \ge\ (\min_{[l,r]} d)\,(x-l)(r-x)/2.
$$
Thus $p_n\ge0$ with zero endpoints, and scaled squared bias is exactly $\int p_n'^2$. Along a subsequence realizing the lower limit we have uniform convergence to some $p$ and weak convergence in $H^1$ by bounded energy. This gives the first integral by lower semicontinuity. Integrating the bin inequality gives $E_\pi\sum_I |I|^3=O(h^2)$.

To get the second integral, fix a subinterval $J$. Retain only bins wholly inside $J$ in $K$, giving $K_J$. Write
$$
 m=E_\pi\sum_{I\subset J}|I|,\qquad S=E_\pi\sum_{I\subset J}|I|^3
 \le \frac{12h^2}{\min_J d}\int_J p_n .
$$
Here $m\to |J|$ since at most two crossing bins are lost and the expected largest length tends to zero. Extend $K_J$ by zero. Average it along lines of constant displacement, so that even a nonstationary partition gives a mixture of triangles,
$$
 \int_J K_J(x,x+z)\,dx=E_\pi\sum_{I\subset J}|I|\tau_{|I|}(z).
$$
In the mixture divided by $m$, the mean **squared length** is $S/m$. The shape inequality only needs this moment. Its proof also works if the expected number of bins is infinite, with the inequality trivial for infinite squared kernel norm. Cauchy–Schwarz in $x$ and the shape inequality in A give
$$
 \iint_{J^2} K^2\ge \iint K_J^2\ge \frac{2m^{5/2}}{3|J|\sqrt S}.
$$
Multiply by $h\min_J f$ and sum over a fixed partition into blocks $J$. Passing to the limit gives at least
$$
 \frac1{3\sqrt3}\sum_J |J|\,(\min_J f)
 \sqrt{\frac{\min_J d}{|J|^{-1}\int_J p}} .
$$
Use zero for a block with $\min_J f=0$. Refine the blocks and apply Fatou. This gives the second integral since $h^{-4}/n=h$ and the subtracted variance term vanishes. In particular this bound did not assume any local limiting grid.

**Upper bound.** The minimum exists by compactness as above and Fatou, using $x(1-x)$ as a finite competitor. Strict convexity gives uniqueness. It suffices to approach the minimum with smooth $p$ positive inside and with simple zeros at the ends. Indeed first add $\epsilon x(1-x)$ to the minimizer, then approximate the original nonnegative part by nonnegative smooth compactly supported functions in $H^1_0$ (shrink its zero extension into the interior and mollify). For fixed $\epsilon$, dominated convergence applies with majorant $C_\epsilon/\sqrt{x(1-x)}$. Finally let $\epsilon$ decrease to zero.

For each such $p$ prescribe the local width $h v(x)$ by
$$
 v=\sqrt{12p/d},\qquad Z=\int_0^1\frac{dx}{v(x)},\qquad
 \phi^{-1}(x)=Z^{-1}\int_0^x\frac{du}{v(u)},\qquad s=h/Z .
$$
Then $Z<\infty$, $\phi'=Z v\circ\phi$ vanishes at the ends, and $\phi''=Z^2(v^2)'\circ\phi/2$ extends continuously. B with $L=1$ gives limiting scaled bias $p'$ and scaled variance $(2/3)\int f/v$. These are exactly the two costs above. Take the limit for each map before taking the infimum. $\square$

### Learning the widths from a pilot

**Corollary to D (Paper).** A rule that does not know $f$ attains the sharp limit in D at every $C^2$ density with $|f'|$ bounded away from zero. It has risk $O(n^{-4/5})$ at every $H^2$ density. Two pilot groups choose the map. We can then count **all** observations, including both pilots. This is an asymptotic construction, with no claim about the best pilot size in practice.

The difficulty is that a small pilot gives a noisy histogram. Scoring its own squared error would charge the map for the pilot's sampling variance. Instead use the **product of two independent fits** to estimate squared bias up to a common offset, then charge for the variance at the remaining sample size.

**Candidates.** For large $n$ take two pilot groups of size $m=\lfloor n^{19/20}/4\rfloor$ each, leaving $N=n-2m$. The exponent is one convenient choice between $9/10$ and 1. Enumerate polynomials $r$ that have rational coefficients and are strictly positive on $[0,1]$, starting with $r=1$. Use the first $\lfloor\log n\rfloor$, omitting any with $Z>\log n$. For each use
$$
 v^2=x(1-x)r(x)
$$
in the map at the end of D, with $h=N^{-1/5}$. Average $B=\lceil N^{1/5}\log N\rceil$ equally spaced phases as in C with $\alpha=1/2$. Denote each resulting deterministic kernel by $K$ and its integral operator by $T$. Every fixed candidate eventually enters. For small $n$ before the rule is defined use the opening recipe.

**Selection.** Let $P_1,P_2$ denote the two empirical pilot measures, $g_i(x)=P_i K(x,\cdot)$, and $\tilde f$ the first pilot's ordinary histogram on $\lceil m^{1/4}\rceil$ equal bins. Minimize
$$
 S_K=\langle g_1,g_2\rangle-P_1 g_2-P_2 g_1
     +\frac1N\iint K(x,y)^2\tilde f(y)\,dx\,dy
$$
over the candidates, breaking ties in list order. Keep the selected cuts and fit the forest to all $n$ observations.

**Proof.** Write $P$ for the law with density $f$, $b=Tf-f$ and $H(x,y)$ for the kernel of $T^2-2T$. The first three terms of the score equal $P_1 P_2 H$, integrating the arguments separately. Add the common random quantity $\|f\|_2^2+(P_1+P_2-2P)f$. Expanding each empirical measure about $P$ now gives
$$
 \|b\|_2^2+(P_1+P_2-2P)(T-I)b+(P_1-P)(P_2-P)H .
$$
Here $PH$ in one argument is $(T^2-2T)f$ by symmetry. The linear term has second moment at most $C\|b\|_2^2/m$ since $T$ is a contraction and $f$ is bounded. Its absolute value is bounded by $\|b\|_2^2/\log n$ plus a remainder of expectation $O((\log n)/m)$, by $|z|\le a+z^2/(4a)$ with $a=\|b\|_2^2/\log n$ (use zero for $b=0$).

Let $J_K=\iint K^2$. Jensen and the bin count give $J_K\le 2+ZN^{1/5}$. Applying $T$ to each column of $K$ gives $\iint H^2\le9J_K$. Centering $H$ in both variables under $P$ can only decrease its $L^2(P\times P)$ norm. In the centered double sum only identical index pairs contribute to the second moment by independence. Hence the last term has expected absolute value at most $3\|f\|_\infty\sqrt{J_K}/m$.

Finally $E\|\tilde f-f\|_\infty=O(m^{-1/4})$. The bias is bounded by the Lipschitz constant times the bin width, and the expected maximum fluctuation is at most the square root of the sum of the height variances. Thus the last part of $S_K$ estimates the integrated variance to expected absolute error $O((1+J_K m^{-1/4})/N)$, including the omitted subtraction $\|Tf\|_2^2/N$.

Summing all remainders over the menu still gives $o(n^{-4/5})$. Consequently the centered scores differ from the true $N$-sample risks by at most a $1/\log n$ fraction of those risks plus a common error of expected size $o(n^{-4/5})$. The selected risk in expectation is at most $(1+o(1))$ times the best candidate risk plus $o(n^{-4/5})$. By independence this proves the comparison for the fit $\hat f_N$ using only the $N$ observations outside the pilots.

Apply C separately to each fixed candidate. The first gives the rate. For the sharp limit, each smooth competitor $p$ with simple zeros in D gives a positive $C^1$ function $12p/(d\,x(1-x))$ on the closed interval by continuation. Approximate it in $C^1$ by positive rational polynomials (approximate the derivative and integrate). Both costs in D converge, using $C/\sqrt{x(1-x)}$ for domination in the second. Thus the menu approaches the upper bound, and D bounds the risk of $\hat f_N$ from below conditionally on the pilots since $N\sim n$.

**Counting the pilots too.** For the selected map the difference $\hat f_n-\hat f_N$ equals $(m/n)(g_1+g_2-2\hat f_N)$. For a *fixed* map all three fits have the same mean $Tf$. By the variance identity in B the expected squared difference is at most $C(m/n)^2 J_K/m$. The selected squared difference is bounded by the sum over all candidates, so
$$
 E\|\hat f_n-\hat f_N\|_2^2
 \le C\,\frac{m}{n^2} N^{1/5}(\log n)^2=o(n^{-4/5}).
$$
The triangle inequality for root mean squared error transfers both conclusions to the full sample. This last step uses the size of the menu, without assuming independence after selection. $\square$

## E. Optimal widths and the gain over ASH

**The short answer.** A location with a steeper slope usually needs narrower bins. The factor multiplying $1/\sqrt{|f'|}$ has to be solved for across a whole interval. On the ramp $2x$ this gives about **10% less risk** than optimally scaling the sine map. Against optimally tuned ordinary ASH the gain depends on $n$, since the two rates differ. With flat endpoint slopes both rates are $n^{-4/5}$, and the gain can still be arbitrarily close to 100%. See the [numbers](#how-much-does-it-save) and the [finite-sample comparison](#tuning-at-finite-sample-sizes).

![Optimal local widths on the ramp and a density with an oscillating slope](widths.svg)

*Simulation. Divide the vertical scale by $n^{1/5}$ for local widths. Ticks show the cuts of one half-shifted grid with the optimized profile at $n=16^5$. The ramp is compared with the tuned sine map and $f_3$ with tuned ordinary ASH. The right panel shows interior values, stopping $0.001$ short of each end.*

### The width equation

**Result E (Paper).** Let $f$ be a $C^2$ density with finitely many zeros of $f'$. Split at the interior zeros. On each resulting interval $J=(l,r)$ set
$$
 d=|f'|,\qquad a=\frac{f\sqrt d}{3\sqrt3}.
$$
Solve for the positive function $p$ with zero endpoint values,
$$
 -p''(x)=\frac{a(x)}{4p(x)^{3/2}},\qquad p(l)=p(r)=0 .
$$
Then the optimal local width, including its scale, is
$$
 \boxed{\quad h_n(x)=n^{-1/5}v_*(x),\qquad v_*(x)=\sqrt{12p(x)/d(x)}.\quad}
$$
Use this formula in the **interior** of each $J$. The optimal leading risk constant is $C_{\rm opt}=5\sum_J\int_J p'^2$.

* This is the infimum of the $n^{-4/5}$ constants over fixed smooth changes of coordinates as in B, with arbitrary global scale and continuous averaging of shifts. The same constants hold for the spaced shifts in C when $B/n^{1/5}\to\infty$. A singular profile denotes a limit of smooth designs.
* The constant is sharp over **all** blind forests for $d>0$ on $(0,1)$, even with zero endpoint slopes. This also holds if $f$ is symmetric about $1/2$ and $d>0$ on $(0,1/2)$. For general changes of sign the claim is restricted to the mapped grids.
* To turn a regularized $v$ into bins, space the cuts $n^{-1/5}$ apart in $z(x)=\int_0^x 1/v(u)\,du$. Shift in $z$, transform the cuts back, and count in $x$. Equivalently use the normalized map in D. Simply evaluating a kernel with bandwidth $h_n(x)$ at each query gives a different estimator.

**Why it is a boundary value problem.** For local width $n^{-1/5}v$ the leading constant from B with $L=1$ is
$$
 \mathcal C(v)=\frac1{144}\int_0^1 [(v^2 f')']^2+\frac23\int_0^1 f/v .
$$
Writing $p=dv^2/12$ gives exactly $\int_J(p'^2+a/\sqrt p)$ on each interval. The product vanishes at the outer endpoints by the map and at the inner ones by the slope. The derivative term couples neighboring widths. In particular the rule that optimizes a **single** histogram by minimizing its loss separately at each $x$ does not apply.

Existence and strict convexity follow as in D on each $J$. The minimizer is concave. Indeed, adding $t\eta$ with $\eta\ge0$ smooth of compact support and $t>0$ cannot increase the second term, so $\int p'\eta'\ge0$ by optimality. Finite cost precludes $p\equiv0$, hence $p>0$ inside. Both signs of variation on compact subintervals now give the displayed equation and interior $C^2$ regularity. Two positive solutions cannot differ since their difference would have positive second derivative at a positive interior maximum. Varying $p$ by a scalar gives $\int a/\sqrt p=4\int p'^2$.

**Approximation at zeros of the slope.** Approximate each $p$ by a nonnegative smooth $b_J$ of compact support in $J$ in $H^1_0$, as in D. Use
$$
 v^2=\epsilon x(1-x)+12\sum_J b_J/d ,
$$
extending each quotient by zero outside its support. This is $C^1$ with simple outer zeros. It gives a valid $C^2$ map by D. At fixed $\epsilon>0$ the induced functions $dv^2/12$ converge in $H^1$ to $p+\epsilon d x(1-x)/12$ interval by interval. Dominated convergence applies to $f/v$ using the first summand. Then let $\epsilon\downarrow0$ by monotone convergence for the variance. This proves equality of the infima even when $v_*$ has no finite limit at a critical point.

**Lower bound beyond mapped grids.** For a strictly increasing target the block argument of D only needs $\min_J d>0$ on compact interior blocks. Indeed $e\to0$ in D forces the expected largest bin length to tend to zero. For each $\delta>0$ the projection loss on a bin of length at least $\delta$ has a positive minimum by compactness and strict monotonicity. Thus the lost lengths still vanish. Use interior blocks and exhaust $(0,1)$.

For a symmetric target replace $K$ by its average with the reflected kernel $K(1-x,1-y)$ and keep the name $K$. This can only improve squared risk by convexity. On the left half the operator on symmetric functions has symmetric kernel $K(x,y)+K(x,1-y)$ with row mass one. For a target increasing on that half,
$$
 \int_0^x (Tf-f)=\int_0^x\int_x^{1/2} [K(u,v)+K(u,1-v)](f(v)-f(u))\,dv\,du .
$$
This is nonnegative, vanishes at both ends of the half and dominates the contributions of bins wholly inside any left-half block containing $x$. For a decreasing target reverse the sign. The largest bin still tends to zero in mean by the same compactness argument, since no interval is flat. Apply the block argument of D on the left half to the **symmetrized** kernel before folding, keeping only whole bins there, then double both integrals by symmetry. This proves the stated sharpness. $\square$

### What happens at an end?

**Endpoint law (Paper).** Suppose $d$ is bounded away from zero on $[0,1]$. At a positive-density end, with $u$ the distance to it and $a_0$ the endpoint value of $a$,
$$
 p\sim (5\sqrt{a_0}\,u/4)^{4/5},\qquad v_*\asymp u^{2/5}.
$$
At a zero-density end $p\sim c u$ with $0<c<\infty$, so $v_*\asymp u^{1/2}$. Thus even the straight line $2x$ calls for **different powers at its two ends**.

*Proof.* Near the left end $p'>0$. Multiply the equation by $2p'$ and integrate to a small fixed interior point. Bounding $a$ there by $a_0\pm\epsilon$ gives $p'^2\sim a_0/\sqrt p$ when $a_0>0$. Integrate $(p^{5/4})'$ to get the formula. When $f(0)=0$, $a=O(u)$ and concavity gives $p\ge c_1 u$. Thus $p''=O(u^{-1/2})$ and $p'(0+)$ is finite and positive. Reflect for the other end.

In this case the optimal map itself works for the infinite forest. Its derivative vanishes at both ends. Its second derivative belongs to $L^2(dt)$ since, up to a constant, its squared integral is $\int [(v_*^2)']^2/v_*$ by D. The estimates above bound that integrand by $O(u^{-4/5})$ or $O(u^{-1/2})$. In B the constant extension then has second derivative in $L^2$. For $L=1$ the phase-averaged midpoint displacement is the centered uniform average of $\phi$ over $[t-s,t+s]$ minus $\phi(t)$. Divided by $s^2$ this converges to $\phi''/6$ in $L^2(dt)$ by Taylor's integral formula and translation continuity, hence in $L^2(dx)$ since $\phi'$ is bounded. The second-moment and variance arguments use only bounded continuous $\phi'$ positive in the interior. $\square$

### How much does it save?

**Benchmarks (Paper).** Ordinary ASH here means the continuous uniform shift of a grid of spacing $s$, clipped to $[0,1]$ with each edge bin divided by its actual length. This choice matters. Periodic wrapping, signed boundary kernels and corrections based on extra smoothness are different competitors. The second benchmark is the sine map of B, also averaged continuously. Optimize $s$ separately for each.

For ordinary ASH and a density as in E, minimize $A s^j+2/(3ns)$ with
$$
 (j,A)=
 \begin{cases}
 (3,(f'(0)^2+f'(1)^2)/80), & \text{at least one slope nonzero},\\
 (4,\int_0^1(f'')^2/144), & \text{both slopes zero}.
 \end{cases}
$$
The first case follows from A. For the second, the interior uses the triangle. On the two strips of length $s$ the linear bias term is $O(s^2)$ since $f'$ vanishes at the ends. The quadratic remainder is uniformly $O(s^2)$. The variance proof of B also works for the identity map. Thus $s_{\rm opt}\sim(2/(3jAn))^{1/(j+1)}$. For either benchmark a minimizing sequence must have $s\to0$ for nonconstant $f$. The mean one-tree projection error is continuous and positive at every fixed $s>0$ and tends to the one-bin error as $s\to\infty$, so the squared bias bound in D excludes larger scales.

**Simulation.** [Reproduce all comparisons](../sim/widths.py). Entries are leading mean integrated squared error (MISE) constants at the indicated power. The savings are fractions of risk, $1-C_{\rm opt}/C_{\rm benchmark}$, only where the powers agree.

| Density | ASH $n^{-3/4}$ | ASH $n^{-4/5}$ | Sine $n^{-4/5}$ | Optimal $n^{-4/5}$ | Saved vs ASH | Saved vs sine |
|:--|--:|--:|--:|--:|--:|--:|
| $1/2+x$ | 0.5148 | | 0.8853 | 0.8231 | | 7.0% |
| $2x$ | 0.7280 | | 1.1681 | 1.0566 | | 9.6% |
| $6x(1-x)$ | 1.2610 | | 1.3002 | 1.2435 | | 4.4% |
| $1-0.9\cos(\pi x)$ | | 0.9204 | 1.3187 | 0.8768 | 4.7% | 33.5% |
| $f_3$ | | 1.5336 | 2.1082 | 0.8388 | 45.3% | 60.2% |
| $f_{10}$ | | 2.4340 | 3.3254 | 0.8417 | 65.4% | 74.7% |

For the first three rows the risk ratio to ordinary ASH tends to zero **slowly**, as $(C_{\rm opt}/C_{\rm ASH})n^{-1/20}$. For example on the ramp it is asymptotic to $1.451\,n^{-1/20}$. Comparing just the two constants would reverse the conclusion. For the cosine density, using the sine map increases risk because the ends already have zero slope.

**How large can the gain be? (Paper)** For integers $k\ge1$, take the density determined by $f_k(1/2)=1$ and
$$
 f_k'(x)=0.9\pi\sin(\pi x)\,[1+0.8\cos(2k\pi x)].
$$
The derivative is symmetric, so the integral of $f_k$ is one. The left endpoint is $0.1+0.72/(4k^2-1)>0$. The densities are increasing, with flat ends. They approach the cosine uniformly as $k\to\infty$, while the slopes keep oscillating.

Here $\int(f_k'')^2\asymp k^2$ by differentiating and integrating the squared oscillatory term. Thus the optimized ordinary ASH constant grows as $k^{2/5}$. But even the simple candidate
$$
 v_k(x)^2=\frac{x(1-x)}{1+0.8\cos(2k\pi x)}
$$
keeps both costs in $\mathcal C$ bounded. The bracket cancels in $v_k^2 f_k'$ and $f_k/v_k$ is bounded by $C/\sqrt{x(1-x)}$. The ratio can therefore be arbitrarily small **even at the same rate**. Take $n\to\infty$ at fixed $k$ first. This says nothing uniform over a fixed smoothness ball or about the cost of estimating a fine ripple from a small sample.

### Tuning at finite sample sizes

**Simulation.** The entries below are percentages of MISE saved relative to ordinary ASH. The width profile is computed with the **true density**. These are oracle gains. No pilot is fitted. All methods use 512 evenly spaced phases, and we tune the overall scale of every method separately at every $n$.

| Density | $10^4$ | $10^6$ | $10^8$ |
|:--|--:|--:|--:|
| $2x$ | 14.7% | 29.7% | 43.1% |
| $1-0.9\cos(\pi x)$ | 5.8% | 5.1% | 4.9% |
| $f_3$ | 46.3% | 45.5% | 45.6% |
| $f_{10}$ | 33.6% | 57.0% | 59.0% |

For example on the ramp at $10^6$, the risks times $n^{4/5}$ are 1.407 for ordinary ASH, 1.100 for the sine map and 0.989 for the optimized profile. The extra gain over the sine map is about 10.1%. For $f_{10}$ at $10^4$ ordinary ASH favors a spacing of about $0.144$, longer than one period $0.1$ of the slope modulation. The limiting 65.4% saving is a poor forecast there.

**How the numbers were checked.**

1. Discretize the equation on each monotone interval using linear elements with nodal quadrature and a grid finer near both ends. Solve by damped Newton steps with a tridiagonal matrix. Evaluate the continuous objective on the interpolated $p$ by separate quadrature. Check that the variance term is four times the bias term.
2. For a second check use the lower bound below with $z$ linearly interpolating the slopes of $p$ at cell midpoints, constant out to the ends. With 8192 cells per interval the two numerical values differ by less than $5\cdot10^{-7}$ in every example. Quadrature and roundoff are not certified.
3. For the finite comparison, use 4096 cells and invert the integrated $1/v_*$ by monotone cubic interpolation. Search the mean number of cuts per tree at 41 log-spaced points from $1/6$ to 3 times each asymptotic prescription. Refine local minima, rounding to multiples of $1/512$. This is numerical tuning of the global scale, without reoptimizing the shape for each $n$. Integrate the loss over the union of cuts and use the overlap formula in C. The code sums the products by moving sums and checks them against direct pair summation. No observation samples are simulated. Repeating with 1024 phases and 8192 cells changed the displayed savings by at most 0.06 percentage points before rounding.

**Dual check (Paper).** For any nonincreasing $z\in H^1(J)$ with $q=-z'$,
$$
 \int_J \bigl[p'^2+a/\sqrt p\bigr]\ \ge\
 \int_J \left[6(a/4)^{2/3}q^{1/3}-z^2\right].
$$
Use $p'^2\ge 2zp'-z^2$, integrate by parts with $p=0$ at the ends and minimize $2qp+a/\sqrt p$ pointwise.

**Exact ramp check (Paper).** For $2x$ and continuous ordinary ASH with $0<s\le1/2$,
$$
 R(s)=s^3/10+\frac1n\left(\frac{2}{3s}-\frac{13}{18}+\frac{2s^2}3-\frac{13s^3}{30}\right).
$$
Indeed A gives bias $(s-x)^2/(2s)$ on the left strip, its negative reflected on the right, and zero elsewhere. This gives both the squared bias and $\|Tf\|_2^2=4/3-2s^2/3+13s^3/30$. By reflection the kernel square integrates against $2y$ just as against 1. The triangle restricted to the unit square gives $2/(3s)-1/6$. On $0<x=su<y=sv<s$ the actual kernel times $s$ is $u-\log v$, integrating over shifted left endpoints. Correcting both corners and both orders adds
$$
 4\int_0^1\int_0^v [(u-\log v)^2-(1-v+u)^2]\,du\,dv=7/9 .
$$
Subtract the squared mean as in B. At $n=10^6$ the minimum gives $s\simeq0.03861$ and $n^{4/5}R\simeq1.4071$. Spacings above $1/2$ cannot help at this $n$ since the absolute bias is nondecreasing in $s$ at each $x$ by A.

## F. How much of the gain can we learn?

**Simulation.** Almost all of it on the ramp and the beta density, even at $n=10^4$. The fine ripple $f_{10}$ is different. The same method recovers **7%, 46% and 94%** of the oracle gain at $10^4$, $10^5$ and $10^6$ observations respectively. Missing a ripple can even make a learned forest worse than optimally tuned ASH. These are results for a particular pilot and finite grids. The [corollary to D](#learning-the-widths-from-a-pilot) uses a different construction.

![Recovery of the oracle gain and risk saved over ASH with the same pilot, by sample size and density](recovery.svg)

*Each point uses 768 independent samples shared across methods. The left panel compares with two designs tuned using the truth. On the right both fits use the same sample to tune the scale. Bars measure Monte Carlo uncertainty in the reported averages.*

### Two ways to measure the gain

Let $A$ be the MISE of **ordinary ASH** and $O$ that of the **oracle profile** from E. Both use the truth to tune a single global spacing before any data are drawn. The oracle uses the optimal asymptotic shape, with no claim that it minimizes finite-sample risk over all shapes. Write $R$ for the risk of the learned forest and $S$ for the risk of ASH tuned by the same pilot.

* **Recovery** is $(A-R)/(A-O)$. Zero means matching optimally tuned ASH and one means matching the oracle. Negative values count losses in units of the oracle improvement. Values slightly above one are possible because of sampling error and the restriction to a fixed oracle shape.
* **Savings in practice** are $1-R/S$. This comparison isolates the benefit of changing the grid when the density is unknown. A high recovery can represent a small saving on an easy target. On the cosine at a million observations the oracle only saves about 5% in the first place.

The table gives recovery in percent, with one paired Monte Carlo standard error in percentage points. The last column gives the three savings in practice, in the same order.

| Density | $10^4$ | $10^5$ | $10^6$ | Saved vs pilot ASH |
|:--|--:|--:|--:|--:|
| $2x$ | 99.5 ± 0.5 | 100.3 ± 0.1 | 100.03 ± 0.02 | 15.1%, 22.9%, 28.8% |
| $6x(1-x)$ | 98.7 ± 0.2 | 98.6 ± 0.1 | 99.0 ± 0.1 | 41.2%, 45.5%, 51.1% |
| Cosine | 88.1 ± 3.8 | 91.2 ± 3.3 | 97.6 ± 1.2 | 5.9%, 4.8%, 5.2% |
| $f_3$ | 67.2 ± 2.5 | 93.6 ± 0.4 | 97.8 ± 0.1 | 34.7%, 43.7%, 43.9% |
| $f_{10}$ | 6.6 ± 1.0 | 46.1 ± 3.3 | 94.0 ± 0.3 | 2.6%, 34.6%, 53.8% |
| Ripple 4.7 | -76.1 ± 1.6 | 44.4 ± 2.1 | 71.1 ± 0.7 | 0.6%, 23.5%, 38.6% |
| Sigmoid | 25.7 ± 2.1 | 59.0 ± 1.1 | 60.6 ± 0.8 | 23.3%, 40.8%, 42.3% |
| Two peaks | 51.5 ± 1.6 | 57.9 ± 0.9 | 83.2 ± 0.5 | 8.8%, 9.9%, 11.7% |

**Where it fails.** For ripple 4.7 at $10^4$ the weighted pilot keeps only the first cosine in 66% of samples. It gives ASH 8.35 cuts per tree on average, well below the 12.17 favored by the truth. Both pilot fits suffer. The learned forest saves just $0.6\pm0.5$ percent against pilot ASH and costs about **37% more** than optimally tuned ASH. In this case even cross-validated ASH does better than the learned forest. Letting the pilot choose a simpler grid provides little protection. It chooses the learned map in at least 98.8% of samples in every setting.

### What changes with the pilot?

At $n=10^5$ these are risks multiplied by $n^{4/5}$. $A,O$ use integrated expected losses. The other columns are Monte Carlo means. “Weighted choice” is the default described below.

| Density | $A$ | $O$ | ASH, CV | ASH, pilot | Sine, pilot | Polynomial | Unweighted | Weighted choice |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|
| $2x$ | 1.224 | 0.951 | 1.429 | 1.245 | 1.054 | 0.965 | 0.958 | 0.959 |
| $6x(1-x)$ | 2.105 | 1.122 | 2.266 | 2.138 | 1.215 | 1.174 | 1.173 | 1.164 |
| Cosine | 0.843 | 0.797 | 0.965 | 0.838 | 1.187 | 0.854 | 0.804 | 0.798 |
| $f_3$ | 1.432 | 0.780 | 1.561 | 1.413 | 1.945 | 1.207 | 0.837 | 0.796 |
| $f_{10}$ | 2.181 | 1.000 | 2.388 | 2.462 | 3.160 | 3.936 | 2.055 | 1.610 |
| Ripple 4.7 | 1.686 | 0.820 | 1.839 | 1.697 | 2.289 | 1.668 | 1.306 | 1.298 |
| Sigmoid | 1.404 | 0.432 | 1.567 | 1.416 | 1.978 | 1.152 | 0.870 | 0.838 |
| Two peaks | 3.394 | 2.914 | 3.532 | 3.454 | 3.578 | 3.110 | 3.092 | 3.113 |

On $f_{10}$, weighting brings the scaled risk down from 2.055 to 1.610. Here the weighted pilot keeps just the first cosine 15% of the time, down from 96% at $10^4$. A fixed polynomial ceiling can hurt even more as the sample grows. At $10^6$ the degree-24 rule has scaled risk 10.207 against 2.322 for optimally tuned ASH. For the two peaks at $10^5$, the unweighted pilot has slightly lower estimated risk.

**Why a fine ripple is hard to see.** For $k=3,10$ the modulation of $f_k'$ in E adds just two orthonormal cosine coefficients to the density, of magnitudes $0.36/(\sqrt2(2k\pm1))$. Their squared sizes times $n$ at $n=10^4$ are 25.9 and 13.2 for $k=3$ but only 1.8 and 1.5 for $k=10$. The unweighted pilot charges 12.3 per cosine at that sample size. At $10^5$ the latter signals are 18.0 and 14.7 against a charge of 13.5. This compares population coefficients with the penalty, ignoring grouping and sampling noise. It explains why the **density** can look nearly right while the **slope** still gives poor widths. The weighted fit has a different selection statistic.

### How to fit the widths

The [fitter](../sim/learn.py) only needs the sample. The default (`guard`) applies the following steps.

1. Group the observations into 512 equal cells and fit a smooth pilot as described below. Estimate the slope by differences on the grid. Find its sign reversals by interpolation.
2. Solve the [width equation](#the-width-equation) with the estimated density and absolute slope between successive turns and endpoints. Integrate $1/v$ by midpoints and invert the normalized cumulative integral to get the map $\phi$. Use the identity if the pilot is flat.
3. For each map, choose the mean number of cuts per tree $m$ from $n^{1/5}2^{j/6}$, $-6\le j\le 16$, rounded to multiples of $1/128$. Let $T_{\phi,m}$ be the average of the 128 bin-averaging operators. For pilot $g$ minimize

   $$
   \|T_{\phi,m}g-g\|_2^2+\frac{2m}{3n}\int_0^1 g(\phi(t))\,dt.
   $$

   The first term uses the actual clipped bins. The code interpolates the pilot CDF linearly and drops the common $\|g\|_2^2$. The second approximates integrated variance by the leading term in B with 256 midpoint evaluations. This is a plug-in criterion. It ignores the dependence of the map on the sample.
4. Compare the learned map (`ode`), ordinary ASH (`ash`) and the fixed sine map (`sine`) by this same score. Count **all** observations in each selected histogram using the original, ungrouped sample. Average the heights. The pilot influences the cuts only.

**Three pilots.** Use shifted orthonormal Legendre polynomials through degree 24 and $\sqrt2\cos(j\pi x)$ through $j=48$, both with constant term one. Evaluate empirical coefficients $c_j$ at cell midpoints.

* `poly` chooses the polynomial prefix maximizing $\sum_{j\le J}(nc_j^2-3.5)$, including $J=0$.
* `raw` uses a charge of $\log n$ per polynomial term. It also tries the cosine series, keeping terms individually if $nc_j^2>2\log 48+\tfrac12\log n$. Choose the family with larger total gain after charges.
* The **weighted** pilot starts from `raw`. Regress the cell heights minus one on the same bases with weights $1/\max(0.1,g_{\rm raw})$ to give less noisy cells more influence. Score by $n$ times the decrease in mean weighted squared residual, less the same charges. Search all polynomial prefixes. For cosines add the term giving the largest decrease after refitting until none pays its charge. Again take the better family. All three pilots use the slope before flooring fitted values at 0.001 and rescale both by the resulting mass.

`poly` and `raw` each use their own map and score in steps 2–3. As a separate approach, `cv` tunes ASH by least-squares leave-one-out cross-validation. `cv_both` also allows the sine map. These maps are fixed before observing data. With bin counts $N_I$ across $B$ trees the score is
$$
 \|\hat f\|_2^2-\frac{2}{Bn(n-1)}\sum_{\text{trees}}\sum_I\frac{N_I(N_I-1)}{|I|}.
$$
Applying this shortcut to a learned map would omit the effect of refitting the pilot.

### Design and uncertainty

The first five densities in the tables have exact expansions in the pilot families before grouping and flooring. Three others test how much that matters.

* Ripple 4.7 uses the derivative in [E](#how-much-does-it-save) at noninteger $k=4.7$, choosing the additive constant for mass one.
* The sigmoid is $1+0.65(u-\int_0^1 u)$ for $u(x)=\tanh(10(x-0.43))$.
* Two peaks mix normals with means 0.28 and 0.71 and standard deviations 0.065 and 0.12, each truncated to $[0,1]$ and normalized, with weights 0.4 and 0.6. Here E optimizes within mapped grids.

The [experiment](../sim/recovery.py) uses 128 evenly spaced phases throughout, fewer than the 512 in E to keep simulation costs down. Recompute $A,O$ by the overlap formula in C, searching 41 log-spaced scales from $n^{1/5}/3$ to $6n^{1/5}$ and refining local minima. The [CSV](../sim/recovery.csv) records seeds and results for every method. The pilot families and penalties were explored on preliminary runs with different seeds. The final range of scales was widened for all data-driven methods after the two-peak example reached the initial upper limit. Neither `ash` nor `ode` selected an endpoint in the reported runs. The comparison is exploratory.

Generate sorted uniforms by normalized exponential spacings. The rank at edge $x$ equals the number of uniforms below $F(x)$. This implements inverse sampling without numerical inversion. Each method sees the same observations. For successive union edges $x_i$ and heights $h_i$ compute the integrated squared error
$$
 L=\int f^2+\sum_i h_i\big[h_i(x_{i+1}-x_i)-2(F(x_{i+1})-F(x_i))\big].
$$
Use analytic CDFs and numerical quadrature for $\int f^2$. No evaluation grid is needed for the loss.

The oracle risk is available numerically, so we estimate recovery by $1-\overline{(L-L_O)}/(A-O)$. Its standard error is the sample standard deviation of the paired differences divided by $\sqrt{768}(A-O)$. Pairing is especially useful when the fitted and oracle widths nearly coincide. Savings use the ratio of the two sample means with a paired delta-method standard error. Across all 48 fixed reference fits, the raw mean is within 2.32 Monte Carlo standard errors of the overlap calculation. The CSV scales all losses and risks by $n^{4/5}$, which cancels in both ratios. `mean` reports raw Monte Carlo means, so ratios formed directly from them can differ slightly from the paired recovery estimates. The `guard` rows also give the model and map selection frequencies, mean cut counts (`m_*`) and scale search endpoint frequencies (`end_*`).

## G. Can we match asymmetric kernels?

**Yes at a chosen point.** At zero, randomizing the width of the first bin gives the [beta kernel](../../oracle/notes/asymmetric-kernels.md) exactly. **One ordinary forest cannot match the beta family across the interval**, even asymptotically on the kernel's own scale. There is a way to match it if we separate the bins that collect counts from those that display them. Every tree still gives a density. The average has the beta kernel's Gaussian interior and its entire gamma boundary layer, including between integer ranks.

Write $x$ for the query and $y$ for the observation. The target with Chen's $b=1/m$ is the density
$$
 B_m(x,y)=\operatorname{Beta}(1+mx,1+m(1-x))(y).
$$
Kernel convergence here concerns the **shape** of a row as it shrinks. Weak convergence of the original row to a point mass at $x$ would miss the distinction.

### What ordinary bins allow

**Result G1 (Paper).** At one fixed $x$, every row is unimodal with a mode at $x$, up to null sets. Every continuous density of this kind is attainable exactly, and every such unimodal density is attainable in $L^1$ closure. But suppose that along $s\downarrow0$, for almost every interior $x$, the probability densities
$$
 s K_s(x,x+su)
$$
converge weakly in $u$ to densities $k_x$, extending rows by zero outside the domain. Then almost every $k_x$ is even and convex on $(0,\infty)$, in the sense of versions. This holds for **arbitrary** laws on finite interval partitions, changing with $s$. The conclusion also holds for limits in units of $s v(x)$ for any fixed positive finite $v(x)$ by rescaling. The same law must supply all query points at a given $s$.

*Proof at one point.* Each tree gives a uniform density on an interval containing $x$. Conversely let $q$ be the desired density. Draw a level $t$ with density $|I_t|$, where $I_t=\{y:q(y)>t\}$. This integrates to one. Make $I_t$ the bin at $x$ and complete the partition arbitrarily. Averaging its height gives $\int_0^\infty 1_{I_t}(y)\,dt=q(y)$. For a continuous density every nonempty superlevel interval contains a relative neighborhood of $x$. In general, enlarge each interval by $\epsilon$ on both sides within the domain, keeping the level law fixed. The resulting uniforms converge in $L^1$ for each positive length, so their mixture does too by domination. In particular all beta rows have this representation separately.

*Proof across locations.* For any interior interval $D$, let $a_I=|I\cap D|$. Integrate the scaled rows over $x$ with both arguments in $D$. The overlap identity in [D](#why-the-constant-involves-a-derivative) now includes partial bins,
$$
 \int_D sK_s(x,x+su)1_D(x+su)\,dx
 = E_\pi\sum_{I\in\pi}\frac{s}{|I|}(a_I-s|u|)_+ .
$$
This is even and convex for $u>0$. For tests of compact support the restriction on the second argument costs only a strip of length $O(s)$ in $x$. Thus the weak limit is $\int_D k_x(u)\,dx$. Evenness and nonnegative distributional second derivative on the positive half-line pass to this limit. Differentiate in location by shrinking $D$ to a Lebesgue point, first on a countable dense set of smooth tests and then by approximation. This proves both properties. $\square$

There are two separate obstructions for the beta kernel.

* **Interior.** At fixed $0<x<1$ the row in units of $\sqrt{x(1-x)/m}$ tends to a standard normal density, strictly concave near zero. G1 rules this out even for highly nonstationary designs. A persistently skew interior limit is excluded by evenness alone.
* **Boundary.** At $x=a/m$, rescale $y=z/m$. The target limit is $g(a,z)=z^a e^{-z}/\Gamma(a+1)$ on $z>0$. This follows directly from the beta density and the gamma ratio asymptotic. Every ordinary forest has $K(x,y)=K(y,x)$. So any simultaneous row limit at this scale must be symmetric in $a,z$ almost everywhere, by testing on compact rectangles and integrating the row limits. But $g(1,2)=2e^{-2}$ and $g(2,1)=e^{-1}/2$, and the difference persists on a neighborhood. This obstruction also applies to the gamma kernel on the half-line.

The symmetry is between **two locations**. It does not require the mass to the left and right of a particular query to agree. The argument concerns the kernels of the partitions themselves. A data-dependent estimator can have a different, nonlinear response to changing one observation.

**Exact ends with ordinary bins (Paper).** Give the first width $W$ the law $\operatorname{Beta}(2,m)$. Then
$$
 K(0,y)=E[1_{\{W>y\}}/W]=(m+1)(1-y)^m=B_m(0,y).
$$
For $m>2$ draw the first width, intervening space and last width jointly as $\operatorname{Dirichlet}(2,m-2,2)$. Keep only the cuts of the sine grid of B that fall strictly inside the intervening space. Add the two endpoints of that space as cuts, as in [`endpoint_grid`](../sim/asymmetric.py). This matches both endpoint rows while retaining $O(n^{-4/5})$ MISE for $H^2$ densities with $m\asymp n^{2/5}$ and continuous shifts of spacing $s=m^{-1/2}$.

Indeed, at the left all changes lie before the next old cut after $W$, at most $C(W+s^2)$ since $\sqrt{\phi}$ is Lipschitz. The right end is similar. On each affected side the population heights change by at most a Lipschitz constant times the affected length, using their sum if they overlap. The expected squared $L^2$ change is $O(E(W+s^2)^3)=O(m^{-3})$. The expected bin count stays $O(\sqrt m)$, so Jensen's inequality bounds integrated variance by $O(\sqrt m/n)$. Apply B for the original bias. This adjustment leaves the interior kernel unchanged in the weak limit.

### A histogram construction for the whole beta family

**First try, integer ranks (Paper).** Draw $m$ independent uniform cuts. Put the mass counted in input bin $k$, numbered from zero, into output bin $k$ of a regular grid with $m+1$ cells. At observation $y$ the number of cuts to its left is binomial. Thus the expected output height from this observation is
$$
 (m+1)\binom{m}{k} y^k(1-y)^{m-k}=B_m(k/m,y).
$$
This is exact at all $x=k/m$. It gives the Gaussian limit at any fixed interior point. But at $x=1/(2m)$ the output uses rank zero for $m>1$, giving an exponential limit instead of $\operatorname{Gamma}(3/2,1)$.

**Result G2 (Paper).** Take positive integers $m,J$ and $q=mJ$ equal output cells. The following tree uses $m+2$ input bins.

1. Pick $j$ uniformly from $0,\ldots,J-1$ and put $d=(j+1/2)/J$.
2. Draw consecutive input widths from $\operatorname{Dirichlet}(d,1,\ldots,1,1-d)$ with $m$ ones. Count the data in these bins.
3. Put the empirical mass of middle bin $k=0,\ldots,m-1$ into output cell $kJ+j$, multiplying by $q$ for its height. Spread the combined empirical mass of the two outer bins uniformly over $[0,1]$.

Every tree integrates to one. For the averaged kernel $H_{m,J}$ both row and column integrals are one and
$$
 \boxed{\displaystyle\sup_{0\le x\le1}\|H_{m,J}(x,\cdot)-B_m(x,\cdot)\|_1
 \le \frac{2}{m+1}+\frac{\pi}{2\sqrt3\,J}.}
$$
As $m,J\to\infty$, the rows match in $L^1$ and in $L^2$ after rescaling by the local width $\rho_m(x)=m^{-1}+\sqrt{x(1-x)/m}$. In particular the Gaussian interior and gamma boundary limits above hold in both norms, with reflection at the right end.

*Proof.* Write $p_m(u,y)=B_m(u/m,y)/(m+1)$ for real $0\le u\le m$. For $u=k+d$ the cuts surrounding middle bin $k$ have marginal beta parameters $(u,m+1-u)$ and $(u+1,m-u)$. The difference of their CDFs at $y$ is $p_m(u,y)$, by differentiating and checking at zero. This is the probability of counting $y$ in the bin. Let $x^*$ be the midpoint of the output cell containing $x$. Averaging over shifts gives
$$
 H_{m,J}(x,y)=\frac{m}{m+1}B_m(x^*,y)+r(y),\qquad
 r(y)=1-\frac1J\sum_{i=0}^{q-1}p_m((i+1/2)/J,y).
$$
Here $r$ is the probability that $y$ fell in an outer bin. Thus $0\le r\le1$ and $\int r=1/(m+1)$. This proves the integral claims and accounts for the first term of the bound. It also gives a way to [evaluate the average](../sim/asymmetric.py) without sampling trees.

In the rank variable $u$ the beta row is an exponential family with statistic $\log(y/(1-y))$. Differentiating the normalizer twice shows that the variance of this statistic is
$\psi_1(1+u)+\psi_1(1+m-u)\le\pi^2/3$, since the trigamma function is $\psi_1(v)=\sum_{i\ge0}(v+i)^{-2}$. The $L^1$ norm of the derivative of the row is at most this standard deviation by Cauchy–Schwarz. Now $m|x^*-x|\le1/(2J)$, proving the bound. This argument also justifies the interior claim for integer ranks by using $\psi_1(v)=O(1/v)$ away from zero.

Stirling's bounds at the mode give $\sup_y B_m(x,y)\le C/\rho_m(x)$ uniformly, including the endpoints. Indeed the bound is $C(m+1)^{3/2}/\sqrt{(1+mx)(1+m(1-x))}$. The widths at $x$ and $x^*$ are comparable since $m|x-x^*|\le1$. Thus $\rho_m(x)\|H_{m,J}(x,\cdot)-B_m(x,\cdot)\|_2^2$ is bounded by a constant times the $L^1$ error. For the target itself, Stirling's formula at fixed interior $x$ gives the normal density pointwise in standardized coordinates. The boundary calculation above gives the gamma density. In each case the scaled densities have mass one and are uniformly bounded, so pointwise convergence gives $L^1$ by Scheffé's lemma and then $L^2$. $\square$

![Beta kernel at half a rank and full row errors for integer and fractional ranks](asymmetric.svg)

**Simulation.** At $x=1/(2m)$, take $J=\sqrt m$. The [numerical check](../sim/asymmetric.py) integrates the absolute row error over all of $[0,1]$. From $m=4$ to $1024$ the error falls from 0.2542 to 0.0119 with fractional ranks. With integer ranks it goes from 0.4594 to 0.4204. The code also compares 8,192 random trees with the analytic average on a fixed sample.

### What does matching the kernel cost?

**Result G3 (Paper).** For a density $f\in H^2[0,1]$ and $n,m,J\to\infty$, use the analytic average in G2 on the same $n$ independent observations. Its MISE is
$$
 R=\frac{\|G_f\|_2^2}{m^2}+
 \frac{\sqrt m}{2\sqrt\pi\,n}\int_0^1\frac{f(x)}{\sqrt{x(1-x)}}\,dx
 +o(m^{-2}+\sqrt m/n),
$$
where
$$
 D_f=(1-2x)f'+\tfrac12 x(1-x)f'',\qquad
 G_f=D_f-f+\tfrac12(f(0)+f(1)).
$$
Hence $m\asymp n^{2/5}$ gives $O(n^{-4/5})$. The beta smoother alone has leading bias $D_f/m$. Redistributing the outer counts affects the bias at that very order even though their average fraction under uniform sampling tends to zero. No finite-tree risk claim is made here.

*Proof.* Write $B_m f$ for the integral of the target row against $f$. For $f\in C^2$ the expansion $B_m f=f+D_f/m+o(m^{-1})$ holds uniformly. Indeed for $Y$ from the row at $x$,
$$
 E(Y-x)=\frac{1-2x}{m+2},\quad
 E(Y-x)^2=\frac{x(1-x)}{m}+O(m^{-2}),\quad E(Y-x)^4=O(m^{-2})
$$
by the beta moments $E Y^j=\prod_{i=1}^j(mx+i)/(m+1+i)$. Taylor expansion with the fourth moment to bound the tails gives the claim. Moving to $x^*$ costs $o(m^{-1})$ in this expansion since $J\to\infty$. Multiply by $m/(m+1)$ and add the constant needed to restore the integral. Integration by parts gives $\int D_f=1-(f(0)+f(1))/2$, proving the stated bias.

For $H^2$ use smooth approximation. The operators $m(H_{m,J}-I)$ are uniformly bounded from $H^2$ to $L^2$. In the beta term expand about $x$ even when sampling the row at $x^*$. Both $|E(Y-x)|$ and $E[(Y-x)^2]$ are still $O(1/m)$. The Taylor remainder is bounded by $2|Y-x|^2 M(|f''|)(x)$, where $M$ is the centered Hardy–Littlewood maximal operator after extension by zero. Use its $L^2$ bound and $m\int r<1$ for the added constant.

For variance, integrate $H_{m,J}(x,y)^2 f(y)$ over $x,y$ and subtract the bounded squared norm of the mean as in B. For fixed interior $x$ the standardized $L^2$ limit in G2 gives the inner integral divided by $\sqrt m$ tending to $f(x)/(2\sqrt{\pi x(1-x)})$. The uniform row bound in G2 dominates by $C\|f\|_\infty/\sqrt{x(1-x)}$. Dominated convergence finishes the proof. $\square$

**Ramp check (Paper).** For $f=2x$ we get $G_f=3(1-2x)$ and leading risk $3/m^2+\sqrt{\pi m}/(2n)$. Optimizing gives about $1.8654\,n^{-4/5}$ versus $1.1681\,n^{-4/5}$ for the tuned sine map in B. For a direct check the mean is $1+2\lambda(x^*-1/2)$ with $\lambda=m^2/((m+1)(m+2))$, by reflection and the beta mean. Its squared bias is $[(1-\lambda)^2(1-q^{-2})+q^{-2}]/3$. Reflection also allows replacing $2y$ by 1 in the integrated kernel square. Expanding G2 then gives
$$
 \iint H_{m,J}^2=\frac{m^2}{q}\sum_{i=0}^{q-1}\int p_m((i+1/2)/J,y)^2\,dy
 +\frac2{m+1}-\int r^2 .
$$
The [check](../sim/asymmetric.py) integrates the squares by beta functions and uses $0\le\int r^2\le1/(m+1)$.

**Other skew shapes (Paper).** If the goal is a prescribed compactly supported displacement density $k$ in the interior, separating the grids gives a simple construction. Draw $U\sim k$, move every observation $y$ to $y-sU$ clipped to $[0,1]$, and count on a regular grid of mesh $o(s)$. For a fixed interior query, eventually its output bin $I$ misses both endpoints and the scaled row equals
$$
 \frac1{|I|}\int_I k\big(u+(x-t)/s\big)\,dt .
$$
Translation continuity gives convergence to $k$ in $L^1$, also in $L^2$ if $k\in L^2$. A nonzero mean gives first-order interior bias on a slope. Clipping can concentrate mass at the ends, so this interior recipe carries no whole-interval rate guarantee.

## Theorem 3: with enough choice there is no forest

Here we use the [local model](../../oracle/notes/cart.md) of the oracle project: $dS=x\,dx+dW$ on $[0,L]$, where $W$ is Brownian motion. A histogram is an average of $dS$ over bins, and the target is the line $x$. One unit of length is of order $n^{-1/3}$ in a sample. In this model the best partition costs $C_*\approx0.220$ per unit of length as $L\to\infty$, and at least that much for every $L$, because the cost of the best partition is subadditive.

**Blind.** By the proof of Theorem 1 the blind forest costs at most $\frac{Cs^3\varepsilon(s,L)}L+\frac1s$ per length, where $\varepsilon(s,L)\,s=\int_0^Lm_s^2$ is $o(L)$ for fixed $s$. So the cost tends to zero if first $L\to\infty$ and then $s\to\infty$.

**Theorem 3.** *Fix $L$ and $s$. As $M\to\infty$ the mean cost of the forest of Tree$(M,s)$ converges to the mean cost of one tree, the one that always takes the best allowed cut. So it tends to a limit that is at least $C_*L$.*

*Proof.* In a bin $[a,b]$ the gain is
$$\Bigl(\frac{\sqrt{(c-a)(b-c)(b-a)}}2-Z_c\Bigr)^2,\qquad a+s\le c\le b-s,$$
with $Z_c$ the normalized noise of the cut $c$. It is continuous in $a$, $b$ and $c$, for fixed $W$.

*One best cut.* Let $T$ be the tree that takes the best allowed cut. We show that almost surely the best cut is unique in every bin of $T$. Suppose that it is unique in all bins above $[a,b]$, and that $[a,b]$ has two best cuts $c\ne c'$. Then there are closed intervals $I_1\ni c$ and $I_2\ni c'$ and an open interval $U\supset I_1$, all with rational ends, with $\bar U\subset(a,b)$ and $U\cap I_2=\emptyset$. For fixed $I_1,I_2,U$ let $\varphi$ be a trapezoid that is $1$ on $I_1$ and $0$ outside $U$, and write
$$W=W'+\xi\varphi,\qquad \xi=\int\varphi'\,dW\Big/\!\int\varphi'^2,$$
with $\xi$ normal and independent of $W'$. Let $\tilde T$ be the tree that takes the best allowed cut *outside* $U$ (the first one, if there are several), and never cuts a bin with an end in $U$. It is a function of $W'$ alone. All cuts above $[a,b]$ are outside $U$ and unique, so $[a,b]$ is one of the finitely many bins of $\tilde T$. For each of these bins that contains $\bar U$, given $W'$:

* The best gain over $I_2$ is fixed.
* The root of the gain at $c\in I_1$ is $|\alpha_c+\xi\beta_c|$ with $\beta_c>0$. The maximum over $c\in I_1$ is a convex function of $\xi$ and tends to infinity on both sides. It is not constant on any interval: the best $c$ for a $\xi$ inside the interval would give more on one side of $\xi$. So it takes each value at most twice.

So a tie has probability zero, and there are countably many $I_1,I_2,U$. (This argument needs no law of $W$ given the earlier cuts.)

*No cut at a special point.* Almost surely no cut of $T$ in $[a,b]$ is at $a+s$, $b-s$, $a+2s$ or $b-2s$. Take $U$ with rational ends around such a point, with $\bar U\subset(a,b)$, and $\tilde T$ as above. Given $W$ outside $U$, $a$ and $b$ are fixed for each bin of $\tilde T$, and $W$ in $U$ is a Brownian bridge. By the law of the iterated logarithm the root of the gain exceeds its value at the point arbitrarily close to it, on both sides. So the maximum is not there. In particular no bin of $T$ below the root has length exactly $2s$. If $L=2s$, nothing is cut for any $M$.

*Convergence.* Fix $W$ outside these null sets, and $L>2s$, as otherwise nothing is cut. As $M\to\infty$ the best of $M$ uniform points in the root converges in probability to the best allowed cut, since the gain is continuous with one maximum. The ranges and gains of the two parts then converge as well, and the bins longer than $2s$ are the same for large $M$. $T$ has at most $L/s$ bins, so by induction all cuts converge in probability. So do the histograms, in $L^2$. All of them are bounded by $L+\frac{2\max|W|}s$, so the average over the trees converges in $L^2[0,L]$ to the histogram of $T$. The costs are dominated by a constant times $1+\max|W|^2$, and the means converge. $T$ is one histogram and costs at least as much as the best partition. $\square$

**The order of the limits matters.** In Theorem 3 $M$ has to be large for given $L$ and $s$. If $M$ is fixed and the interval gets long, the opposite is true.

## Theorem 4: a fixed number of candidates does not spoil the forest

*The idea to compare with the nearest candidate is the first referee's.*

**Theorem 4.** *Fix $M\ge1$ and $\epsilon>0$. There is $C=C(M,\epsilon)$ such that for all $s\ge1$ the cost of the forest of Tree$(M,s)$ in the local model satisfies*
$$\limsup_{L\to\infty}\frac{E[\text{cost}]}L\le C\,s^{-1+\epsilon}.$$
*So it tends to zero if first $L\to\infty$ and then $s\to\infty$, as for the blind forest.*

**In words.** In a long bin the signal decides, and the cut is the candidate nearest the middle. That is a blind rule. The noise changes the choice only if two candidates are almost equally far from the middle, which is rare for fixed $M$. Every bin that is cut is longer than $2s$, so for large $s$ this holds down to the last cut. The exceptions are bins barely longer than $2s$, which are rare and where the choice matters little.

Let $B$ be the tree that cuts at the *candidate nearest the middle*, with the same candidates as $T=$ Tree$(M,s)$ as long as the two have the same bins. $B$ does not depend on $W$. $C$ may depend on $M$ and $\epsilon$, and changes.

**Reduction.** Let $I_T$, $I_B$ be the final bins of $x$, and $\mathrm{mid}(I)$ the middle of $I$. The value of a histogram on $I$ is $\mathrm{mid}(I)+W(I)/|I|$. So the error of the forest at $x$ is
$$\underbrace{E\bigl[W(I_T)/|I_T|\,\big|\,W\bigr]}_{\text{noise}}+\underbrace{E\bigl[\mathrm{mid}(I_T)-\mathrm{mid}(I_B)\,\big|\,W\bigr]}_{D(x)}+\underbrace{E\,\mathrm{mid}(I_B)-x}_{\text{bias of }B}.$$

* *Noise.* $I_T$ has length at least $s$ and is in $[x-2s,x+2s]$. So this is at most the oscillation of $W$ there, divided by $s$, for *every* choice of cuts. Its mean square is at most $\frac Cs$.
* *Ends.* The $x$ within $3s$ of $0$ or $L$ contribute at most $Cs(s^2+\frac1s)$ to the cost, which is $o(L)$ for fixed $s$.

For the other $x$ we show

1. $E\,D(x)^2\le C\,s^{-1+\epsilon}$, uniformly in $L$ and $x$ (Lemmas 2 and 3),
2. $E\,\mathrm{mid}(I_B)-x\to0$ for fixed $s$ as the distance of $x$ to the ends tends to infinity (Lemma 4). It is at most $s$, so its mean square over $x$ tends to zero as $L\to\infty$.

This gives the theorem.

### The chain of $x$

Let $J_0=[0,L]\supset J_1\supset\dots$ be the bins of $x$ in $B$. In a bin of length $l$ the allowed range has length $z=l-2s$ and middle $\mu$, and the cut of $B$ has the density
$$\frac Mz\Bigl(1-\frac{2|c-\mu|}z\Bigr)^{M-1}\le\frac Mz .\tag{5}$$
A bin of length at most $3s$ has final parts. So every cut of the chain except the last is in a bin longer than $3s$, where $z\ge\frac l3$ and the density is at most $3M/l$.

**Lemma 2.** *(a) Given any history of the chain, for $l\ge3s$ the expected number of later chain bins with length in $[l,2l)$ is at most 6.*

*(b) Given any history of the chain, for a set $A$ and $h\ge3s$, the expected number of later cuts in $A$ that are made in chain bins of length at least $h$ is at most $36M|A|/h$.*

*(c) Let $x$ be at distance more than $3s$ from the ends of the interval, and start the chain at $J_0=[0,L]$. Let $[a,b]$ be its bin with length $2s+ws$, $0<w\le1$, if there is one. Then $\Pr(w\le t)\le CM^2t$, and $\Pr(w\le t,\ a+s\le x\le b-s)\le CM^2t^2$.*

*Proof.* (a) The cut has a share in $[\frac14,\frac34]$ with probability at least $\frac12$, since this is so for one uniform candidate ($z\le l$) and the nearest one is only closer to the middle. Then the next chain bin has length at most $\frac34l$. After three such cuts the length has left $[l,2l)$.

(b) Sum over $l=h,2h,4h,\dots$: $\sum6\cdot\frac{3M}l|A|=36M|A|/h$.

(c) $a$ and $b$ are cuts made in bins longer than $3s$, since $[a,b]$ is cut again. One of them is made first. By (b), used at the start and again after the first of the two, $\Pr(a\in A,\,b\in A')\le2(12M/s)^2|A||A'|$. So $(a,b)$ has a density of at most $CM^2/s^2$. For the first claim $a$ is in an interval of length $3s$, and for given $a$, $b$ is in one of length $ts$. For the second, $a\in[x-s-ts,x-s]$ and $b\in[x+s,x+s+ts]$. $\square$

### How often the noise changes a cut

**Lemma 3.** *For every $0<\theta<1$ there is $C=C(M,\theta)$ with $\bigl(E\,D(x)^2\bigr)^{1/2}\le C\,s^{1-3\theta/2}$ for all $x$ at distance more than $3s$ from the ends.*

*Proof.* Follow the chain of $B$ until $T$ takes a different cut for the first time, a *swap*.

*A swap in a bin of length $l$.* For a cut at $c$ with share $p$ put $v=(p-\frac12)^2$. The gain is $(\sqrt a-Z)^2$ with $\sqrt a=\frac{l^{3/2}}4\sqrt{1-4v}$. Let $c_*$ be the nearest candidate and $c$ the one that $T$ takes. Then $\sqrt{a_c}+|Z_c|\ge\sqrt{a_*}-|Z_*|$. As $\sqrt{1-4v}$ falls at least with slope 2,
$$\tfrac12l^{3/2}(v_c-v_*)\le|Z_c|+|Z_*|\le2N_l,$$
where $N_l$ is the largest $|Z|$ over all bins that contain $x$ and have length in $[\frac l2,2l]$, and all cuts of them into pieces of length at least $s$.

*Size of $N_l$.* For $a<c<b$
$$Z_c^2=\frac{W(ac)^2}{c-a}+\frac{W(cb)^2}{b-c}-\frac{W(ab)^2}{b-a}\le2\sup_K\frac{W(K)^2}{|K|},$$
over intervals $K\subset[x-2l,x+2l]$ with $|K|\ge s$. Those with $2^is\le|K|<2^{i+1}s$ are covered by at most $C\frac l{2^is}$ windows of length $2^{i+2}s$, and each window adds at most $C$ to the mean. Sum over $i$: $E\,N_l^2\le C\frac ls$.

*Probability of a swap.* Given the bin and $W$ the candidates are fresh: $c=\mu+zu$ with $u$ uniform on $[-\frac12,\frac12]$, and $v=(\frac{zu}l)^2$. For two of them $E|u^2-u'^2|^{-\theta}=E|u-u'|^{-\theta}|u+u'|^{-\theta}<\infty$. By Markov's inequality, over all pairs,
$$\Pr(\text{swap}\mid J,W)\le CM^2\bigl(N_l\,l^{-3/2}\bigr)^\theta\Bigl(\frac zl\Bigr)^{-2\theta}.\tag{6}$$

*Bins longer than $3s$.* A swap changes $\mathrm{mid}$ by at most $2s$, since both middles are within $s$ of $x$. Here $\frac zl\ge\frac13$. By Lemma 2(a) these swaps contribute to $|D|$ at most
$$2s\sum_{i\ge0}6\,CM^2\,(N_{l_i}')^\theta\,l_i^{-3\theta/2},\qquad l_i=3s\,2^i,$$
where $N'_{l_i}$ is the largest of the $N_l$ with $l\in[l_i,2l_i)$ and has the same bound for the mean square. By Minkowski and $(E N'^{2\theta})^{1/2}\le C(l_i/s)^{\theta/2}$ the $L^2$ norm is at most $CM^2s\cdot s^{-3\theta/2}\sum_i2^{-i\theta}$.

*The last bin.* Its length is $l=2s+ws$ with $0<w\le1$, so $\frac zl\ge\frac w3$, and both trees have final bins after the cut. Let $N$ be the largest noise for bins with length in $[2s,3s]$, with $EN^2\le C$.

* If $x$ is on the same side of both cuts, the two bins have a common end, and $\mathrm{mid}$ changes by at most $\frac z2=\frac{ws}2$. By (6) this contributes at most $CM^2s\,(Ns^{-3/2})^\theta E[w^{1-2\theta}]$. As $1-2\theta>-1$, the mean is finite by the first part of Lemma 2(c).
* If $x$ is between the two cuts, it is in $[a+s,b-s]$, and the change is at most $2s$. This contributes at most $CM^2s\,(Ns^{-3/2})^\theta E[w^{-2\theta};\,a+s\le x\le b-s]$. As $2\theta<2$, the mean is finite by the second part.

Both have $L^2$ norm at most $C\,s^{1-3\theta/2}$. $\square$

We may assume $\epsilon<3$, since $s\ge1$. With $\theta=1-\frac\epsilon3$ we get $E\,D(x)^2\le C\,s^{2-3\theta}=C\,s^{-1+\epsilon}$. This is claim 1.

### The blind tree forgets the ends

**Lemma 4.** *Let $s=1$. For every $M$, $E\,\mathrm{mid}(I_B)-x\to0$ as the distance of $x$ to the ends tends to infinity.*

*Proof.* Describe a bin of the chain by its *state* $(\alpha,\beta)$, the distances of $x$ to its left and right end. Let $g(\alpha,\beta)$ be the mean of $\mathrm{mid}-x$ for the final bin, from this state. By reflection $g(\alpha,\beta)=-g(\beta,\alpha)$, so
$$2|g(\alpha,\beta)|=|g(\alpha,\beta)-g(\beta,\alpha)|\le2\,p,$$
where $p$ is the probability that two chains, from $(\alpha,\beta)$ and from $(\beta,\alpha)$, coupled in any way, never have the same state, where the two may need different numbers of steps to get there. (Once they have, let them go on together. The middles are always within 1 of $x$.) We show that $p$ is small for a good coupling if $\alpha,\beta\ge r$ with $r$ large.

*Scales.* Take $0<\kappa<\frac12$, then $\varepsilon<1$ small and $n$ large, and $H_1>\dots>H_n$ with $H_{j+1}=\varepsilon H_j$ and $H_n\ge\frac4\kappa$. Let $r\ge H_1$. For each chain let $\tau_j$ be the first time that its bin has length at most $H_j$. Call stage $j$ *good* for a chain if at $\tau_j$ both $\alpha,\beta\ge\kappa H_j$, and if $j=1$ or $\tau_j\ge\tau_{j-1}+2$.

*Most stages are good.* The ends of the bin at $\tau_j$ were there at the start, or were cuts of bins longer than $H_j$. By Lemma 2(b) such a cut is within $\kappa H_j$ of $x$ with probability at most $72M\kappa$. For the second condition let stage $j-1$ satisfy the first one. Then the bin at $\tau_{j-1}$ has length at least $2\kappa H_{j-1}$. If the next bin has length at most $\lambda$, its cut is within $\lambda$ of $x$. So the next bin is shorter than $\sqrt\varepsilon H_{j-1}$ with probability at most $\frac{3M}{2\kappa H_{j-1}}\cdot2\sqrt\varepsilon H_{j-1}=\frac{3M\sqrt\varepsilon}\kappa$, and otherwise the one after it is shorter than $\varepsilon H_{j-1}=H_j$ with probability at most $6M\sqrt\varepsilon$. Choose $\varepsilon$ so small that both together are at most $\kappa$. Then a stage is bad for one of the two chains with probability at most $\eta=C M\kappa$. The expected number of bad stages is at most $\eta n$, so more than $\frac n2$ stages are bad with probability at most $2\eta$.

*In a good stage the chains can meet.* Let a chain have $\alpha,\beta\ge\kappa H$ and $\alpha+\beta\le H$, with $H\ge\frac4\kappa$. Consider that its next cut is on the left of $x$, at distance $\alpha'\in[\frac{\kappa H}4,\frac{\kappa H}2]$, and the one after that on the right, at distance $\beta'$ in the same range. Both cuts are at distance at least $\frac{\kappa H}2$ from the ends of the bin that they cut, so at least $\frac{\kappa H}2-1\ge\frac{\kappa H}4$ from the ends of the allowed range. That range is shorter than $H$. By (5) each has a density of at least $\frac MH\bigl(\frac\kappa2\bigr)^{M-1}$ there. So after two steps the law of the state has a part with the density $H^{-2}(\frac\kappa2)^{2M-2}$ on the square $[\frac{\kappa H}4,\frac{\kappa H}2]^2$. This part is the same for *all* such starting states, and it has mass
$$\delta=\frac{\kappa^2}{16}\Bigl(\frac\kappa2\Bigr)^{2M-2}.$$

*Coupling.* Run both chains to their times $\tau_1$. If the stage is good for both, couple the next two steps so that the states agree with probability at least $\delta$. If they do not agree, or if the stage is bad, go on independently to $\tau_2$, and so on. Whether stage $j$ is good is known at the times $\tau_j$, and in a good stage no step before $\tau_j$ has been used twice, because $\tau_j\ge\tau_{j-1}+2$. So
$$p\le2\eta+(1-\delta)^{n/2}.$$
Let $r\to\infty$, which allows $n\to\infty$ for fixed $\kappa$ and $\varepsilon$. Then let $\kappa\to0$. $\square$

This proves Theorem 4. For $M=1$ Lemma 4 is a second proof of Lemma 1.

**What it means.** For a fixed $M$ the best cost per length is zero in the limit. So the number of candidates must grow for the collapse of Theorem 3. The constant is at most $C_\epsilon M^8$: (6) and Lemma 2(c) give a factor $M^2$ each in $D$, and nothing else in the bound depends on $M$. Only the length $L$ that is needed for the limit can grow exponentially in $M$, through $\delta$. The theorem is for the local model and says nothing about ordinary sample sizes, where already $M=16$ costs a lot (see the simulation).

**Simulation.** Mean of $D(x)^2$ and the change of the noise together, that is the squared distance per length between the forests of $T$ and $B$, on the middle half of $[0,512s]$ with $M=16$ ([code](../sim/long.cpp), [output](../sim/long.txt)):

| $s$ | 32 | 64 | 128 | 256 |
|:--|--:|--:|--:|--:|
| distance | 0.26 | 0.18 | 0.10 | 0.05 |

It falls, in line with the bound. The referee's own program, without a mesh, gives $0.245,0.173,0.121,0.054$ for the same $s$ and $0.047,0.026$ for $s=512,1024$, with standard errors of about 0.01. This cannot decide whether the true rate is $\frac1s$, or has a logarithm. A finer mesh changes the value at $s=32$ by less than 5% and raises the one at $s=128$ to about 0.11. The cost of the forest itself is $0.29$ at $s=32$ and $0.18\pm0.02$ at $s=64$. For larger $s$ it is lost in the simulation error.

## Simulation

[Local model](../sim/forest.cpp), cost per unit of length of the infinite forest, best $s$ among nine values from 1 to 16. Ends included. Standard errors up to 0.02, and 0.03 to 0.04 for $L=32$ and $M\ge256$. At $L=32$ the value $s=16$ is left out, and there were two jobs with different paths. The last column has only three paths.

| $M$ | $L=32$ | $L=128$ | $L=512$ | $L=4096$ |
|:--|--:|--:|--:|--:|
| 1 (blind) | 0.33 | 0.22 | 0.15 | 0.09 |
| 4 | 0.39 | 0.30 | 0.24 | 0.20 |
| 16 | 0.55 | 0.43 | 0.42 | 0.45 |
| 64 | 0.80 | 0.63 | 0.61 | |
| 256 | 0.93 to 1.02 | 0.85 | 0.81 | |
| 1024 | 1.03 | | | |
| all cuts (one tree) | 1.05 to 1.14 | 1.09 | 1.09 | |

* **Every step in $M$ hurts,** and $M=1$ is the best forest in every column.
* **The collapse is visible.** At $L=32$ and $M=1024$ the forest costs 1.03 and one tree 1.05, on the same paths.
* **Theorem 4 is not visible here for $M=16$.** The cost stays near 0.45. For $s$ from 2 to 16 at $L=4096$ it goes $0.45,0.46,0.47,0.55,0.52,0.67,0.74$. The large $s$ pay for the ends, and these cuts are on a mesh, which gives exact ties. The simulation above avoids both. It takes far longer bins than any sample has, so in practice the choice among 16 cuts costs what it costs.

Samples from $f(x)=2x$ ([code](../sim/samples.cpp)), scaled as above, best $s$:

| $M$ | $n=10^4$ | $n=10^6$ |
|:--|--:|--:|
| 1 (blind) | 0.29 | 0.20 |
| 4 | 0.35 | 0.29 |
| 16 | 0.53 | 0.44 |
| 64 | 0.78 | 0.66 |
| 256 | 0.99 | 0.98 |
| all cuts (one tree) | 1.28 | 1.38 |

$n=10^6$ has 25 samples for $M=1$, 8 for $M=4,16,64$ and all cuts, and 4 for $M=256$. Here $s$ is chosen with the true risk.

## Open

* Theorem 4 for samples.
* How fast $M$ has to grow with $n$ for the collapse, and Theorem 3 for samples. In a sample two cuts at the ends of a range can have exactly the same gain when their outer pieces hold equally many observations.
* Bootstrap when the resample **selects** the cuts. The calculation in C covers only blind partitions.
* The sharp constant for arbitrary blind forests when the slope changes sign, beyond the symmetric case in E. For moderate samples [F](#f-how-much-of-the-gain-can-we-learn) tests pilot rules. Can a selector protect against missing fine structure while keeping the gains on simpler densities?
* Sharp constants at the two critical tree budgets. C evaluates particular constructions, while D gives the best powers.

## Earlier work and related questions

* [Scott (1985), *Averaged Shifted Histograms*](https://doi.org/10.1214/aos/1176349654). ASH averages heights over grid origins. A uses the continuous origin average. C uses finitely many phases. [Pooling candidate cuts](https://github.com/JonasMoss/phorogram/issues/3) and then choosing one partition has a different output.
* Rahimi and Recht (2007), *Random Features for Large-Scale Kernel Machines*, mix shifted grids for the probability of sharing a bin. The height kernel in A instead divides by bin length, which changes the mixing law for a prescribed profile.
* [Arlot and Genuer, *Analysis of purely random forests bias*](https://arxiv.org/abs/1407.3939) and [Mourtada, Gaïffas and Scornet, *Minimax optimal rates for Mondrian trees and forests*](https://arxiv.org/abs/1803.05784) are related regression work. Here each leaf divides its empirical probability by its Lebesgue length. The variance calculation uses that normalization.
* [Botev, Grotowski and Kroese, *Kernel density estimation via diffusion*](https://doi.org/10.1214/10-AOS799) is a useful comparison for the divergence-form bias in B. [Kogure's single-histogram problem](../../splines/notes/literature-histograms.md) optimizes one partition before sampling. D allows a mixture.
* [Project questions on forests](https://github.com/JonasMoss/phorogram/issues/14). B addresses varying widths and boundary bias for blind trees. These literature pointers have not been checked theorem by theorem.
