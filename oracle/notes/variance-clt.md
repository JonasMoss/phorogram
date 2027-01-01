# Variance and central limit theorem for the bin count

Notation as in [count-law.md](count-law.md).

**Status.** Written proofs. Refereed by two other agents ([A](../reviews/variance-referee-a.md): sections 1 to 5, [B](../reviews/variance-referee-b.md): sections 6 to 10).
Their points are repaired below. Both referees reread the repairs and found them correct. **What Lean has.** Theorem 4, with the same $v$ for all positive nonuniform linear densities, is a case of [`count_clt_smooth`](../lean/CountClt/PeakLimit.lean), see [clt-lean.md](clt-lean.md). It gives the order in Theorem 2 for fixed sample size. *Not in Lean in the form used here:* Theorem 1, the rate in Theorem 3, the Poisson model and Proposition 5. Theorems 1 to 3 use only the
[bin-count draft](../note/count-growth.tex) (tube lemma, crossing lemma, leaf sums, split formula).
Theorem 4 also uses [mean-constant.md](mean-constant.md), which is refereed.

## 1. Results

$f(x)=\alpha+\beta x$ on $[0,1]$ with $f>0$, $\beta\ne0$. $m$ is the largest (or smallest) occupied count among limiting
minimizers of $L=\int(H-f)^2$, with knots at observations allowed to use either adjacent count.
Constants $c,C>0$ depend on $f$ only. Poisson model: a process of rate $nf$, the same loss with heights
$N(\text{bin})/(n|\text{bin}|)$.

| | Statement | Status |
|---|---|---|
| **Theorem 1** | Localization, Poisson model. Replace the data at distance more than $k$ local units from $x$ by an independent copy. Except with probability $Ce^{-c\sqrt k}$ the minimizers have the same knots within one unit of $x$ | Proved |
| **Theorem 2** | $c\,n\le\operatorname{Var}m\le C\,n$ for $n\ge n_0(f)$, for fixed sample size and in the Poisson model | Proved |
| **Theorem 3** | $(m-\mathbb Em)/\operatorname{SD}(m)\Rightarrow N(0,1)$ for fixed $n$. In the Poisson model the Wasserstein error is $O(n^{-1/6}\log^Cn)$ | Proved |
| **Theorem 4** | $\operatorname{Var}m/n\to v\in(0,\infty)$, the same $v$ for all these densities, and $(m-\mathbb Em)/\sqrt n\Rightarrow N(0,v)$ | Proved, with the refereed results of mean-constant.md |
| **Prop. 5** | Fixing the sample size changes $\operatorname{Var}m$ by $o(n)$ | Proved in the setting of Theorem 4. The size $\approx(\mathbb Em)^2/(9n)=O(n^{1/3})$ is heuristic, checked by simulation |
| Other densities | $C^1$ with $f>0$ and $f'\neq0$ on a compact interval | Sketch, section 9 |
| Zeros of $f'$ or $f$, tails | $\operatorname{Var}m\sim vn$ | Open, simulations agree |

So the conjecture holds for linear densities. The order $\sqrt n$ of the standard deviation and the CLT do not depend on mean-constant.md.

*On Theorem 1.* For fixed $n$ the probability bound gets an extra factor $O(\sqrt n)$, where the independent copy is a new sample of the far data given the near data and $n$. For arbitrary far data, instead of an independent copy, the
statement is false: a large enough mass at distance $k$ forces a bin that reaches $x$. For $n=1$ always $m=1$, so Theorem 2 needs $n\ge n_0$.
The constants are not quantitative: the event used in the proof has an extremely small probability.

## 2. The local problem and the constant $v$

Fix $x_0$, $f_0=f(x_0)$ and
$$
\ell=\Bigl(\frac{f_0}{n\beta^2}\Bigr)^{1/3},\quad N_0=nf_0\ell,\quad \varepsilon=N_0^{-1/2},\quad
x=x_0+\ell t,\quad W=\varepsilon(N-nF).
$$
For a linear density the loss is **exactly**
$$
nL=f_0\sum_{\text{bins}}\Bigl[\frac{h^3}{12}+\frac{(\Delta W)^2}{h}\Bigr]=:f_0J ,\tag{1}
$$
with $h$ in units of $t$. Only the rate of the process varies: $W$ has jumps $\varepsilon$, drift
$-\lambda/\varepsilon$ and jump rate $\lambda/\varepsilon^2$ with $\lambda=f/f_0=1+O(n^{-1/3})$ at bounded distance.
There are $M\asymp n^{1/3}$ units. A knot is a pair $(t,y)$ with $y\in\{W(t-),W(t)\}$. The gain from inserting a knot into a bin
at distances $a,b$ from its ends is
$$
\frac{a+b}{ab}\Bigl(\frac{a^2b^2}4-d^2\Bigr),\qquad d=\text{height minus chord}.\tag{2}
$$

**Definition of $v$.** Let $u^*$ be the optimal curve of the Brownian problem on $\mathbb R$ and $\mu$ the local time measure at zero of $W-u^*$ (occupation density with
respect to $dt$). It is stationary. With $\omega_k=\mu[k,k+1]$,
$$
\kappa=\mathbb E\,\omega_0,\qquad v=\sum_{k\in\mathbb Z}\operatorname{Cov}(\omega_0,\omega_k)=\lim_{T\to\infty}\frac{\operatorname{Var}\mu[0,T]}T .\tag{3}
$$
The covariances are at most $Ce^{-c\sqrt{|k|}}$, so $v$ is finite, and $v>0$. Both are proved for the Poisson path in sections 4 to 6. They pass to the Brownian limit in section 8, which uses mean-constant.md.
One unit does **not** have variance $vN$ by itself. Neighbouring units are correlated and $v$ is the integrated covariance.

**Extra terms.** The count in a unit is $\varepsilon^{-1}\mu(\text{unit})$ plus a fluctuation given the macroscopic path. The latter
has size $\varepsilon^{-1/2}$ (heuristic, from local times at levels one observation apart). Its variance summed over
units is $Mn^{1/3}\asymp n^{2/3}$, a relative correction $n^{-1/3}$. The infinite mean of the Borel law adds nothing new: long bins are
excursions of the macroscopic path and are already in $\mu$.

## 3. A forced knot

This is the decoupling event. It works for the Poisson path as well as in the Brownian limit.
Constants are chosen in this order: $s=1/10$, $C_1=2500$, $B_1$ (guards, depends on $f$), $R$ large, $B_0=C_1+sR+O(1)$, a step $\delta_0$, $\rho$, $\gamma$, and last $p_0$ and the range $\varepsilon\le\varepsilon_0$, that is $n\ge n_0$. "$W\ge\dots$ at $t$" refers to both $W(t\pm)$.

**Shape.** An observation $\tau$ has the shape property if, with $W$ and $t$ measured from $(\tau,W(\tau-))$,

* (a) $W\ge C_1|t|$ for $0<|t|\le1$,
* (b) $W\ge-s(1+\rho)-\gamma$ for $1\le|t|\le1+\rho$,
* (c) $|W+s|t||\le\gamma$ for $1+\rho\le|t|\le R$.

**Lemma A.** Let $\tau$ have the shape property. Then every cheapest (that is, exactly optimal) chain of knots between a knot in $[-R,-2]$ and one in $[2,R]$ contains
the knot $(0,0)$, that is $\tau$ with its left count.

*Proof.* Let $-a_0$ and $b_0$ be the last knot $\le-1-\rho$ and the first $\ge1+\rho$. Follow the lines in (c) from $-a_0$ to $-1-\rho$ in steps of length in $[\delta_0,2\delta_0)$, then use one bin to
$(0,0)$. If $a_0-1-\rho<\delta_0$, go from $-a_0$ to $(0,0)$ in one bin. Do the same on the right. No step is shorter than $\delta_0$, and this comparator on $[-a_0,b_0]$ costs at most
$$
s^2(a_0+b_0)+\tfrac16+\kappa_0,\qquad \kappa_0\to0\text{ as }\delta_0,\rho\to0\text{, then }\gamma\to0,\text{ for fixed }R. \tag{4}
$$
Suppose the chain avoids $(0,0)$. Call its knots with $|t|<1$ inside knots.

*No inside knots.* One bin has length at least 2. Cubes are superadditive, so
$\sum h^3\ge8+(a_0-1-\rho)^3+(b_0-1-\rho)^3$. Since $\max_D(s^2D-D^3/12)<0.002$, the cost exceeds (4), because $8/12>1/6+0.03$.

*An inside knot of height at least 1.* The left side alone costs at least $\frac1{a_0+1}+\frac{(a_0-1-\rho)^3}{12}$, which exceeds
$s^2a_0+0.3$. The same holds on the right. Their sum exceeds (4).

*Otherwise* all inside knots have $|t|\le a_*\le1/C_1$, where $a_*$ is their largest $|t|$. Let $\delta>0$ be their
largest height. By (a), $\delta\ge C_1a_*$. If $a_*=0$ the knot is $(0,\varepsilon)$ and $\delta=\varepsilon$. Let $(-a',-h)$ and $(b',-h')$ be the
neighbouring knots outside, $a',b'\ge1$.

(i) *$h,h'\ge s/2$ and $a',b'\le2$.* The cost on the left is the sum of the cubes up to the first inside knot and of the squares up to the highest inside knot. The right is symmetric, and nothing is counted twice. Let $E_l$ be the cost on the left minus $\bigl(s^2a_0+\frac1{12}\bigr)$. If $a'<a_0$ put $D=a_0-a'$ and $y=sa'-h$. Dropping the cubes
over $D$,
$$
E_l\ \ge\ \frac{(sD+y-\gamma)^2}{D}+\frac{(a'-a_*)^3}{12}+\frac{h_+^2}{a'+a_*}-s^2a_0-\frac1{12}
\ \ge\ \min\Bigl\{\frac{y^2}{a'},s^2\Bigr\}-2s\gamma-\frac2{C_1}.
$$
(For $h\ge0$ expand the squares. For $h<0$ use $2sy-s^2a'>s^2$.) If $a'=a_0$ then $E_l\ge\frac{(a_0-a_*)^3-1}{12}-2s\gamma-\frac1{C_1}$. So $E_l$ and
$E_r$ are at least $-2s\gamma-2/C_1$, and at least $s^2/5$ minus this if $h<s/2$. Optimality gives
$E_l+E_r\le\kappa_0$. Since $\frac{s^2}5=0.002>\frac4{C_1}+4s\gamma+\kappa_0$ for $C_1=2500$ and small $\gamma,\kappa_0$, this forces (i). ($a'>2$ is only possible for $a'=a_0$.)

(ii) *Replace all inside knots by $(0,0)$.* By Cauchy–Schwarz from $-a'$ to the highest inside knot, the saving on the left is at least
$$
\frac{(\delta+h)^2}{a'+a_*}-\frac{h^2}{a'}-\frac{a'^3-(a'-a_*)^3}{12}\ \ge\ \frac{2\delta h}{a'+a_*}-h^2a_*-\frac{a'^2a_*}4
\ \ge\ \frac{\delta s}3-2a_* .
$$
This is positive since $\delta\ge C_1a_*$, or $a_*=0<\delta$. The same holds on the right. So the chain was not optimal. $\square$

*Exact minimizers only.* The margin in (ii) tends to zero as the competing knot approaches $\tau$. So Lemma A concerns minimizers in the closure class (limiting minimizers), all of them. A fit within a tolerance may use a knot just beside $\tau$, and the
factorization below is then lost.

Lemma 5 of mean-constant.md has a different forcing event for the Brownian path. Lemma A was found independently and also covers jumps.

**Lemma B.** For fixed constants, the probability that a given interval of length $\zeta\le1/4$ contains an observation with the shape property is
at least $p_0>0$ for all small $\varepsilon$, uniformly over rates with $\frac12\le\lambda\le2$ near it. The same holds if $|W|\le B_0$ is required up to a fixed distance beyond $R$.

*Proof.* At most one observation in the interval has the property: for two of them (a) gives $W(\tau'-)>W(\tau-)$ and the reverse.
So the probability equals the **expected number**. By the Mecke formula and independence of the two sides it is at least
$\frac{\zeta}{2}\varepsilon^{-2}P_-P_+$. It remains to show $P_\pm\ge c\varepsilon$.

*Right side.* $S=W-C_1t$ starts at $\varepsilon$ and falls continuously between jumps. Stop when it hits 0 or exceeds a small $b$. For
$\theta=4C_1$, $e^{\theta S}$ is a submartingale, because $\lambda\varepsilon^{-2}(e^{\theta\varepsilon}-1-\theta\varepsilon)\ge\lambda\theta^2/2\ge C_1\theta$ for $\lambda\ge\frac12$. Hence
$P(\text{exit at }b)\ge(e^{\theta\varepsilon}-1)/(e^{\theta(b+1)}-1)\ge c\varepsilon$. For $b\le1/(8C_1)$ the generator of $S^2$ is at least $\frac14$, so
$\mathbb E(\text{exit time})\le4(b+\varepsilon)^2P(\text{exit at }b)$. By Markov, half of this probability has exit time at most $8(b+\varepsilon)^2$.
From there Donsker's theorem and the support of Brownian motion give (a) to (c), and the bound $B_0$, with probability bounded below.

*Left side.* Backwards in time $W$ rises continuously and has jumps $-\varepsilon$. With probability at least $e^{-2}$ there is no jump during time $\varepsilon^2$, and then $S\ge\varepsilon/4$ if $\varepsilon\le1/(4C_1)$. Use $\theta=5C_1$. A downward exit may overshoot, but only to
$S\in[-\varepsilon,0]$, where $e^{\theta S}\le1$. So again $P(\text{exit at }b)\ge c\varepsilon$. For the time, $S^2\le\varepsilon^2$ after an overshoot, hence
$\mathbb E(\text{exit time})\le4b^2P(\text{exit at }b)+4\varepsilon^2\le8b^2P(\text{exit at }b)$ for small $\varepsilon$. Continue as on the right. $\square$

**Guards.** Take blocks of $2R+4$ units. Block $j$ is *decoupling*, event $S_j$, if it contains an observation $\tau_j$ with the shape property in its central
interval of length $\zeta$, $|W|\le B_0$ relative to $\tau_j$ in the block, and outside the block the increments away from each end are at most $B_1+s'$ at distance $s'$. (Units and $\varepsilon$ are those at the centre of block $j$. In the guards $\lambda$ is only known to lie between two positive constants, so $B_1$ depends on $f$.)

**Lemma C.** On $S_j$ every minimizer has the knot $(\tau_j,W(\tau_j-))$.

*Proof.* By Lemma A it suffices to find knots in $[2,R]$ and $[-R,-2]$. If a bin contains $[2,R]$, test its midpoint, at distances
$A_1,A_2\ge(R-2)/2$ from the ends. Then $|d|\le2B_0+B_1+2\min(A_1,A_2)<A_1A_2/2$ for $R$ large, and (2) is a gain. ($B_0$ grows only like $sR$.) $\square$

**Factorization.** (1) is additive over bins. So on $S_j$ the set of minimizers is the product of the minimizers on the two sides of $\tau_j$, each side uses only its own data, and
$m$ is additive over the sides.

## 4. Localization (Theorem 1) and moments

**Lemma D.** Among $k$ consecutive blocks inside $[0,1]$ none is decoupling with probability at most $Ce^{-c\sqrt k}$.
The same holds for blocks decoupling for two data sets at once, where the second is obtained by resampling any set of blocks that are not candidates $j$.

*Proof.* Truncate the guards at $\sqrt k$ blocks. By the exponential Poisson inequality a violation beyond has probability at most $Cke^{-c\sqrt k}$. Blocks $2\sqrt k+1$ apart then give
$c\sqrt k$ independent trials. Each succeeds with probability at least $p_0/2$ for large $B_1$, since the guards use other increments than the shape. With two data sets the guards must hold for both, which a larger $B_1$ absorbs, and the trials still use disjoint blocks. $\square$

*Proof of Theorem 1.* Apply Lemma D on each side of $x$ to the blocks within distance $k$. The two data sets agree on them. Between two common decoupling blocks the minimizers are determined by the same data, by factorization. An end of $[0,1]$ serves as a common knot. $\square$

**Lemma E.** For a window of $k$ units there is a variable $Y$, a function of the data in the window, such that every optimal chain between two knots of the window at least one unit apart
has at most $Y$ occupied bins between them, and $\|Y\|_p\le C_pkN_0^{1/2}$ for every $p$.

*Proof.* The cost between the two knots is at most that of unit bins, $C\sum(1+\operatorname{osc}^2)$ over the units. This bounds the energy $E$ in the window,
with $\|E\|_p\le C_pk$. Extend $u$ by constants outside the two knots. Bisect units into the draft's leaves. A leaf at depth $i$ has at most $2^{-i/2}K/\varepsilon$ bins, with $K$ bounded in every $L^p$. (The draft states fourth moments. The tube lemma there gives all moments, and leaves are taken in $F$-time, where the rate is constant.) At depth $i$ at most $C(k+E)$ of $Ck2^i$ candidates are selected.
Hölder bounds the sum over depths by $\varepsilon^{-1}\sum_i2^{-i/2}(k+E)^{3/4}(\sum K^4)^{1/4}$, of $L^p$ norm at most $C_pk\varepsilon^{-1}\sum_i2^{-i/4}$. The bound holds for all pairs of knots at once, so data-dependent end knots are allowed. $\square$

## 5. Upper bound, $\operatorname{Var}m\le Cn$

**The one-point Efron–Stein inequality is not enough.** Moving one observation shifts the level by one observation over a unit. Local times at such levels differ by about $N_0^{1/4}$, and the bound is
of order $n\cdot N_0^{1/2}=n^{4/3}$, no better than $(\mathbb Em)^2$. Local time is too rough for the one-point inequality. Resample whole blocks instead.

*Poisson model.* Let $m^{(i)}$ be $m$ with block $i$ resampled. Let $j_-<i<j_+$ be the nearest blocks that are decoupling for both data sets (or the ends of $[0,1]$).
By factorization $m$ and $m^{(i)}$ differ only between $\tau_{j_-}$ and $\tau_{j_+}$. Let $D=\max(j_+-i,i-j_-)$, and let $Y_k,Y_k'$ be the variables of Lemma E for the $2k+1$ blocks around $i$ and the two data sets. By Lemmas D, E,
$$
\mathbb E(m-m^{(i)})^2\le\sum_k\Pr(D=k)^{1/2}\,C\,\bigl\|Y_k+Y_k'\bigr\|_4^2\le CN_0\sum_kk^3e^{-c\sqrt k}\le Cn^{2/3}.
$$
Efron–Stein over the $O(n^{1/3})$ independent blocks gives $\operatorname{Var}m\le Cn$.

*Truncation.* Let $r=\lceil\log^3n\rceil$. Let $m_i$ count the occupied bins with first observation in block $i$, and $m_i'$ the same for the problem restricted to blocks $i-r,\dots,i+r$, with knots at the ends of this window.
(Ties: take the lexicographically first minimizer with the extreme count. This rule respects factorization.) Then $m_i=m_i'$ for all $i$ except with probability $O(n^{-q})$ for every $q$, and
$\|m_i\|_p,\|m_i'\|_p\le C_pN_0^{1/2}$ by the same argument. (Restricting the data to a window only weakens the guards. So a decoupling block of the full data is decoupling for every window that contains it.)

*Partial sums.* For any set $A$ of consecutive blocks let $m_A=\sum_{i\in A}m_i'$. **Then $\operatorname{Var}m_A\le Cn^{2/3}(|A|+2r)$ in the Poisson model.** In particular it is at most $Cn$, without a logarithm. To see this resample block $l$, and let $j_-<l<j_+$ be the nearest
blocks that are decoupling for both data sets. Take $i>j_+$. Either the window of $i$ misses $l$, or it contains $l$ and hence $j_+$. In the second case $\tau_{j_+}$ is a knot of the window problem for both data sets. In both cases $m_i'$ is unchanged. The same holds for $i<j_-$. So
$$
|m_A-m_A^{(l)}|\le\sum_{i\in A,\ j_-\le i\le j_+}\bigl(m_i'+m_i'^{(l)}\bigr),\qquad \mathbb E(m_A-m_A^{(l)})^2\le CN_0\sum_kk^3e^{-c\sqrt k}\le Cn^{2/3}.
$$
Only the $|A|+2r$ blocks that $m_A$ can see contribute to Efron–Stein.

*Fixed $n$.* Condition on $N([0,1])=n$. Let $m_1,m_2$ be the sums $m_A$ over the two halves of the blocks. Each uses the data of at most $2/3$ of
the interval, so conditioning costs a constant factor in $\mathbb E(m_a-\mathbb Em_a)^2$, with the unconditional mean. Hence $\mathbb E[(m_a-\mathbb Em_a)^2\mid N=n]\le Cn$. The probability of $m\ne m_1+m_2$ grows at most by a factor $O(\sqrt n)$, and then
$|m-m_1-m_2|\le Cn^2$, since $m$ and each $m_i'$ are at most $n$. With $q$ large this is negligible. So $\operatorname{Var}(m\mid N=n)\le Cn$. $\square$

## 6. Lower bound, $\operatorname{Var}m\ge cn$

*Superblocks.* All places are deterministic: an interval of length $\zeta$ for an observation $\tau_a$ with the shape property, then a gap, a **slot** $[\sigma_1,\sigma_2]$, a gap, and an interval of length $\zeta$ for $\tau_b$ with the shape property. The gaps leave room for the shapes
($R$ units from every possible $\tau$). All heights in the superblock are at most a constant $B_0$, relative to $\tau_a$ and to $\tau_b$. Guards are required outside the superblock only, with $B_1+1$ in place of $B_1$ in the choice of $R$. Lemma C applies to $\tau_a$ and $\tau_b$ with the superblock as its block. By (2) at its midpoint, a bin inside $[\tau_a,\tau_b]$ is shorter than
$D_0=4\sqrt{B_0}+1$, and $R\ge D_0+1$.

Heights in the slot are measured from $W(\sigma_1)$. The slot has length $\Lambda=K_1/\gamma+O(1)$, an integer. Here $\gamma\le\frac18$ is a new small number, chosen after $B_0,R,D_0$ and the constant $K_2$ below, and $K_1$ is large and does not depend on $\gamma$. Two events for the slot, both with end height
$|W(\sigma_2)|\le\gamma/2$:

* **$A_2$ (ordinary).** $|W|\le1$, and $|W|\le\frac12$ at integer distances from $\sigma_1$. Then, **for every admissible slot count**,
$$
\mathbb E[\,\text{bins starting in the slot}\mid A_2,\text{slot count}\,]\le C_2\Lambda/\varepsilon,\qquad C_2\text{ independent of }\gamma. \tag{6}
$$
  *Proof.* Cut each unit interval into two halves. Given the values at its two ends, both in $[-\frac12,\frac12]$, the path stays in $[-1,1]$ with probability bounded below. By the local limit theorem the bridge on the first half, and on the second half read backwards from its end, has bounded density with respect to the free path.
  This includes the last unit, whose end value is fixed by the slot count. (The full bridge on a unit interval has no bounded density.) So the variables $K$ of Lemma E for leaves inside halves, and the oscillations, keep bounded moments. Take windows of length $3D_0$ made of halves. Each has knots in its first and last third, and Lemma E between them
  bounds the bins starting in the middle third by a variable of mean $C/\varepsilon$. These thirds, and two similar windows at the ends of the slot, cover it.
* **$A_1$ (narrow).** The slot consists of stretches $J_0,J_1,J,J_2,J_3$.
  On $J_0,J_3$ (length $2D_0$): $|W|\le\gamma$ and $W$ hits 0 in every interval of length $\gamma^2$.
  On $J_1,J_2$ (length $C\gamma^{1/2}$): the same with $|W|\le\gamma^2$. On $J$ (length $K_1/\gamma$), in each subinterval $I$ of length $\gamma^2$: $|W|\le4\gamma$, and outside one short interval $F_I$ of length
  $\eta\gamma^2$ both $|W|\le\gamma$ and $W$ hits 0 in every interval of length $\eta\gamma^2$. Inside $F_I$ the path visits every level $y$ of a fine net of $[-3\gamma,3\gamma]$ and performs there the event of the draft's crossing lemma, on time $d\gamma^2$. The net has mesh $c\sqrt d\,\gamma$, so this needs time of order $\sqrt d\,\gamma^2\ll\eta\gamma^2$.

**Lemma F.** On $A_1$ every optimal chain has at least $c_1\Lambda/(\gamma\varepsilon)$ occupied bins in $J$, with $c_1$ independent of $\gamma$.

*Proof.* The chain has knots in $J_0$ and $J_3$. Moving to height 0 over a distance $\gamma^{1/2}$ and then using zeros costs at most $C\gamma^{3/2}$ between them. So all bins there have length at most $C\gamma^{1/2}$, and there are knots
$p\in J_1$, $q\in J_2$ with heights at most $\gamma^2$. Now moving to 0 over a distance $\gamma$ costs $C\gamma^3$, and the cost between $p$ and $q$ is at most $C\gamma^3(1+\eta^2K_1)$.
If $|u|\ge2\gamma$ throughout $I$, there is no knot in $I\setminus F_I$, so one bin covers a third of $I$. This costs at least $c\gamma^6$ per such $I$, by superadditivity of cubes.
So the fraction of such $I$ is at most $C(1/K_1+\eta^2)\le\frac12$. On the other $I$, $u$ varies by at most $(C\gamma^3\cdot\gamma^2)^{1/2}\ll\gamma$, so $u$ stays near one level of the net. The crossing lemma gives
at least $c\gamma/\varepsilon$ jumps of $W$ from below $u-\beta_0\varepsilon$ to above $u+\beta_0\varepsilon$, for a fixed $\beta_0>0$. Suppose two of them lie in one bin, and $\beta>0$ (reflect $x$ otherwise). Between them $u-W$ has a zero with small positive values to its right,
which gives a strict gain, by the draft's split formula. Thus there are at least $\frac12K_1\gamma^{-3}\cdot c\gamma/\varepsilon$ bins. $\square$

*Outside the slot.* Let $Y_a$ be the variable of Lemma E for the window from the $\zeta$-interval of $\tau_a$ to $\sigma_1$, and $Y_b$ the one on the other side. The last knot before $\sigma_1$ is at least one unit from $\tau_a$, because $R\ge D_0+1$. So at most $Y_a+Y_b+2$ of the bins between $\tau_a$ and $\tau_b$
do not start in the slot, whatever the path in the slot is.

*Good superblocks.* A superblock is good if both shapes occur, the heights outside the slot are bounded as required, $Y_a+Y_b+2\le K_2/\varepsilon$, the slot satisfies $A_2$ (including the end height), and the guards hold with $B_1$ at all times **outside the slots with $A_2$**. In such a slot all heights are within 1 of its start. So the guards then hold everywhere with $B_1+1$.
$K_2$ is chosen, before $\gamma$, so large that $Y_a+Y_b+2>K_2/\varepsilon$ has probability at most a quarter of that of the two shapes together with their height bounds.

*Conditioning.* Let $\mathcal G_0$ contain the data outside all slots, all slot counts, the indicators of $A_2$, and the paths in the slots where $A_2$ fails. Then being good is $\mathcal G_0$-measurable. Let $\mathcal G$ contain in addition the paths in all slots of superblocks that are not good. The set of these is $\mathcal G_0$-measurable. So given $\mathcal G$ the paths in the
good slots are still independent, each with its law given $A_2$ and its count. This holds in the Poisson model **and for fixed $n$**: given all slot counts and the data outside, $n$ is determined and the slots are independent samples with the same law in both models.
By Lemma C, $m$ is a $\mathcal G$-measurable term plus a sum of counts $X$ between $\tau_a$ and $\tau_b$ over good superblocks, each depending on its own slot only.

*Two values.* For $\gamma\le\frac18$ we have $A_1\subset A_2$. Uniformly over admissible end values $y$, $|y|\le\gamma/2$, the local limit theorem in the last stretch of $J_3$ (where $|W|\le\gamma$) gives $\Pr(A_1,W(\sigma_2)=y)\ge c(\gamma)\varepsilon$, while $\Pr(W(\sigma_2)=y)\le C\varepsilon$. So $\Pr(A_1\mid\mathcal G)\ge p(\gamma)>0$ for each good slot. Then by Lemma F
$$
\Pr\Bigl(X\le\frac{2C_2\Lambda+K_2}\varepsilon\Bigm|\mathcal G\Bigr)\ge\frac12,\qquad \Pr\Bigl(X\ge\frac{c_1\Lambda}{\gamma\varepsilon}\Bigm|\mathcal G\Bigr)\ge p(\gamma),
$$
the first by (6) and Markov's inequality. For small $\gamma$ the second bound is at least twice the first. Since $\operatorname{Var}X\ge\Pr(X\le a)\Pr(X\ge b)(b-a)^2$ for $a<b$, each good superblock has $\operatorname{Var}(X\mid\mathcal G)\ge c\varepsilon^{-2}=cN_0$.

*Number of good superblocks.* Shapes, height bounds, $Y_a+Y_b$ and $A_2$ concern disjoint or independent increments and have joint probability at least some $p_1>0$. The guards use increments outside the superblock. In the Poisson model they are independent of these events and fail with probability at most $Ce^{-cB_1}$. For fixed $n$ take superblocks in the middle half of $[0,1]$.
The events above, and a violation of the guards within distance $\frac18$, use the data of at most three quarters of $[0,1]$. So conditioning on $N=n$ increases their probabilities by at most a constant factor $C_0$, which does not depend on $B_1$. For the superblock alone the factor tends to 1. A violation farther away has probability $O(\sqrt n\,e^{-cn^{1/3}})$. Hence
$$
\Pr(\text{good}\mid N=n)\ge p_1(1-o(1))-C_0\,p_1Ce^{-cB_1}-O(\sqrt n\,e^{-cn^{1/3}}),
$$
which is bounded below for $B_1$ large and $n\ge n_0$. So the expected number of good superblocks is at least $cn^{1/3}$, and
$\operatorname{Var}m\ge\mathbb E\operatorname{Var}(m\mid\mathcal G)\ge cn$ in both models. $\square$

## 7. Central limit theorem

*Poisson model.* $\sum m_i'$ is a sum of $O(n^{1/3})$ variables with dependence range $2r$, fourth moments $O(N_0^2)$ and variance at least $cn$. Stein's method for dependency graphs bounds the Wasserstein distance of the standardized sum to the normal by
$$
C\Bigl[r^2\frac{n^{1/3}N_0^{3/2}}{n^{3/2}}+r^{3/2}\frac{(n^{1/3}N_0^2)^{1/2}}n\Bigr]=O(n^{-1/6}\log^6n).
$$
The skewness should decay at the same slow rate, that of $n^{1/3}$ summands. This fits the value 0.29 seen in count-law.md.

*Fixed $n$.* Let $\eta>0$, $m_1=\sum m_i'$ over blocks in $[0,1-\eta]$, $m_2$ the rest, and $N_1$ the number of observations that $m_1$ can see.

1. *Joint limit.* All variances and covariances of $m_1,N_1$ are $O(n)$ by section 5. Take a subsequence along which they converge after division by $n$. For a combination $am_1+bN_1$ with positive limiting variance, the bound above applies to the summands $am_i'+bN_{\text{block }i}$ and gives a normal limit. If the limiting variance is zero, the limit is a constant.
   So $(m_1-\mathbb Em_1,N_1-\mathbb EN_1)/\sqrt n\Rightarrow(G_1,H_1)$, jointly Gaussian. Variances converge, so the squares are uniformly integrable.
2. *Conditioning.* Given $N=n$ the law is weighted by $\Pr(N-N_1=n-N_1)/\Pr(N=n)$. This is at most $C\eta^{-1/2}$ and converges, uniformly, to a Gaussian function of $(N_1-\mathbb EN_1)/\sqrt n$. A Gaussian law with a Gaussian weight is Gaussian. Because the weight is bounded, uniform integrability is kept, and the conditional mean and variance converge too.
   So $m_1$ is asymptotically normal given $N=n$, or constant on the scale $\sqrt n$, with convergence of variances.
3. *The rest.* $\mathbb E[(m_2-\mathbb Em_2)^2\mid N=n]\le C\eta n$, by the bound on partial sums in section 5, with a constant factor for conditioning, since $m_2$ sees at most $[1-2\eta,1]$.
4. *$\eta\to0$.* Take $\eta=1/j$ and a diagonal subsequence. With $a_n=\mathbb Em_1+\mathbb Em_2$ (which differs from the unconditional $\mathbb Em$ by $o(1)$), $(m-a_n)/\sqrt n$ given $N=n$ is within $C\eta^{1/2}$ in $L^2$ of variables with Gaussian limits and converging variances. So its limits are Gaussian, again with converging means and variances.
   By $\operatorname{Var}(m\mid N=n)\ge cn$ the limit is not degenerate. Every subsequence has such a further subsequence, which proves Theorem 3. $\square$

## 8. The limit $v$ and de-Poissonization

**Quoted from mean-constant.md** (refereed): Lemma 5, the argument of Theorem 3, and the comparison of the count with $\int\rho_a(W-u)$ (section 2, Corollary 4, leaf sums of Theorem 2). Proposition 6 there concerns a random place in the whole sample. What is needed here is a **window with fixed ends**, and the proof is direct.

**Window limit.** Fix $A$. Take any $x=x_n$, a window of $A$ local units near $x$, with knots forced at both ends (at the left limits of $W_n$). Let $u_n$ be the curve of a minimizer and $m_B$ the number of occupied bins starting in a subinterval $B$. Then, jointly for finitely many $B$ and with the path,
$$
\varepsilon m_B\ \Rightarrow\ \mu^A(B):=\lim_{a\to0}\int_B\rho_a(W-u^A)\,dt ,
$$
where $u^A$ is the almost surely unique optimal curve of the Brownian problem on the window with fixed ends, and the limit in $a$ is in $L^1$. By Lemma E all moments converge.

*Proof.* Assume $\beta>0$ (otherwise reflect $x$).

* *Compactness.* By Skorokhod's theorem let $W_n\to W$ uniformly, almost surely. Unit bins bound $J(u_n)=\int(u_n')^2$ in every $L^p$. So along a random subsequence $u_n\to u$ uniformly and weakly in $H^1$, and the knot sets converge to a closed $K$ containing both ends. Then $u=W$ on $K$, and $u''=-1$ off $K$, since $u_n''=-1$ inside bins.
* *$K$ is null.* For $a>0$ and all large $n$ of the full sequence, $\{W=u\}\subset\{|W_n-u|\le a\}$. By the tube lemma on leaves, uniformly over curves of bounded energy, this set has measure at most $Y_n'a$, with $Y_n'$ tight. So $\liminf Y_n'<\infty$ almost surely, which allows a random subsequence. Let $a\to0$.
* *Optimality.* $\int(u')^2\le\liminf J(u_n)$. For a fixed finite partition the cost for $W_n$ tends to the cost for $W$. So $u$ attains the infimum over finite partitions of the window. By additivity it is optimal between any two points of $K$.
* *Uniqueness.* Use the proof of Theorem 3 there with $p,q$ the two ends, which are deterministic. Rational intervals $e\subset(p,q)$ determine the slopes almost everywhere on $(p,q)$, and equal slopes give equal knot sets. No further common points are needed. So $u=u^A$, and the whole sequence converges.
* *Counts.* $S_B$ counts the jumps in $B$ with $-\varepsilon\le W_n(t-)-u_n(t)\le0$. In $F$-time the rate is constant, and Corollary 4 with the leaf sum gives $\limsup_n\mathbb E|\varepsilon S_B-\int_B\rho_a(W_n-u_n)|\le C_Aa^{1/14}$. By section 2 there, $S_B-E_1-E_2-2\le m_B\le S_B+2$, with
  $\limsup_n\varepsilon\,\mathbb EE_1\le C_A\beta_0$ for every robustness level $\beta_0>0$, and $\varepsilon\,\mathbb EE_2\to0$. For fixed $a$, $\int_B\rho_a(W_n-u_n)\to\int_B\rho_a(W-u^A)$. Let $n\to\infty$, then $\beta_0,a\to0$. The bound $C_Aa^{1/14}$ also shows that $\int_B\rho_a(W-u^A)$ is Cauchy in $L^1$. $\square$

*From windows to the line.* If the event of Lemma 5 there occurs inside the window, with its guards up to the window's ends, then $u^A$ passes through the same point $t_i^*$ as $u^*$: that proof needs only knots in the two buffers, and the guards force them here as well. Between two such points both curves are optimal with the same ends, so they agree. Take two such points on each side of $B$, which also exist with probability tending to 1.
So $\mu^A(B)=\mu(B)$ up to an event whose probability tends to 0 as the ends move away from $B$.

*Proof of Theorem 4.* Now let $m_i^{(w)}$ be the count for block $i$ in the window of radius $w$ blocks, with $w$ **fixed** (it was $r=\lceil\log^3n\rceil$ in section 5). Work in the Poisson model.

1. By Lemmas D and E, $\operatorname{Cov}(m_i,m_{i+k})$ differs from $\operatorname{Cov}(m_i^{(w)},m_{i+k}^{(w)})$ by at most $CN_0e^{-c\sqrt w}$, uniformly in $n$ and $i$, and $|\operatorname{Cov}(m_i,m_{i+k})|\le CN_0e^{-c\sqrt k}$.
2. For fixed $w$ and $k$ apply the window limit to the union of the two windows' data: $\varepsilon^2\operatorname{Cov}(m_i^{(w)},m_{i+k}^{(w)})$ converges, uniformly in $i$ away from the ends, to the covariance of the two window local times. (Both curves are functionals of the same path, so the convergence is joint.)
3. Let $w\to\infty$. So $\varepsilon^2\operatorname{Cov}(m_i,m_{i+k})\to\operatorname{Cov}(\mu(\text{block }0),\mu(\text{block }k))$, and these limits inherit the bound $Ce^{-c\sqrt k}$. This proves that the series in (3) converges absolutely.
4. Sum over $k$ by domination. If $b$ is the block length in units, the sum over $k$ is $bv$. So a stretch $dx$ contributes $(v+o(1))\,N_0(x)\,dx/\ell(x)=(v+o(1))\,nf(x)\,dx$, and $\operatorname{Var}m=(v+o(1))\,n\int f=(v+o(1))\,n$.

The derivative cancels because $N_0/\ell=nf$ identically. Section 6 gives $v>0$. Fixed $n$ follows from Proposition 5, and the normal limit from Theorem 3. $\square$

**The right symmetry is a drift, not a reflection.** Replacing $W(t)$ by $W(t)+ct$ changes the cost of every partition of a window with fixed ends by the same constant:
$$
\sum\frac{(\Delta W+ch)^2}h=\sum\frac{(\Delta W)^2}h+2c\,\Delta_{\rm total}W+c^2\,|\text{window}| .\tag{5}
$$
So the knots do not change, $u^*$ becomes $u^*+ct$, and the local time of $W-u^*$ is unchanged. It is a function of the bridge of $W$ on the window, hence **independent** of the increment of $W$, not only uncorrelated.

The reflection argument of count-law.md also has the right conclusion for the knots, since (1) is even in $W$. But $u^*$ is not mapped to $-u^*$: the curvature of the parabolas between knots changes sign too. So equality of the local times still needs an argument, which (5) avoids.
The Poisson path has upward jumps only, so there the reflection symmetry fails. Drift invariance survives exactly in this form: *for a given sample, the minimizer for the target $f$ is also the minimizer for $f+c$.*

**Proposition 5.** $\operatorname{Cov}(m,N)=o(n)$ in the Poisson model, so $\operatorname{Var}(m\mid N=n)=\operatorname{Var}m-\operatorname{Cov}(m,N)^2/n+o(n)=\operatorname{Var}m+o(n)$.

*Proof of $\operatorname{Cov}(m,N)=o(n)$.* Cut $[0,1]$ into windows of $T$ units by $O(n^{1/3}/T)$ cuts at block boundaries (so at least one unit from every $\tau_j$, as Lemma E requires). Force knots at the cuts **one at a time**, from left to right. Forcing one more knot changes the minimizer only up to the nearest decoupling block on the right, and on the left up to the nearest decoupling block or the previous cut.
So the change $\Delta$ of the count is $O(N_0^{1/2})$ in every $L^p$, by Lemma E. It equals a function of the blocks within distance $k$ of the cut except with probability $Ce^{-c\sqrt k}$. So $|\operatorname{Cov}(\Delta,N_B)|\le CN_0e^{-c\sqrt k}$ for a block $B$ at distance $2k$, and
$\operatorname{Cov}(\Delta,N)=\sum_B\operatorname{Cov}(\Delta,N_B)=O(N_0)$. All cuts together change $\operatorname{Cov}(m,N)$ by $O(n^{1/3}N_0/T)=O(n/T)$.

With all cuts in place $m$ is a sum over independent windows. For one window, the window limit gives joint convergence of $\varepsilon m_{\text{window}}$ and $\varepsilon(N_{\text{window}}-\mathbb EN_{\text{window}})$ to the local time and the increment of $W$, with uniformly integrable squares. Their covariance tends to that of the limits, which is zero by (5). So each window contributes $o(N_0)$, uniformly in its place, for fixed $T$.
Let $n\to\infty$, then $T\to\infty$.

*Conditional variance.* This does not follow from the CLT alone. By steps 1 and 2 of section 7, along subsequences and for fixed $\eta$,
$$
\frac{\operatorname{Var}(m_1\mid N=n)}n\to\operatorname{Var}G_1-\operatorname{Cov}(G_1,H_1)^2 .
$$
(The weight turns the conditioning on $N=n$ into conditioning $H_1+H_2=0$, with $H_2$ independent Gaussian and $\operatorname{Var}(H_1+H_2)=1$.) Replacing $m_1$ by $m$ costs $O(\eta^{1/2})$ on the left, by step 3 there. On the right $\operatorname{Var}m_1$ and $\operatorname{Cov}(m_1,N_1)=\operatorname{Cov}(m_1,N)$ differ from $\operatorname{Var}m$ and $\operatorname{Cov}(m,N)$ by $O(\eta^{1/2}n)$,
since $\operatorname{Var}m_2\le C\eta n$ in the Poisson model. Let $\eta\to0$. $\square$

*Actual size (heuristic).* Given $N=k$ the data are $k$ iid observations from $f$, and the unnormalized loss has the minimizer for target $(n/k)f$. In the scaling of the mean law this gives
$$
\mathbb E[m\mid N=k]\approx\kappa I(f)\,k^{2/3}\Bigl(\frac nk\Bigr)^{1/3}=\kappa I(f)(nk)^{1/3},\qquad
\operatorname{Cov}(m,N)\approx\tfrac13\mathbb Em .
$$
The correction to the variance is about $-(\mathbb Em)^2/(9n)=O(n^{1/3})$. (Heights normalized by $k$ give $\frac23\mathbb Em$ instead.) Simulation, linear density, $n=300$, 8000 Poisson samples:

| Heights divided by | $\mathbb Em$ | Predicted covariance | Simulated (SE) |
|---|---:|---:|---:|
| $n$ | 35.17 | 11.7 | 12.1 (2.1) |
| $k$ | 35.47 | 23.6 | 21.0 (2.1) |

The effect on the variance is about 0.5, against $\operatorname{Var}m\approx110$.

## 9. Other densities

**$C^1$ density, $f>0$, $f'\ne0$ on a compact interval (sketch).** In local units the cost is (1) up to a factor $1+o(1)$. All inequalities in Lemma A before step (ii) are strict with fixed margins. In step (ii) the changes are proportional to $a_*$. The approximation term is
$n\int(f-\bar f)^2$, whose derivative in an end point is $n(f-\bar f)^2$, still bounded in local units. So Lemma A persists, the split formula of mean-constant.md section 2 replaces (2), and Theorems 1 to 4 should hold with the same $v$. The uniformity in $x$ has not been written out.

**Zeros of $f'$ and $f$, tails.** Missing is an upper bound: regions with small $|f'|$, small $f$ or large $|x|$ must contribute $o(1)\cdot n$ to the variance. The variance heuristic needs less than the mean. It is $v\int nf\,dx$, finite for every density, so I expect
$\operatorname{Var}m\sim vn$ even when $I(f)=\infty$, as long as $f'\ne0$ almost everywhere.

**Flat pieces.** With total probability $p$ of the flat pieces the same reasoning predicts $\operatorname{Var}m^+\approx[(1-p)v+p(2-\pi/2)]n$. For the normal limit the condition $f'\ne0$ almost everywhere is needed, because the Rayleigh part is not normal. For $\operatorname{Var}m\sim vn$ this formula shows that it is needed only if $v\ne2-\pi/2$, which is not proved (section 10).

## 10. Why sloping and flat densities have different constants

Both are density-free for the same reason: any local functional of scale $\sqrt{N_0}$ gives $\text{const}\cdot\int N_0\,dx/\ell=\text{const}\cdot n$. The constant depends on the functional.

* **Flat piece.** One window, whatever $n$. The curve is $u=0$, tied down at both ends. The count is $\sqrt{np}$ times the local time at zero of one bridge, a Rayleigh variable: $2-\pi/2=0.429$, and the law is not normal.
* **Sloping.** About $n^{1/3}$ windows. The curve moves to keep excursions short, and adjacent windows are correlated. The constant is the integrated covariance (3), 0.35 to 0.40 in simulations (see below), and the law is normal.

There is no reason for the two numbers to agree. For $f=1-\beta/2+\beta x$ the two regimes are joined by a function of the number of windows $M=(n\beta^2)^{1/3}$ (up to $1+O(\beta)$, for large $n$): $V(M)\to2-\pi/2$ as $M\to0$ and $V(M)\to v$ as $M\to\infty$.
Simulation at $n=400$:

| $\beta$ | $M$ | Samples | $\mathbb Em/\sqrt n$ | $\operatorname{Var}m/n$ (SE) |
|---:|---:|---:|---:|---:|
| 0 (exact) | 0 | | 1.237 | 0.408 |
| 0.05 | 1.0 | 2500 | 1.288 | 0.392 (0.011) |
| 0.2 | 2.5 | 2500 | 1.430 | 0.386 (0.011) |
| 0.5 | 4.6 | 2500 | 1.715 | 0.374 (0.010) |
| 1 | 7.4 | 2500 | 2.110 | 0.367 (0.010) |
| 2 | 11.7 | 2500 | 2.567 | 0.374 (0.010) |

The mean doubles while the variance ratio moves from 0.41 to about 0.37.

**The value of $v$ is not settled.** Pooling the six densities in [runs.csv](../sim/countlaw/runs.csv) by sample size gives

| $n$ | 100 | 300 | 1,000 | 3,000 | 10,000 | 30,000 |
|---|---:|---:|---:|---:|---:|---:|
| $\operatorname{Var}m/n$ | 0.348 | 0.375 | 0.361 | 0.403 | 0.384 | 0.382 |
| SE (normal approximation) | 0.006 | 0.009 | 0.009 | 0.019 | 0.017 | 0.053 |

For $n\ge3000$ together the ratio is 0.392 (0.012), against 0.348 (0.006) at $n=100$. So the ratio is not constant from $n=100$ on. It rises slightly, and 0.36 is probably too low for the limit. The [local model](local-model.md) gives $0.375\pm0.015$.
$v<2-\pi/2$ is likely but not established: finite-size corrections of relative order $n^{-1/3}$ are not negligible here, and the uniform density itself has 0.408 at $n=400$. This is a question for track E.

## 11. Attempts to refute, and checks

| Possible failure | Outcome |
|---|---|
| Distant data move the optimum everywhere | No. Forced knots have a fixed positive frequency (Lemmas A to D) |
| Forced knot works for Brownian motion but not at the scale of one observation | No. In Lemma A even $(\tau,\varepsilon)$, the same place with the other count, loses strictly |
| Heavy tail of the Borel law gives infinite variance | No. Bins have at most $O(N_0)$ observations up to exponential tails, and Lemma E bounds all moments |
| Variance of smaller order by self-averaging or rigidity of $u^*$ | No, section 6 |
| Fixing $n$ removes a positive fraction | No in the limit, by (5). For fixed $n$ the lower bound is proved directly |
| $v$ depends on $f$ through the changing rate $\lambda$ | No. $\lambda=1+O(n^{-1/3})$ within a window |

**Lemma A numerically.** Exact shortest paths on 200 random paths per value, $R=6$, $\rho=0.01$, $\gamma=0.001$. With $C_1=3$, 10, 40 and 1000 the knot $(0,0)$ was in the optimum every time, with a strictly positive margin. With $C_1=1$ it never was. The proof needs a much larger $C_1$, so $p_0$ there is
tiny. The actual coupling is far faster:

**Coupling numerically.** Density $2x$, $n=10^4$, 250 pairs of samples that agree above the 10% quantile and are independent below it. Distance from that quantile,
in local units $\int dx/\ell$ (21.7 in total), to the first knot that is exactly common to both fits:

| Distance $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Share beyond $k$ | 0.864 | 0.656 | 0.448 | 0.304 | 0.200 | 0.112 | 0.044 | 0.020 | 0.008 |

The decay looks exponential. The bound $e^{-c\sqrt k}$ comes from the crude treatment of the guards.

*Solver error seen this way.* Beyond a common knot the two problems are identical, so the fits should agree. In 33 of 250 pairs their counts there differ, so at least one of the two fits is not optimal (or the losses are tied within rounding).
In 20 pairs the scaled losses $nL$ of the two tails differ by more than $10^{-6}$, at most by 0.0033. The SD of the count difference is 3.1 at a mean of 243. This is negligible for the variance (about $0.1\%$ of it), but
[countlaw.cpp](../sim/countlaw/countlaw.cpp) is not an exact optimizer.

All simulations of samples use that solver.

## 12. New arguments since the first referee reports

Reread by the referees since ("Second pass" in both reports). Only small wording changes were made after that:

1. Section 5, partial sums and the fixed-$n$ bound (repair by referee A).
2. Section 6, from "Superblocks" to $A_2$ with (6), and everything after Lemma F: bins outside the slot, goodness, conditioning, number of good superblocks for fixed $n$ (issues 1 to 4 of referee B). Lemma F itself is unchanged.
3. Section 7, steps 1 to 4 for fixed $n$ (issue 6).
4. Section 8, the window limit and the four steps after it (issue 7), and the proof of Proposition 5 (issue 8).
