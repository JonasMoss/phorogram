## 11. Dilating the selected partition

**Proposition (Paper).** For each fixed floor $\delta>0$ and price
$\lambda\ge0$, put $P=\lim_L E\max F/L$ for the centred fitting score
$F=N-B-2X-\lambda m$. For any partitions whose expected score deficits
are $o(L)$,
$$
 \liminf_{L\to\infty} E[B+N-\lambda m]/L\ \ge\ P/3. \tag{9}
$$
Here the heights are still the empirical bin means. No human has read this.

To see that $P$ exists, concatenate optimisers on adjacent intervals.
Centred scores are additive and translation invariant in law. Their
expected maximum is superadditive and bounded above by $O_\delta(L)$.
For the noise bound, subdivide each bin of length $l$ into
$\lfloor l/\delta\rfloor$ equal pieces. This can only increase $N$.
Charge each piece to the $\delta$-cell in which it starts, with charge
at most the squared Brownian oscillation on that cell and the next
two divided by $\delta$. Starts are at least $\delta$ apart. For
$-2X-B$ use (3) with $u=2^{1/3}$. The limit is thus the supremum
over fixed block lengths $T\ge\delta$, by tiling and leaving one
terminal interval of length between $\delta$ and $T+\delta$.

Along a subsequence realising the liminf in (9) we may assume finite
limits $n,v,c,\mu$ for the expectations of $N,B,-2X,m$ per length.
Indeed $m\le L/\delta$, $N,B\ge0$, and the mean score per length
converges to $P=n-v+c-\lambda\mu$. An infinite liminf is trivial.
On the horizon $hL$, $h\ge1$, use Brownian motion $\sqrt h W(x/h)$
and multiply all cut positions by $h$. This keeps the partition
feasible. Taking expectations and limits gives
$$
 P\ge (n-\lambda\mu)/h-h^2v+\sqrt h\,c .
$$
There is equality at one, so the right derivative there is nonpositive.
Thus $c/2\le n-\lambda\mu+2v$, which gives (9). The derivative is of
the displayed elementary function alone. No regularity of the optimal
score in the floor or price is needed.

### Price and width exclusions

**Theorem (Computer-assisted).** Under the hypotheses of (9), the
limiting lower mean loss per length exceeds $0.8255>r_*$ whenever

* $0<\delta\le0.94$ at any price, or
* $\lambda\ge1.58$ at any floor.

The following table includes additional pairs. Each column allows all
smaller floors and all larger prices. No human has read this.

| Largest floor | 0.94 | 1 | 1.05 | 1.09 | 1.2 | 1.3 | 1.7 | 1.8 | 1.9 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Least price | 0.90 | 1.10 | 1.20 | 1.26 | 1.31 | 1.35 | 1.37 | 1.38 | 1.40 |

| Largest floor | 2 | 2.1 | 2.2 | 2.3 | 2.4 | 2.5 | 2.546 |
|:--|--:|--:|--:|--:|--:|--:|--:|
| Least price | 1.42 | 1.44 | 1.46 | 1.49 | 1.53 | 1.56 | 1.58 |

Suppose the limiting lower mean loss is at most $r=0.8255$.
On a subsequence realising it with $Em/L\to\mu$, the
[bin count inequality](bin-response.md#5-a-bound-on-the-number-of-bins)
and (9) give
$$
 \mu\ge\mu_0=0.358,\qquad P\le3(r-\lambda\mu).
$$
For a column $(d,p)$ the [checker](../sim/homogeneous/check-dilation.py)
tests (8) at $t=d^{3/2}$ with target $\alpha=3d(r-p\mu_0)$.
This gives a feasible competitor at any $\delta\le d$ with limiting
lower mean score per original length at least $\alpha/d$ at price
$p$. In fact it strictly exceeds this value because the checker gives
a positive uniform margin in (8) and $H\le2$. Its widths are at
least $d$, so at any $\lambda\ge p$ the score loses at most
$(\lambda-p)/d$ per length. Since $1/d<3\mu_0$ this contradicts
the displayed upper bound throughout the column. The
[wide-bin bound](bin-response.md#keeping-two-gaussian-coordinates-in-the-odd-form)
covers the larger floors.

For $\delta\le0.94$, §7 already covers prices through $0.32$.
Between $0.32$ and $0.90$ use both upper bounds with the *same* bin
density. Give weight $w\in(0,1)$ to the
[area bound](#what-a-low-loss-would-force) with $0.83$ replaced
by $r$ and weight $1-w$ to (9). With $u>1$ and $k=3-2w$, this gives
$$
 \begin{aligned}
 P&\le kr+1.329wu-w(2-2/u^3)/(12\mu^2)-k\lambda\mu\\
  &\le kr+1.329wu-
      \big[9w(2-2/u^3)(k\lambda)^2/16\big]^{1/3}.
 \end{aligned}
$$
The second line follows by minimising the two charges over $\mu>0$.

For each subinterval $[a,b]$ the checker supplies $w,u$, a price
$p\in[a,b]$ and a target $\alpha$ for (8) at $d=0.94$. Except for
one terminal bin all competitor widths lie between $d$ and $2d$.
Hence its limiting lower score per length is at least
$(\alpha+(p-a)/2)/d$ at $a$ and $(\alpha-(b-p))/d$ at $b$.
The checker verifies that each exceeds the second line above by
cubing. The upper bound is convex in price. Using this same policy
throughout each interval, the finite-horizon expected score is affine
in price, so its liminf is at least the chord of the two lower bounds.
This rules out all intermediate prices.
