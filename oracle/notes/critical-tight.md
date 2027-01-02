# An order-one bracket for the global histogram transition

Research proof draft. The global argument is on paper. Lean checks three
local algebraic steps listed at the end. The limits on both sides are in Lean by
[another proof](#the-lower-side-in-lean).
It builds on the [global first-order reduction](critical-global.md)
and the [two endpoint scan bounds](critical-extremes.md#1-continuous-scan-estimates).
The key change is to count possible paths of cuts by their discrete
second differences. The bound is exponential in the number of cuts
with a constant base, even as the minimum width tends to zero.

The [fixed-offset follow-up](critical-curve.md) gives a separate paper
argument for the curve and the limiting offset of the crossing.

## Claim and interpretation

Use exactly the assumptions of the [global statement](critical-global.md#statement),
including the positive-density model, finitely many flat or smooth sloping
pieces, continuous endpoints, fixed powers, iid observations,
$L=2\log(n^{-1/3}/w)\to\infty$, $nw/(\log n)^3\to\infty$ and
$\lambda/L\to1$. Write
$$
 B_L=L+\tfrac53\log L,\quad d=(n/L)^{1/3},\quad
 T_j=6^{-1/3}\int_0^1 f^j(f'^2/f)^{1/3},\quad C_j=T_j/2.
$$
For any one-unit near maximiser of the weighted criterion the proposed
limits are

| Price sequence | Number of bins divided by $d$ | $d^2D_\gamma$ |
|---|---:|---:|
| $\lambda-B_L\to-\infty$ | $2T_0$ | $3C_\gamma$ |
| $\lambda-B_L\to+\infty$ | $T_0$ | $C_\gamma$ |

The limits are in probability, and for loss also in mean absolute error
under the measurability and smoothing assumptions of the global statement
(in particular use $1/n$ uniform mixing at zero power for expectations).
Thus even an arbitrarily slowly diverging additive margin suffices.
We neither identify the limiting risk at a fixed offset nor prove a
positive lower bound on the width of the transition. An order-one
**bracket** is compatible with an even sharper step inside it.

It suffices to treat $\lambda=B_L\pm A$ with
$A\to\infty$ and $A\le\log L$. The remaining indices satisfy the
fixed-gap results of Sections 3–5 of the global argument. In the proof
below constants $c,C$ are strictly positive, can change between uses
and are independent of $L,A$ and the block size.

## The lower side in Lean

**Lean**, [`price_below_pieces`](../lean/PriceSides/BelowMain.lean): if $\lambda/L\to1$ and $\lambda-B_L\to-\infty$, then
$d^2\,\mathbb E D_\gamma\to3C_\gamma$ for the assumptions above, a fixed measurable choice of the fit and heights mixed with
uniform mass $1/n$. [`abs_below`](../lean/PriceSides/InProb.lean) and [`abs_above`](../lean/PriceSides/InProb.lean) give the limits of the loss and
of the number of bins in mean absolute error, on both sides. No human has read it. The proof is shorter than
the one below and does not count paths.

1. *Prices between $L$ and $B_L$.* On a tile that is short compared with $h$, a noise bin that pays for itself is found
   next to the best cut with probability tending to one. So for each weight $v$ the sum of $v$ over the short bins, times $h$, has the same limit as
   over the cuts between long bins. That limit is $\int v/r$ on a slope, with $r=(6f/f'^2)^{1/3}$.
2. *Lower prices.* Compare with the price $\max(\lambda+1,L)$. A higher price cannot give a higher paid weight, so at $\lambda$ the short
   bins weigh at least as much in the limit, at the fitting power.
3. *Upper bound.* Outside rare tiles a long bin ends where a short one starts. So for every weight $v\ge0$ the short bins weigh at most as much as
   the long ones, up to $o(1)$. Used for $Kf^\alpha-f^\gamma\ge0$, this carries step 2 from the fitting power to every other power.
4. The noise in a short bin is $L$ to first order, so the short bins cost $T_\gamma=2C_\gamma$, and the long ones $C_\gamma$.
5. *From means to probability.* The first-order result gives the limit of the weighted number of long bins in probability. Being nonnegative with
   the same limit in mean, it converges in mean absolute error. By step 3 the short bins exceed the long ones by $o(1)$ in mean, and their
   means agree. So the short bins converge too, and with them the number of all bins and the loss.

**Which fits.** `price_below_pieces` is for a fixed choice of the fit. [`below_full`](../lean/PriceSides/BelowMass.lean) is the same for every observable family of near-maximisers, with mixing only at $\gamma=0$,
and so are `abs_below` and `abs_above`. Short statements for positive $f\in C^2$ with $f'\ne0$ are [`price_below`](../lean/PriceSides/BelowMain.lean) for the mean, and
[`below_prob`](../lean/PriceSides/InProbMain.lean) and [`above_prob`](../lean/PriceSides/InProbMain.lean) in probability.

## Inputs and uniform comparisons

Put $l=\log L$, $k=\lceil l\rceil$, $h=1/d$, $q=w/h=e^{-L/2}L^{-1/3}$.
Use only the exceptional-count and local approximation parts of
[Section 6](critical-global.md#6-refinement-to-a-log-log-window),
not its location test. In particular:

* Apart from $o_P(d/k)$ breaks the long bins form regular runs with
  spacings comparable to $h$, each intervening gap empty or occupied
  by one short of length between $w$ and $hL^{-6}$. Shorts in longer
  runs or incident to exceptions contribute $o_P(d/k)$ bins. This
  uses $|\lambda-L|\le 3l$ and
  $\sqrt{l/L}+\sqrt{\log n/(nw)}=o(1/k)$.
* Work on one deterministic enlarged tile of length $O(k)$ in units
  $h$, on a slope. It has room for any block of $k$ regular longs
  starting in the central tile. Use the Brownian approximation and
  [bridge splitting](critical-global.md#41-separate-the-two-sources-of-randomness)
  with independent standard motions $W,U$. As there, the approximation
  is uniform with $o_P(1)$ error per bin. A comparison changing one
  interior cut and inserting or deleting one short involves only a
  bounded number of bins. Unchanged terms cancel first.
* Collapse a short to its left endpoint, calling that cut marked.
  The skeleton $t_0<\cdots<t_k$ has gaps $r_i=t_i-t_{i-1}$ between
  two fixed positive constants. Its long score is
  $$
  G(t)=\sum_i\frac{[a\sqrt L(t_i^2-t_{i-1}^2)/2+W(t_i)-W(t_{i-1})]^2}{r_i},
  $$
  where $a$ is uniformly positive and bounded. A mark of length $u$
  at $t_i$ adds $Z_U(t_i,t_i+u)^2-\lambda$, where $Z_U(x,y)$ is the
  increment divided by $\sqrt{y-x}$. All these scores are in units
  of the tile's positive fitting weight.

Hereafter the good tile event includes the uniform approximation with
constant error, all Brownian increments of $W$ of bounded length
(up to twice the maximum regular spacing plus one) bounded by
$C\sqrt l$, and all short scan squares of $U$ at most $L+C l$.
Its complement has probability $o(1)$ uniformly in the tile by
reflection on $O(k)$ bounded intervals and the scan upper bound.
Keep a fixed extra buffer around the block so the local tests below
stay in the enlargement. On the good event, every admissible local
replacement gains at most $C$ in the displayed model by one-unit
near optimality. We derive necessary tests there and bound their
**unconditional** probabilities. In particular we never condition the
motions on the selected cuts or the good event.

## 1. Coarse locations and a summable cost for bending

Take $R=L^{-1/3}$, $p_i=\lfloor t_i/R\rfloor$ and set
$$
 D_i=p_{i+1}-2p_i+p_{i-1},\qquad 1\le i<k.
$$
Consider only deterministic integer tuples compatible with the gap
bounds. Write $H_i$ for zero at an empty cut and the score contribution
of its short at a marked cut. Deleting the possible mark and moving
the cut by $v$, $|v|\le 2R$, yields
$$
 \Delta_i G(v)\le H_i+C,\qquad -C\le H_i\le C l.                  \tag{1}
$$
The lower bound follows at $v=0$. Other marks stay fixed. For large
$L$ all replacements satisfy the width constraint.

Here are useful details of the expansion. With
$\Delta W=W(t_i+v)-W(t_i)$,
$$
 \Delta_i G(v)=
 \frac{a^2 L}{4}(r_i+r_{i+1})[(r_{i+1}-r_i)v-v^2]
 -a\sqrt L(r_i+r_{i+1})\Delta W
 +a\sqrt L v[W(t_{i+1})-W(t_{i-1})]+E,
$$
where
$$
 |E|\le C(\sqrt l\,|\Delta W|+l |v|).                            \tag{2}
$$
Indeed only two squared Brownian increments divided by their lengths
change. Factor each difference of squares and use the lower spacing
bound for both denominators. Keeping this difference estimate instead
of bounding each square by $O(l)$ is essential at the fine scale.

Take $v=\pm R$ with the sign of $r_{i+1}-r_i$. Write
$I_i=[(p_i-2)R,(p_i+3)R]$, and let $O_i$ be the oscillation of $W$
on $I_i$ divided by $\sqrt R$. Since $LR^2=\sqrt{LR}=L^{1/3}$,
(1)–(2) imply
$$
 |D_i|\le C(1+O_i).                                               \tag{3}
$$
In detail, the deterministic gain is at least
$cLR|r_{i+1}-r_i|-CLR^2$, the random terms cost at most
$C[\sqrt{LR}O_i+\sqrt{Ll} R+lR]$, and the rounding error in
$(r_{i+1}-r_i)/R$ is at most two. For a fixed tuple, the $I_i$ are
disjoint for large $L$. Thus the necessary event (3) has probability
at most $C e^{-c D_i^2}$ per site by Brownian scaling and reflection.
This estimate applies to **all** interior cuts, including empty ones.

## 2. A fine cell test with no logarithmic loss

For one fixed coarse tuple and one interior index let $D=D_i$.
Subdivide the coarse cell into $N=\lceil LR\rceil$ equal cells of
length $s=R/N\in[1/(2L),1/L]$. In one such cell $F=[x,y]$ write
$O=\sqrt L\,\operatorname{osc}_F W$, with uniformly sub-Gaussian
tails. Suppose the cut lies in $F$ and $H_i+C\le j$ for some $j\ge1$
(enlarge the slack by one if necessary).

For $|v|\le 2R$, (1)–(2) imply
$$
 W(t_i)-W(t_i+v)\le
 C j/\sqrt L+C(1+|D|)|v|/\sqrt R .                               \tag{4}
$$
To see this, when $\Delta W<0$ absorb $C\sqrt l|\Delta W|$
into the positive $\sqrt L$ term. Use
$|r_{i+1}-r_i|\le R(|D|+2)$ and $\sqrt L R=1/\sqrt R$.
For the other sign (4) holds automatically.

Consequently, for $0\le u\le R$ both $W(x)-W(x-u)$ and
$W(y)-W(y+u)$ are bounded above by
$$
 C(j+1+O)/\sqrt L+C(1+|D|)u/\sqrt R.                              \tag{5}
$$
Here the extra shift $s$ in (4) costs $O(1/\sqrt L)$ since
$|D|\le C/R$. These tests depend only on increments in $I_i$.
Conditional on the internal increments in $F$, the two outside
processes are independent standard Brownian motions. For $z,b\ge0$,
$$
 \Pr\{\sup_{0\le u\le1}(W(u)-bu)\le z\}
 =\Phi(z+b)-e^{-2bz}\Phi(b-z)\le C(1+b)z .
$$
The inequality follows by subtracting $\Phi(b-z)$ and using
$1-e^{-2bz}\le2bz$. Hence the conditional probability of (5) is at most
$$
 \frac{C(1+|D|)^2 (j+1+O)^2}{LR}.                               \tag{6}
$$
This bound uses the actual cell oscillation, not the largest oscillation
over the tile. It remains valid conditional also on $U$, which is
independent of $W$. We have replaced existence of a selected point
by tests at deterministic cell endpoints.

## 3. Probability of the wrong choice at one coarse site

A wrong choice means a mark above the centre or an empty cut below
it. In the enlarged fine cell $[x,y+L^{-6}]$ let $M^+$ be the
maximum squared $U$ scan with lengths in $[q,L^{-6}]$.
Let $M^-$ denote the maximum squared scan inside $F$ over lengths
$[q,2q]$. For fixed $C_1$ the continuous scan bounds give
$$
 \Pr(M^+\ge B_L+z)\le C e^{-z/2}
 \quad(-C_1\le z\le C_1 l),\qquad
 \Pr(M^-\le B_L-A/2)\le \exp(-c e^{A/4}).                         \tag{7}
$$
Indeed $(Lq)^{-1}L^{3/2}e^{-B_L/2}=1$ and $s\asymp1/L$.
The lower scan bound uses just positive increments. For non-strict
thresholds the upper bound follows by taking levels from below.

**Above.** If the cut is marked, $M^+\ge\lambda-C$ by (1).
Sort the possible contribution $H_i$ into bands
$m\le H_i+C<m+1$, $m=0,1,\ldots,O(l)$. Each band requires
$M^+\ge B_L+A+m-C$. Apply (6) with $j=m+1$ and average over
$O$ independently of the scan. Summing the resulting bound over
bands and the $N$ fine cells costs at most
$$
 C(1+|D|)^2 e^{-A/2}\sum_{m\ge0}(m+2)^2e^{-m/2}.
$$

**Below.** An empty cut satisfies (6) with fixed $j$. Inserting any
interval used for $M^-$ moves the skeleton cut within $F$. Formula
(2) and the expansion above it give $|\Delta_i G|\le C(1+O)$
for these moves, since $L s\le1$ and both spacings are bounded.
Thus near optimality requires $M^-\le B_L-A+C(1+O)$.
Either $C(1+O)>A/2$ or the second event in (7) holds.
Average (6) over the internal increments and $U$. By the sub-Gaussian
tail of $O$, the expectation of $(1+O)^2$ on the first event is at
most $C e^{-c A^2}$, with adjusted constants. After summing the
$N$ cells the bound is $C(1+|D|)^2(e^{-cA^2}+\exp(-c e^{A/4}))$.

In either case we have a necessary event for a wrong choice anywhere
in the coarse cell of probability at most
$$
 C(1+|D|)^2 e^{-c A}.                                             \tag{8}
$$
Its definition uses only increments of $W,U$ on $I_i$. The factors
$LR$ have cancelled **before** using the coarse test.

## 4. Sum over all selected neighbours

At a specified wrong site take the smaller of the probability bounds
(3) and (8), bounded in turn by their geometric mean. Absorbing the
polynomial factor in a weaker Gaussian gives
$$
 C e^{-c D_i^2-c A}.
$$
There is no independence assumption between the two tests at the same
site. At an unspecified site use (3) alone. For a **fixed** coarse
tuple the resulting necessary events are independent across sites:
the increment intervals $I_i$ are disjoint and the test bounds have
eliminated all actual neighbour values. Therefore the probability
on the good event of a compatible block with a specified set of $m$
wrong choices is at most
$$
 C^k \exp\{-c\textstyle\sum_{i=1}^{k-1}D_i^2-c A m\}.           \tag{9}
$$
We have bounded an intersection with the good event by dropping that
event after deriving the tests. No probability of tile failure is
multiplied by the number of tuples.

The two initial integers $p_0,p_1$ have at most $C(k/R)^2$ possible
pairs. Given those, the $D_i$ determine the entire coarse path by
$p_{i+1}=2p_i-p_{i-1}+D_i$. Sum the numerical bound (9) over all
integer second differences, enlarging the sum only after obtaining
it on compatible separated tuples. Since
$\sum_{z\in\mathbb Z} e^{-cz^2}<\infty$, and the subsets cost at
most $2^k$, the probability of any such block with at least $m$
wrong choices on the good event is bounded by
$$
 C(k/R)^2 C_2^k e^{-c A m}.                                     \tag{10}
$$
For each fixed $0<\rho<1$ take $m=\lceil\rho k\rceil$.
The log of the prefactor is $O(k)$ because $k=\lceil\log L\rceil$.
Thus (10) vanishes for **every** $A\to\infty$. With the tile
failure probability added once, this is $o(1)$ uniformly over tiles.

There are $O(d/k)$ tiles, each containing at most $O(k)$ regular
starts. Markov's inequality therefore discards only $o_P(d)$ starts.
Alternatively, at most a constant number of disjoint full blocks
start in a failed tile, costing $O(k)$ cuts there. Split each regular
run into disjoint blocks of $k$ and a remainder. The $o_P(d/k)$
breaks cost $o_P(d)$ remainder cuts, and the interfaces between
full blocks cost $O_P(d/k)$. The other blocks have at most $\rho k$
wrong choices each. Sending $\rho$ to zero proves that the number
of wrong interfaces is $o_P(d)$.

By [the global reduction](critical-global.md#5-from-blocks-to-loss),
weighted short count and fitted noise both tend to zero above, and
to $T_\gamma$ below at evaluation power $\gamma$. The scaled projection
bias tends to $T_\gamma/2$ on both sides. This proves the claimed
limits, including the expectation conclusion via the same price-band
envelope. Only loss has an expectation assertion here.

## What this does and does not locate

For any fixed tolerance in the fraction of wrong decisions, a sufficiently
large **constant** $A$ already makes (10) decay exponentially in $k$.
More precisely the proof gives an asymptotic bound of order $1/A$
for that fraction when $A$ is large and fixed: take $\rho=C_3/A$
with $C_3$ large enough to dominate the log prefactor per site.
The bound concerns the fraction among regular interfaces, whose count
divided by $d$ tends to $T_0>0$.

At fixed small offsets the entropy term in (10) can dominate. Computing
a limiting curve would require information about which competing cuts
actually win, beyond the necessary conditions used here. In particular
there is no conclusion that $B_L$ itself is a midpoint, or that the
limiting risk is continuous there.

## 5. A price crossing that is tight on the sample itself

The bracket can also be stated for a random crossing, without assuming
that the risk itself is monotone. Use the actual penalty weight
$P(D)=\sum_I g_I^\alpha(1-N_I/n)$ and fix $T_\alpha<\tau<2T_\alpha$.
For each price in $[L/2,2L]$ consider all fits within one unit of
the optimum. Define $\widehat\lambda_\tau$ as the supremum of prices
where at least one such fit has $P(D)/d\ge\tau$, using the left
endpoint if the set is empty. Then, in outer probability,
$$
 \widehat\lambda_\tau=B_L+O_P(1).
$$
In fact the same bracket works if we take any one near maximiser per
price. These crossings are theoretical diagnostics since $T_\alpha$
depends on the density.

For prices $x<y$ and near maximisers $D_x,D_y$, adding the two
optimality inequalities gives
$$
 P(D_y)\le P(D_x)+2/(y-x).
$$
At $B_L\pm A$ for any deterministic $A\to\infty$, $A\le\log L$,
the [penalty approximation](../lean/Penalised/FastPenalty.lean) gives
$P/d=U_\alpha+S_\alpha+o_P(1)$, hence limits $2T_\alpha$ on the
left and $T_\alpha$ on the right. Use one reference fit at each of
these two deterministic prices, for instance the sample-only near
maximiser. With probability tending to one the two weights divided
by $d$ are separated from $\tau$ by a fixed positive margin.
The displayed inequality then puts **all** near maximisers above
the weight threshold for prices below $B_L-A-1$ and below it for
prices above $B_L+A+1$. The two reference fits suffice even for
an uncountable price interval. Tightness follows because this works
for every such diverging $A$: otherwise a subsequence with fixed
positive tail probability at radii tending to infinity would
contradict it after halving the radii and capping at $\log L$.
At $\alpha=0$ the weight is the bin count minus one almost surely.

## Audit notes

* **Short clusters.** The aggregate pair bound by itself does not
  justify isolation. It is used together with absolute single-score
  saturation. The rate $O_P(de)$ in the exceptional-count argument
  is needed because an isolated break can discard $k$ regular cuts.
* **Approximation.** For growing tiles one cannot multiply the KMT
  error at the shortest scale by the maximum signal at the longest
  scale. The short and long estimates in Section 6 of the global
  draft must be applied separately. A move uses at most two adjacent
  longs and a short on either side of the comparison. The untouched
  terms are identical even if a neighbouring cut has its own mark.
* **Conditional independence.** The bridge exchange is a coupling
  with vanishing error, not an independence assertion about the
  empirical counts. The two reflection tests use increments outside
  the deterministic fine cell. Conditioning on the chosen point or
  on its optimality would invalidate that calculation.
* **Counting.** Summing (6) over fine cells after replacing $O$ by
  the maximum oscillation would cost a logarithm. Applying the
  geometric mean before summing fine cells would cost a power of
  $L$. Neither loss is affordable. Estimate (8) must come first.
* **Scope of verification.** The probability bounds and their
  composition are on paper. The location argument, KMT coupling
  and random crossing remain outside Lean.

### Reproducing the algebra checks

[FastCutAudit](../lean/Penalised/FastCutAudit.lean) proves
`CutAudit.move_cut` for the exact change of two adjacent scores with
$b=a\sqrt L$, `CutAudit.noise_change` for each term of (2), and
`penalty_at_higher_price` for the actual empirical criterion in
Section 5. The noise estimate with spacings at least $m>0$ and
increments of magnitude at most $K$ reads
$$
 |w^2/s-u^2/r|\le 2K|w-u|/m+K^2|s-r|/m^2 .
$$
Taking $K=C\sqrt l$ gives (2). Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedCutAuditCheck.lean` from the repository root.
