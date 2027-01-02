# Long excursions and the microscopic count

**Paper argument.** Independent AI checks covered the cost construction
and the amplification, taking the cited bridge results as inputs.
We use the marked bridges, reward $f$
and units of [the pinned bridge criterion](micro-bridge.md) (MB).
The price is zero. We give an upper bound in probability for the
cost after subtracting the cubes of the excursion lengths and the
energy of the endpoint chord. Combined with the lower bound in
[ratio one](ratio-one.md) Theorem 4, this places the free terminal
cost between local time times a logarithm and local time times a
power of a logarithm with high probability. The upper bound also
applies on selected intervals with specified endpoint heights.

The application to the Gaussian and return constants is conditional.
Write $H=\log S$. For bounded deterministic $a_S$ on any sequence
$S\to\infty$, suppose that for every fixed $\epsilon>0$ eventually
$$
 \int_0^S \Pr(|F_t(f)-a_S L_t|>\epsilon\sqrt S)
                 \frac{3\sqrt t}{2 S^{3/2}}\,dt\le H^{-400}.       \tag{1}
$$
Then the conclusions of MB §1 hold, including convergence of the centers.
This replaces $S^{-p}$, $p>1$, in MB (9) by an inverse logarithmic
power. In particular **any** positive polynomial decay exponent suffices.
The exponent 400 is for convenience. We do not prove (1).

For the clipped count, §4 gives a separate sufficient condition
in (8). It only involves the variance of the optimal reward for
an unconditioned clock at deterministic local lengths. It needs
no assumption about convergence of its means.

The idea is to use two long excursions just **outside** a selected
subpath. The excess cost puts each endpoint into a short local time
window with a corresponding height bound. Their product costs only
logarithms. Many disjoint subpaths can be tested against the same
affine function, so the price of locating that function is paid once.

## 1. Excess cost on a block

For Brownian motion started at zero let $\tau$ be the inverse local
time, with jumps of duration $D$ at local times $r$ of intensity
$dr\,\rho(dD)$, $\rho(dD)=(2\pi)^{-1/2}D^{-3/2}dD$.
The marks are an independent Poisson process of intensity $dr\,dy$.
We work on a deterministic local time block of length
$B=\sqrt S H^2$, starting the clock at zero there. For endpoints
at nonjump times $a<b$ and specified heights, let $g$ be their chord
in clock time. For a polygonal path $Z$ through marks between them set
$$
 E(Z)=\frac1{12}\left(\sum_{\rm edges}d^3-\sum_{a<r<b}D_r^3\right)
       +\int_{\tau_a}^{\tau_b}|Z'-g'|^2\,dt .                  \tag{2}
$$
Here $d$ denotes the duration of an edge. This differs from the cost
by a constant at fixed endpoints. Both terms are nonnegative since
the clock is pure jump and each jump belongs to a single edge.

For endpoint heights of absolute value at most $S^4$, a minimum exists.
Comparison to the chord bounds the integral
in (2) by $(\tau_b-\tau_a)^3/12$, so Cauchy–Schwarz confines
every improving path to $|Z|\le S^4+\tau_B^2$. This is a common
finite Poisson box.

**Block estimate.** With probability tending to one, simultaneously
for all endpoints of heights at most $S^4$ in absolute value satisfying
$$
 |a-r|,\ |b-r|\ \ge \sqrt{D_r}/H^6
                 \quad\text{for every jump of this block } D_r\ge H^{40},   \tag{3}
$$
the minimum of (2) is at most $\sqrt S H^{140}$.
Moreover, the neighborhoods excluded in (3), even doubled, cover
$o(B)$ length and both deterministic block ends satisfy (3) with
probability tending to one. The statement includes availability of
the marks used below. It is a statement in probability. We take
no expectation of an untruncated inverse spacing.

### 1.1. Clock estimates

Call a jump large if $D\ge H^{40}$. The following events hold
simultaneously with probability tending to one.

* The total duration is at most $S H^{10}$, by stable scaling
  $\tau_l\stackrel d=l^2/N^2$ for standard normal $N$. The sum of
  durations of jumps smaller than $H^{40}$ is at most $\sqrt S H^{24}$
  by integration and Markov. The sum of $\sqrt D$ over large jumps
  is at most $\sqrt S H^5$ by the same argument truncated at $SH^{10}$.
  This gives the length assertion. At either deterministic end
  the expected number of covering neighborhoods up to that truncation
  is $O(H^{-5})$.
* Every interval in local time of length $l\ge S^{-10}$ has
  duration at least $l^2/H^4$, even counting only interior jumps.
  Use contained dyadic mesh intervals of length at least $l/4$
  and the Gaussian tail in the scaling identity. All mesh unions
  here have polynomial size.
* For dyadic $w$ from $H^{40}/2$ to $2S H^{10}$, any interval of
  length $l$ contains at most $C H^2(1+l/\sqrt w)$ jumps of size
  in $[w,2w)$. Cover by cells of length $\sqrt w$ and use Poisson
  tails. Also any interval with no jump above $D\ge H^{40}$ has
  duration at most $C D H^4$. Indeed at the next dyadic $w\ge D$,
  every full mesh cell of length $\sqrt w H^2$ contains a jump
  above $w$ except with probability $\exp(-cH^2)$ per cell.
  The duration contributed by jumps up to $w$ in any such cell,
  including terminal partial cells, is at most $wH^4$ except with
  probability $\exp(CH^2-H^4)$ by the exponential moment at $1/w$.
  Use at most two cells up to endpoints. For $D>SH^{10}$ the
  total duration bound suffices.

For a large jump put
$$
 r_D=\min\{\sqrt D,\ \text{distance in local time to another
                                   jump of size at least }D\}.
$$
Use only jumps of this block. With high probability all $r_D\ge S^{-3}$,
by the expected pair count. We next assign a number $A_D$ to each
large jump. Take the least dyadic $A\ge1$ such that, on **each** side
up to local distance $\delta=1/(r_D\sqrt A)$, the sum of durations
of smaller jumps is at most $A/D^2$. Clip to the block. The test is
monotone and eventually holds. Write $\delta_D=1/(r_D\sqrt{A_D})$.

We claim that with high probability
$$
                    \sum_D A_D\le\sqrt S H^8.                 \tag{4}
$$
Insert a jump of size $D$ and condition on jumps at least as large.
The conditional probability of failure at $A$ is at most
$C\delta D/\sqrt A=C D/(r_D A)$, by domination by the full stable
clock. In the insertion calculation restrict to $D\le SH^{10}$ and
$r_D\ge S^{-3}$. For each such size,
$\Pr(r_D<x)\le Cx/\sqrt D$ for $x<\sqrt D$, so the truncated
expectation of $D/r_D$ is at most $C\sqrt D H$. Integrating against
$B\rho(dD)$ costs at most $C\sqrt S H^4$. Thus the expected sum
of $A_D\wedge S^2$ on this restriction is at most $C\sqrt S H^5$
by summing dyadic tails. Markov gives (4), since its right side
is smaller than $S^2$ and the restriction holds for all jumps
under consideration with high probability.

### 1.2. Constructing a competitor

Start from the chord. In a remaining interval take the largest jump
$D$, provided it is large. On either side use the current endpoint
if its local distance from the jump is less than $\delta_D$.
Otherwise place a mark at local distance in
$[\delta_D/4,\delta_D/2]$ on that side, at height within
$H^2/\delta_D$ of the **current** chord at the mark's clock time.
Join the two resulting vertices across the jump, finalize this
edge and recurse on the remaining side intervals. If there is
no large jump, keep the edge.

When placing a mark discard neighborhoods of every large jump $d$
of local radius $\min(\delta_D,\sqrt d)/H^6$. At least $\delta_D/8$
length remains in the proposed window. Indeed for each dyadic
band $[w,2w)$, the count estimate on the window enlarged by
$\delta_D$ gives removed length at most
$C H^{-4}(1+\delta_D/\sqrt w)\min(\delta_D,\sqrt w)$.
There are $O(H)$ bands. This rule gives the following separation
at every later step. The endpoint facing an unprocessed jump $D$
is at distance at least $c r_D/H^6$ from it. For an original
endpoint use (3). For an endpoint created by an ancestor step, its jump
$d$ was larger than $D$. Thus if the jump locations are at least $\delta_d$ apart use the triangle
inequality and $r_D\le |r(d)-r(D)|$, where $r(d)$ denotes the
location of $d$. Otherwise use the discarded neighborhood, since
$r_D\le\min(\delta_d,\sqrt D)$.

All the required marks exist on one event of high probability.
Conditional on the clock there are at most two proposed windows
per large jump. Only full windows inside the block need be tested.
For any fixed affine function on clock time, using half the height
tolerance gives void probability at most $\exp(-cH^2)$.
A polynomial net suffices. Indeed $S^{-3}\le\delta_D\le S^3$
by the bounds above for large $S$, and at most $S$ steps add
at most $H^2/\delta_D$ each to the absolute height bound.
Each chord being tested spans at least $H^{40}$ in clock time,
so its intercept and slope are bounded by $S^{10}$. A mesh of
$S^{-8}$ in both coordinates approximates it to within half the
tolerance on the whole clock range. This gives simultaneous
availability even for endpoints chosen using the marks.

On each finalized edge the duration is at most $CD H^4$ and the
extra duration beyond $D$ is at most $2A_D/D^2$. Its cubic excess
is therefore at most $CH^8 A_D$. For the kinetic cost, when an
endpoint is newly inserted the adjacent side interval has local
length at least half the old distance, hence clock duration at least
$c r_D^2/H^{16}$. The center has duration at least $D\ge r_D^2$.
Subtracting the old chord, the increase in energy is the sum of
squared differences of the deviations divided by the new durations.
It is at most $C H^{20}/(\delta_D r_D)^2=C H^{20}A_D$.
For the edges left without large jumps use their maximum duration
$C H^{44}$ squared times their total duration at most $\sqrt S H^{24}$.
Adding and using (4) proves the block estimate. $\square$

In particular for fixed initial height zero and free terminal height,
use terminal height zero as a competitor and take $L=B$, inverting
the continuous increasing function of $S$. The minimum
after subtracting the jump cubes divided by 12 is at most
$L(\log L)^{141}$ with probability tending to one. This complements
the $cL\log L$ lower bound quoted above.

## 2. Amplification with exterior excursions

Set $R=S^{3/2}$ and take an ordinary marked bridge of duration
$R^{1/4}\le s\le 2R$. We prove, for each fixed $\epsilon>0$ and all
large $S$, uniformly in $s$,
$$
 \Pr(|F_s(f)-a_S L_s|>\epsilon(\sqrt R+L_s))\le R^{-11}.       \tag{5}
$$
This is the relaxed version of MB (1) justified at the start of MB §7.
We only use that relaxation and MB §§1–6. Write $C$ for constants
that may depend on $f$ and the bound on the centers. A negligible
probability below is $O(S^{-m})$ for every fixed $m$.

### 2.1. Locating a block

On either half, read from the exterior endpoint of the bridge,
the law up to the midpoint has density at most $\sqrt2$ relative
to Brownian motion with marks. Thus bounds on all complete blocks
may be proved for Brownian motion continued past the midpoint.
Use local time intervals $[iB,(i+1)B]$ from each exterior end.
The following hold except with negligible probability.

1. $L_s\le\sqrt R H^2$. Every unit clock interval has local time
   at most $C H^2$. Use the Gaussian tail for local time on the
   halves, covering each by deterministic clock intervals of
   length at most two. For a nonzero starting position first hit
   zero before applying the same bound.
2. Every selected edge has local time length at most $H^4$.
   Indeed if it has more, the part at clock distance at least
   one from both ends has local time at least $H^2$ and the open
   strip of profitable insertions there has vertical width at least
   one. Apply MB §5's Poisson pair bound with void factor $e^{-H^2}$
   on the event in item 1.
3. Assign an edge's reward to its initial vertex in the direction
   of reading. On any local time interval of length $l$ in either
   half, the sum of absolute assigned rewards is at most
   $C(l+H^2)$. Indeed at most one edge leaves the interval. For
   internal edges use $|f(d)|\le C_f\min(d,1)$ and subadditivity
   to bound by $C_f$ times the sum of $\min(D,1)$ over jumps.
   Cover by intervals with integer local time endpoints on a
   Brownian continuation up to $\lceil\sqrt R H^2\rceil+2$.
   The exponential moment at one is at most $e^{Cl}$ on length
   $l$, so a polynomial union suffices. For the edge crossing
   the midpoint either assignment can be used, incurring at most
   $2C_f$ error in combining the two halves.

Fix small constants $\theta,\delta,\xi>0$ depending on $\epsilon$
and the bounds above. Tile each block by consecutive local intervals
of length $b=\xi\sqrt S$, ignoring the final remainder. Call a block
good if the estimates of §1 hold (including the clock bounds and
the excluded length bound), and the following two conditions hold.

* At most a fraction $\theta$ of its tiles have duration above $S$.
* In each tile there is a jump of size at least $S/H^6$ in each
  of the two strips of local distances $[\delta b/4,\delta b/2]$
  from the respective ends.

Under Brownian motion the good indicators are independent across
blocks, using the clock relative to each block start and the marks
in the block only. Their common probability tends to one. Indeed
the tile durations are independent with probability $O(\xi)$ of
exceeding $S$ by stable scaling, so choose $\xi$ sufficiently small
after $\theta$. The probability of missing one strip is at most
$\exp(-c\delta\xi H^3)$, and there are $O_\xi(H^2)$ tiles.
For every prefix of $j$ full blocks up to the horizon in item 1,
the number of bad blocks is at most $\theta(j+\sqrt R/B)$ except
with negligible probability. This follows by the exponential moment
at one of the bad indicators, since $\sqrt R/B=S^{1/4}/H^2$.
The prefix bound applies at the random number of complete blocks
by the half-bridge density bound.

Suppose (5)'s deviation occurs, choosing its positive sign. For
a local interval take its signed discrepancy to be the signed
difference of the assigned reward and $a_S$ times its local length,
using half-open intervals. It is bounded in magnitude by
$C_0(l+H^2)$ for a fixed $C_0$. Discard both partial blocks at
the midpoint and the bad blocks. In each good block discard the
first and last $\theta B$ (rounding out to tile boundaries),
the tile remainder and the tiles longer than $S$ in clock time.
The discarded discrepancies sum in absolute value to at most
$$
 C_1\theta(\sqrt R+L_s)+o(\sqrt R+L_s)
$$
with $C_1$ independent of the three small parameters. This uses
$H^2=o(b)$, $b=o(B)$, $B=o(\sqrt R)$ and the prefix bounds.
Choose $\theta$ small enough to make this loss less than
$\epsilon(\sqrt R+L_s)/4$ for large $S$. Among the remaining tiles
some good block then has at least $c_\epsilon B/b$ tiles
with signed discrepancy above $\epsilon b/4$. Indeed the other
tiles contribute at most $\epsilon L_s/4$ and no tile contributes
more than $2C_0 b$. There are at most $L_s/B$ complete blocks.

### 2.2. Localizing the ends

In this block choose a selected vertex in each of the two
discarded end portions satisfying (3). This is possible by item 2,
since the doubled excluded neighborhoods have length $o(B)$
and even the smallest excluded radius is $H^{14}$.
Take a point outside the doubled neighborhoods in the middle
half of each end portion and use a vertex within $H^4$ of it.
The heights are bounded by $s^2\le S^4$ for large $S$.
By optimality of the restriction, §1 gives $E\le\sqrt S H^{140}$
on the intervening subpath. Write $g$ for its chord in the
block's own clock coordinates.

Take the two jumps supplied by the strips of a retained tile
with large discrepancy. For either jump of duration $D$, the
edge containing it has extra duration at most
$$
 4E/D^2\le 4S^{-3/2}H^{152}.
$$
Indeed the other jump cubes on this edge sum to at most the
cube of the extra duration. By the clock lower bound in §1.1
each endpoint is within local time
$\Delta=S^{-3/4}H^{85}$ of the jump (apply the bound on the
open interval up to the jump). Also every selected vertex in
the subpath differs in height from $g$ by at most
$\sqrt{E S H^{10}}\le S^{3/4}H^{75}$ by Cauchy–Schwarz.

Take the vertex **after** the left jump and the vertex **before**
the right jump. Both are in the tile and each jump is exterior
to the new subpath. Moving the ends from the tile boundaries
costs at most $2C_0(\delta b+H^2)$ in discrepancy, so choose
$\delta$ small enough that the new absolute discrepancy exceeds
$\epsilon b/8$. The reward is now exactly the optimal pinned
reward between these marks. Their local separation is in
$[b/2,b]$ and their clock separation is in $[S/H^6,S]$ by
§1.1 and the tile test.

Round $g$ to one of polynomially many deterministic affine
functions, with error at most one throughout the block. Its
span is at least $S/H^6$, its heights at the ends at most $S^4$,
and the block clock length is at most $SH^{10}$, so the net
in §1.2 suffices. Allow vertical error $W=S^{3/4}H^{80}$
from the rounded function for **all** the pairs. There are
at least $k=\lceil H\rceil$ distinct tiles with such pairs
for large $S$.

### 2.3. Counting the pairs

For one fixed affine function, work on a Brownian continuation.
Count all ordered pairs of Poisson marks in a specified tile
satisfying the preceding height, separation and pinned discrepancy
conditions. Require also a jump at least $S/H^6$ within local
distance $\Delta$ before the first mark and another within
$\Delta$ after the second, **both in the tile**. Drop all
requirements of selection or block goodness.

Apply the Poisson insertion formula, first conditioning on the
clock. Each height integral contributes $2W$. Indeed, for any
two inserted heights, translating the remaining interior marks
by the chord keeps their joint law and leaves the optimal reward
distributed as for pins at height zero. The resulting conditional
probability depends only on the clock increments between the
inserted local times. In particular the incoming clock offset
in the affine height test disappears. For each exterior jump
test the probability is at most
$$
 C\Delta H^3/\sqrt S .
$$
The two tests use disjoint increments independent of the interior.
For several distinct tiles the same calculation factors, including
when the tiles are adjacent. This step uses the common function
only after rounding and taking a union over deterministic choices.

For clarity, let $P(t)$ be the failure probability in (1) at
threshold $\epsilon\xi/8$. Write $p(l)$ for the probability of the
pinned discrepancy exceeding $\epsilon b/8$ in a Brownian clock
of local length $l$ with independent marks, including the restriction
$S/H^6\le\tau_l\le S$. Then
$$
 \int_0^\infty p(l)\,dl
   =\int_{S/H^6}^S P(t)\,\frac{dt}{\sqrt{2\pi t}}
   \le C\sqrt S H^6 H^{-400}.                                  \tag{6}
$$
For the identity change variables from $dl$ to $dL_t$ on Brownian
motion and disintegrate at that zero. The change uses diffuse local
time, so the two ends of a jump are immaterial. Equivalently
the joint measure of $l,t$ has density
$l(2\pi t^3)^{-1/2}\exp(-l^2/(2t))$. Conditional on $t$ after
integrating $l$, the past is the ordinary bridge by the one-time
occupation formula, as in MB §7.1. The independent Poisson marks
in local time give exactly MB's conditional mark law. The inequality
compares the two duration weights on the indicated range.
This averaging avoids asserting an ordinary bridge law at a
**fixed** local length.

Integrating the first local coordinate over the tile and the
separation by (6), the expected pair count is at most
$$
 (2W)^2(C\Delta H^3/\sqrt S)^2\, b\, C\sqrt S H^{6-400}
 \le C_\xi H^{336+6-400}.                                     \tag{7}
$$
The factors $S^{3/4}$ and $S^{-3/4}$ cancel. For a specified
set of $k$ tiles the expected product of the counts is bounded
by the $k$th power of (7). The union costs at most
$(C_\xi H^2)^k$ for the tile choices, and a single polynomial
in $S$ for all affine functions and block indices. Since
$k=\lceil H\rceil$, the resulting probability is negligible.
This event of existence on complete blocks is measurable on the
corresponding half, even though the original selection used
the entire bridge. Apply the density bound on each half and
add back the exceptional probabilities. This proves (5) and
the claimed criterion. $\square$

## 3. What remains

For two independent duration mixtures as in MB §7.4, write
$(X,L),(X',L')$ for the rewards and local times. A sufficient
condition without centers, on any one sequence, is
$$
 \Pr(|XL'-X'L|>\epsilon S)\le H^{-401}
$$
eventually for each fixed $\epsilon>0$. Indeed use the good
primed realization in MB §7.4 with a diagonal threshold decreasing
to zero. Its constant loss is absorbed by one power of $H$.
For example $\mathbb E|XL'-X'L|^2=O(S^{2-\eta})$ for **any**
$\eta>0$ now suffices by Markov. For the common count constant
one needs the criterion for $f(d)=\min(1,d/D)$ along fixed
cutoffs $D\downarrow0$, then [short tails](count-short-tail.md)
§4 applies. No independence between the optimizer and its clock
is available. A bound for the excursion sum alone would miss the
effect of joining several excursions into one edge.

A [direct bridge simulation](../sim/ratio_one/pinned.md) measures
this normalized second moment for $D=1$. Its finite-scale decline
motivates the test but leaves the rate open.

## 4. A variance test at deterministic local lengths

There is a second way to finish §2. It needs neither duration
conditioning nor control of the mean as a function of length.
Fix $D_0>0$ and $f(d)=\min(1,d/D_0)$. For deterministic local
length $l$, use the **unconditioned** Brownian inverse clock
on $[0,l]$ with Poisson marks and pin the endpoint heights at zero.
Write $Y_l$ for the reward and $N_l$ for the number of edges.
Here the clock duration $\tau_l$ is random.

**Sufficient condition.** Suppose there are $A\to\infty$ along
one sequence and measurable sets $Q_A\subset[A/2,A]$ of length
at least $c A$, for some fixed $c>0$, such that
$$
  \operatorname{Var}(Y_l/l)\le(\log A)^{-400}
                  \qquad(l\in Q_A).                           \tag{8}
$$
Then the two limits in MB §1 exist for $f$ and agree after the
stated factor $\kappa$. In particular any power saving in the
variance of $Y_l$ relative to $l^2$ suffices. The lengths in (8)
may have different means. We make no regularity assumption on
$Q_A$. This is an alternative to (1), still unproved.

### 4.1. Moving the pins a small distance in law

We use $\mathbb E N_l\le C l$ for $l\ge1$. The proof of
[micro locality](micro-locality.md) §1 applies to this terminal
condition. In its candidate sum use the tests between incoming
edges at interior marks, omitting the test against the last edge.
The fixed terminal height still permits the direct edge, so the
first kinetic term is at most $\tau_l^3/12$. The same logarithmic
bound by $C(1+l+\log(1+V)+\sum_r\log(1+D_r))$ follows with $V$
the sum of candidate weights of bounded expectation. This also
bounds $\mathbb E Y_l/l$ uniformly. All distributions here can
be realized measurably by clock scaling and finite Poisson boxes.

Put $S=A^2$ and retain $H,B,\Delta,W$ from §2. For $l\in Q_A$ and
$l-2\Delta\le l'\le l$, let $\gamma=l'/l$. Map local time,
clock time and height by factors $\gamma,\gamma^2,\gamma^4$.
The clock has the right law by stable scaling, and both cost
terms scale by $\gamma^6$. The image marks have intensity
$\gamma^{-5}$. Thin them independently with retention
$\gamma^5$ to obtain the required unit intensity. If all marks
of the old optimum survive, the scaled path is still optimal.
The probability of losing one is at most
$(1-\gamma^5)\mathbb E N_l=O(\Delta)$. On survival the reward
change is at most $(1-\gamma^2)N_l$. The normalized rewards
therefore differ by at most $[(1-\gamma^2)+(1-\gamma)]N_l/l'$
on survival. This upper bound has unconditional expectation
$O(\Delta/l')$. Hence with $m(l)=\mathbb E Y_l/l$,
for any fixed $\eta>0$,
$$
 \sup_{l\in Q_A,\ l-2\Delta\le l'\le l}
 \Pr(|Y_{l'}/l'-m(l)|>\eta)
 \le C_\eta((\log A)^{-400}+\Delta) .                         \tag{9}
$$
Use (8), Markov and boundedness of $m$. The coupling refers only
to two marginal laws. It puts no condition on the optimizer
in the original long bridge.

### 4.2. Choosing useful excursion pairs

Under uniform probability on $Q_A$, pass to a subsequence on which
$m(l)$ converges in distribution. Take any point $a$ of the support
of the limit. For every fixed small $\epsilon>0$, the subset with
$|m(l)-a|<\epsilon/64$ then has length at least $c_\epsilon A$
eventually. Use this single $a$ as the center of (5) at all scales.

Use the proof of §2.1 with $b$ between $A/2$ and $2A$. Omit the
upper duration test on tiles. The height bound and affine net
only need the block duration bound and a lower bound for the
chord span. We will use (9) instead of the integral over durations.
Fix $\theta$ as in §2.1 and then a small $u>0$. Partition $[A/2,A]$
into equal cells of length $v A$ with $u/2\le v\le u$.
In one cell $[x,x+v A]$ the above subset has length at least
$c'_\epsilon v A$. Denote its intersection with this cell by $Q$.
Take
$$
 b=x+4vA .
$$
These deterministic choices may depend on $A$ and $\epsilon$.
For each tile ask for two jumps of size at least $S/H^6$, at
local distances $r_1,r_2\in[v A,3v A]$ from its left and right
ends respectively, such that
$$
                        b-r_1-r_2\in Q.                       \tag{10}
$$
The strips are disjoint for small $u$. The sum of two independent
uniform distances has density at least $1/(4vA)$ throughout
$[3vA,4vA]$, so a random pair succeeds with probability bounded
below. The Poisson numbers in each strip have mean of order
$vH^3$. Except with probability $\exp(-c_u H^3)$ both have
at least $c_u H^3$ jumps. Conditional on the counts, pair off
independent uniform locations in random order. Thus failure
of existence in any tile has probability $o(1)$ per block.
Use this test in place of the strip condition in §2.1.

As before a deviation in (5) gives many retained tiles with
signed discrepancy above $\epsilon b/4$ in a single good block.
Use the two jumps from (10). By §2.2 the selected pins on their
inner sides have local separation $l'$ within $[l-2\Delta,l]$
where $l=b-r_1-r_2$. They are within the same height tolerance
of the rounded block chord. Taking $u$ small enough makes the
two discarded margins cost less than $\epsilon b/8$ by item 3
of §2.1. Thus the pinned reward differs from $a l'$ by more than
$\epsilon b/8$. The chord of the block restriction spans at least
$S/H^6$ by the clock lower bound, since it includes this pair.

### 4.3. Integrating in the other order

In the pair count in §2.3 count also the two exterior jumps,
retaining (10). Apply Poisson insertion for the jumps, then
insert one mark within $\Delta$ on the inner side of each.
For fixed locations the interior clock still has its unconditioned
law on length $l'$. The prescribed jumps are outside. After height
integration the probability of the pinned discrepancy is bounded
by (9) with $\eta=\epsilon/16$, since $l'\le b$ and $l\in Q$.
This is where it matters that (10) constrains the distance between
**jumps**, while (9) extends the estimate to the actual distance
between the two **marks**. No density assertion about a random
optimizer on $Q$ is needed.

The expected count per tile is bounded by
$$
 (C b H^3/\sqrt S)^2(2W\Delta)^2
      C_\epsilon((\log A)^{-400}+\Delta)
      =O_\epsilon(H^{336-400}).
$$
The product argument of §2.3 is unchanged since tiles are disjoint.
This proves (5) with $a_R=a$ and hence the claim by MB. $\square$

In fact (8) forces the distribution of the means on these sets
to converge to a point mass. Every support point of any subsequential
limit gives the same limiting return integral by MB. The remaining
question in this formulation is a variance bound for one optimizer
at a deterministic local length.
