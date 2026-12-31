# Perfect CIC for likelihood at very small widths

**Paper.** The [least-squares threshold](count-optimism.md#8-the-threshold-for-perfect-cic)
$n^2w\to\infty$ does **not** carry over to likelihood.
For iid data from $f(x)=1/2+x$ on $[0,1]$ take $w=\exp(-n^2)$.
At every feasible count use any measurable real-cut empirical-height
fit within one unit of the supremum of the total raw log likelihood.
Mix with uniform mass $1/n$ for scoring, both on training and test
data. Let $L_k$ be ordinary forward KL and add the exact expected
optimism in negative log likelihood to choose $\hat k$. Then
$$
 E L_{\hat k}\sim E\min_k L_k\sim\min_k E L_k
 \sim \frac12\left(\int_0^1\left(\frac{f'^2}{12 f}\right)^{1/3}\right)
       \left(\frac{2\log n}{3n}\right)^{2/3}.
$$
Thus perfect CIC matches hindsight even though $n^2w\to0$.
The [extension to polynomial widths](#polynomial-widths-and-smaller)
rules out any positive lower width scale as a necessary condition.
At $w=1/n^2$ itself we can [control the corrected scores](#the-corrected-scores-at-the-pair-scale)
without yet identifying the same-sample loss.
All widths between $n^{-K}$ and $n^{-2}$ are open for the loss on
the same sample, as is $w=1/n$. Here $K$ is large and not computed.
For observation cuts at $w=1/n$ and the same linear density, the
[irregular RMG rule with coefficient one](#removing-the-count-cap)
attains forward KL hindsight over all feasible counts
(Computer-assisted, AI-refereed).
Its penalty [exceeds perfect optimism to first order](#rmg-and-perfect-optimism)
at the critical count (Paper, unrefereed).
A [smaller price with a linear pilot](#a-pilot-correction-with-a-smaller-rmg-penalty)
matches mean optimism in relative error (**Lean**) and
[attains hindsight](#trading-cuts-for-a-long-gap) (**Lean**).
The [random correction itself](#consistency-of-the-random-correction)
is uniformly relatively consistent on compact critical count windows
(**Paper**, AI-refereed). The [finite-sample pilot comparison](#a-finite-sample-comparison-in-lean)
is proved in Lean. The [pilot alone attains hindsight](#a-lower-bound-for-hindsight)
with an end-to-end Lean proof.
The first conclusions are for $f=1/2+x$ only.

An AI agent refereed the original sections at commit 08538e8f and found one estimate
to repair ([report](../reviews/growing-count-cic-referee.md)). The repair is in the text. No human has read this.
The [scan bounds](#scan-bounds) are the least detailed step.

Notation is from [Three problems](count-optimism.md#1-three-problems-with-different-targets).
Mentions of a section by number refer to [count-optimism.md](count-optimism.md).

The idea is to separate the gain from isolating observations
from the gain from choosing the gaps between them. Empty gaps
can have much larger forward loss than training gain. The
[replacement argument](#trading-a-high-gap-for-an-empty-one)
uses this to localise hindsight. For perfect CIC we also have
to [control empty gaps after selection](#empty-gaps-after-selection).

## Removing the singleton reward

**Paper.** A very narrow likelihood fit reduces to choosing a subset
of the observations as cuts. The leading reward for isolating them
is deterministic given the count, so it disappears from the
[centred criterion](count-optimism.md#why-expected-optimism-is-enough). The remaining
fit still searches the spacings.

Use $f(x)=1/2+x$, $w=\exp(-n^2)$, all feasible counts and the real
cuts of section 1. Fit empirical heights within one unit of the
supremum of the **total raw log likelihood** at each count. As in
section 2, mix with uniform mass $1/n$ for scoring on both training
and test data. Put
$$
 L=\log n,\quad x=\tfrac23 L,\quad d=(n/x)^{1/3},\quad T=dx,
 \quad D_k=n\,\mathrm{KL}(f\Vert\tilde g_k),\quad
 V_k=\sum_i\log(\tilde g_k(X_i)/f(X_i)),
$$
where $\tilde g_k=(1-1/n)\hat g_k+1/n$. The perfect criterion to
minimise in total units, after centring at truth, is
$E D_k-(V_k-E V_k)$. Without mixing, every $k\ge2$ has infinite
mean forward KL. With positive probability all observations are
in $[0,w/2]$, forcing empty bins. The one-bin fit would win
automatically.

For $k\le2n+1$ put $j=\lfloor(k-1)/2\rfloor$. A path marks $j$
distinct observations. Between consecutive marks, also using 0 and 1
as endpoints, form a gap $I$ of length $l$, with $r$ observations
**strictly inside** it. Write $y=nP(I)$ and put
$$
 A(r,y)=r\log(r/y)-r+y,\qquad
 B_I=n\int_I f\log(f/f_I),\qquad f_I=P(I)/l .
$$
Use the continuous convention at zero counts. Write $B=\sum B_I$.
Let $F_j$ be the largest path reward
$$
 F=\sum_I r\log(r/(nl))-\sum_i\log f(X_i)
   =\sum_I A(r,y)-B-X-j-\sum_{\rm marks}\log f(X_i),
 \qquad X=\sum_I\int_{I^\circ}\log(f/f_I)\,d(N-nP).
 \tag{18}
$$
Here $N$ is counting measure. For the empty gaps define
$M=\sum_{r=0}y$. All constants below can depend on a fixed $c>0$.

Except on events of probability $O(n^{-10})$, simultaneously for
$c d\le j\le n$,
$$
 V_k=j\log(1/(nw))+F_j+O(L).
 \tag{19}
$$
For each fit we can use a path within $O(L)$ of $F_j$, with
$$
 D_k=B+j+\sum_I A(y,(1-1/n)r+l)+O(L^2).
 \tag{20}
$$
The $j$ in (20) counts spikes. In the sum the empty gaps contribute
$(L+O(1))M$. Nonempty gaps contribute at most $C L\log L$ each,
and at most $C A(r,y)+O((r+y)/n^2)$ when $y\ge L^4$.
For every $k\ge2n+1$ the loss is $nL+O(n)$ and
$V_k=n\log(1/(nw))+O(n)$. All exceptional probability exponents
in this reduction can be made arbitrarily large.

**Proof.** Use the uniform interval count event of
[section 7](count-optimism.md#concentration-over-every-feasible-count), minimum sample
spacing including the ends above $n^{-b}$ for a sufficiently large
fixed $b$, and maximum spacing $O(L/n)$. The spacing bounds follow
by a union bound over pairs and a grid of intervals. For $y\gg L$
the count bound gives $A\le CL$ by Taylor expansion. Deficits for
$y=O(L)$ satisfy the same bound. For surpluses, given a left sample
endpoint in probability coordinates the expected number of further
observations in length $u/n$ is at most $u$. The probability of at least $r$
there is at most $\exp[-A(r,u)]$ for $u<r$ by Chernoff. Sum at the
lower root $A(r,u)=C L$ over $r$ and starting labels, including 0.
This also bounds surpluses for arbitrary intervals whose left
endpoint is a mark and whose right endpoint is free. The reverse
orientation works at a right mark. The reverse deviance bounds in
(20) follow by Taylor expansion near equality, and by
$A(y,r)\le C(1+\log^+(y/r))A(r,y)$ away from it. Mixing changes
the second argument by $O((r+y)/n)$.

Call an occupied bin of length below $n^{-2b}$ a spike. It can
contain just one observation, cannot touch another spike or an end
of the support, and hence there are at most $j$ of them. Every
other observation earns at most $2bL$. Any $j$ marked observations
can be isolated in width $w$, with at most one extra cut needed
in the gaps. The remaining observations earn at least $-L$ each.
Losing one spike would cost order $n^2$, so all $j$ are present.
Collapse them to marks. Changes of length at occupied neighbouring
gaps cost $o(1)$ in total, since each such gap extends at least
$n^{-b}-2n^{-2b}$ from a spike to another observation. Empty gaps
can be treated directly by integration. Conversely expanding marks
to width $w$ attains the path reward up to $o(1)$ in addition to the
spike reward. For fixed cuts the total change of training score on
mixing lies between $n\log(1-1/n)$ and zero by empirical optimality.

For odd $k$ this proves (19). For the loss, relative entropy splits
exactly into within-bin bias and the sum of $A(y,(1-1/n)r+l)$ for
the actual bins, since both mass vectors sum to $n$. At the spikes
this latter sum contributes $j+O(1)$, even allowing $|\log w|=n^2$.
The remaining replacement errors are $o(1)$.

For even $k$ one gap can have an extra free cut. If the gap contains
observations, move the cut to the nearest observation and mark it.
The change costs $O(L)$ in reward and $O(L^2)$ in loss. Indeed
the movement is $O(L/n)$, at most one count changes on either side,
and a piece of mass $y\gg L$ has $r\asymp y$. For smaller pieces
use the preceding deviance bounds and $y=O(L)$, including when the
piece becomes empty. If the gap was empty simply erase the cut.
To return from $j+1$ marks to $j$, unmark an observation between
two gaps of combined length at most $2/j$. On this union $B_I=O(n/j^3)$
and the centred log term is $O(L)$ by integration by parts and the
interval bound. Thus the same error allowances apply. In the reverse
direction a redundant cut in a sufficiently wide bin cannot decrease
the raw likelihood. This proves (19)–(20).

Up to $k=1/(2w)$ refine the $n$-spike trial to any larger feasible
count in this range, since some width is at least $2w$ before each
split. Above this range equal widths are at most $2w$. Hence at most
$O(n)$ total log reward is lost against the singleton upper bound
in either case. Even one observation in a nonspike would cost more.
Off the good event use $0\le D_k\le CnL$ and $|V_k|\le C n^3$ for
**all** counts without any union bound over the exponentially long list.

## The remaining training problem

**Paper.** Continue with (18). Use $h=1/d$ and put
$$
 a=f'^2/(24f),\quad b=(\int a^{1/3})^3,\quad
 u_0=(2b)^{1/3},\quad G(u)=b/u^2,\quad g_0=G(u_0)=u_0/2 .
$$
On compact positive ranges of $z=j/d$ the path reward in $T$ units
converges uniformly to
$$
 v(z)=\max_{0<u\le z}\{-G(u)+\min(z-u,z/2)\},
 \qquad u(z)=\min(z,\max(u_0,z/2)).
 \tag{21}
$$
The second expression is the unique maximiser. For paths within
$O(L)$ of optimality the number of long gaps divided by $d$ tends
uniformly to $u(z)$ and $B/T$ to $G(u(z))$. All three errors are
$O(L^{-1/10})$ except on events of probability $O(n^{-10})$. In
particular the best approximation term alone stops improving at
$u_0$ for a while. One cannot deduce the forward loss curve by
adding the training gain to this term. An empty gap gains $y$ and
costs about $Ly$.

### Scan bounds

Here and in the proof below a bound with high probability can have
failure probability $O(n^{-A_0})$ for any fixed $A_0$, changing
constants. We give details of the precision used. Work in coordinates
$nP([0,t])$, on $[0,n]$, first with a rate-one Poisson process, then
condition on $n$ points at cost $O(\sqrt n)$ in failure probability.
Gap lengths in these coordinates are $y$. For long gaps use the
definition $y\ge n h/L^6$.

* Uniformly over paths, disjoint groups consisting of one gap or two
  consecutive gaps have total excess of their $A$ sums above
  $x+C\log L$ per group at most $d/L^{100}$. For long single gaps
  the same holds above $C\log L$. For groups of up to three touching
  gaps of lengths at most $L^4$ the first bound still holds.
* For lengths up to $n^{.025}$ the triple bound holds with threshold
  $1.05x$ and at most $O(d n^{-.005})$ exceptions. For the first
  pair bound at threshold $.995x$, on an interval of length
  $\asymp n^{.09} n h$, allow $O(n^{.09+.005})$ exceptions.
  Fixed artificial endpoints of such intervals can just be charged
  $O(L)$ each.
* $|X|\le C(n^{1/3}+\sqrt{B n^{1/3}})$ simultaneously. Apply
  [the cell proof of (8)](fit-then-count.md#uniform-control-of-the-cross-term)
  to $\log f$, whose squared deviations from $\log f_I$ are
  controlled by the KL bias. Omitting the marks at the ends in
  integration by parts is allowed by taking one-sided limits.
  The local oscillation sum there is bounded with high probability
  by truncating at $C L$ on the squared scale and applying Bernstein
  on independent Poisson cells. The same argument on one of the
  preceding large intervals gives the local bound with $n^{1/3}$
  replaced by $O(n^{.09} L^{1/3})$.

Here is a verification of the scans. For small gaps of length at most
$L^{12}$ anchor at a point and use successive exponential spacings in
either direction. For fixed $r$ the length has law $\Gamma(r+1,1)$.
On the event of the interval bounds only polynomially many choices
in $L$ of $r$ are needed. Its density is
$e^{-A(r,y)}r^r e^{-r}/r!\le e^{-A(r,y)}$, also for $r=0$.
For touching gaps multiply the densities. Charge the two end
groups separately at $O(L)$ each. For larger lengths group by
dyadic size $Y$, specifying endpoints on grids of step $Y/L^6$. A shared
endpoint uses the finer scale. Rounding changes $A$ by $O(1)$
on the interval event, by the centred count bound on the end cells
and Taylor expansion. At fixed endpoints the Poisson Chernoff bounds
give $2e^{-s}$ at level $s$, and independence gives the product for
the two rounded intervals. Sum over integer levels up to $C L$.
For a mixed pair anchor at the shared observation, use the exact
small gap on one side and a rounded length on the other. These sides
are independent under the Poisson law with that point inserted.

Thus on a region of length $R$ the expected number of witnesses at
level $s$, restricted to the indicated bounds, is at most
$C(R+1)L^C e^{-s}$. For a single long gap replace $R$ by
$R/(n h/L^6)$. For three gaps of length at most $n^{.025}$ insert
the two internal points and integrate their separation up to
$n^{.025}$. Pay this extra factor for their locations. Use a fixed
Poisson count inside and the two independent outside scans.

To upgrade the probability, disjoint groups can be
thinned to every other group to avoid shared outer points. For
rounded witnesses retain the full rounding cells at each end. Of
groups with the same dyadic sizes and type a bounded fraction have
disjoint enlarged supports, by taking every fourth one. Small gaps
with specified labels need only the actual interval, with endpoints
inserted. On disjoint supports the integral for $m$ unordered
witnesses is bounded by the $m$th power of the single integral
divided by $m!$. This follows by the Poisson insertion formula for
the specified points and independent increments on the remaining
intervals. For mixed groups fix the size classes including the
small widths (put widths below one in one class) and use the exact
support on the small side. The losses of polynomial factors in $L$
are absorbed by the thresholds. Taking $m$ larger than the mean
bound by a power of $L$ gives the asserted failure probabilities,
since $1.05x-x>.033 L$. The same counting with a deterministic
grid for one large interval at either side of a point uses only
$L^C$ choices per anchor.

### Optimising the training reward

The bias on length $l$ in physical coordinates is
$a(t)n l^3(1+O(l))$ at either endpoint $t$. With $j\asymp d$, the
scan and cross bounds imply $B=O(T)$ by comparison with equal
lengths rounded to sample points. Thus $\max l=O((T/n)^{1/3})$.
Short gaps cover length $O(L^{-6})$. Jensen on the integrals of
$a^{1/3}$ over the long gaps gives $B/T\ge G(u)-O(L^{-5})$ for
$u$ their count divided by $d$ (first use the multiplicative form
to keep $u$ away from zero). Pair off consecutive short gaps in
each run. There are at most as many odd runs as long gaps plus one.
The scan gives the minimum in (21), with total error
$O(T\log L/L)$. The cross bound costs $O(T L^{-1/3})$.

Conversely use equal increments of $\int a^{1/3}$ for the long
gaps. At a prescribed boundary use either a nearby point or two
consecutive points enclosing a spacing of length $x-O(\log L)$.
Every window of length $n h/L^{10}$ has such a spacing with high
probability. Test disjoint intervals of length $x-C\log L+2$
with one point in each end unit and none inside, using a grid of
windows and $C$ sufficiently large. This attains the optimum with
the indicated rounding errors, since $u(z)\ge z/2$ and an extra
end cut costs $O(L)$. Strict convexity of $G$ on compact ranges
bounds the error in $u$ by $O(L^{-1/6})$ and then gives the
asserted bias bound.

### An upper trial without expensive gaps

**Paper.** At $j/d\to z$ with $0<z<u_0$ the loss in (20) divided
by $T$ converges in mean to $G(z)$. We need a stronger bound on
empty gaps than the vanishing fraction given by (21).

On the good event the long gaps have asymptotically equal
$a^{1/3}$ integrals in mean square in units of $1/d$, by the
Jensen deficit just proved (use $t^3-3t+2=(t-1)^2(t+2)$).
Consequently for every fixed $m$ there are order $d$ disjoint
runs of $m$ consecutive such gaps with each integral arbitrarily
close to the target in these units. Replacing $m$ by $m+1$ equal
increments there earns at least $(1+\epsilon)x$ per extra mark
in all but $o(d)$ of these runs, for some $\epsilon>0$. Indeed
the limiting bias saving in units of $x$ is
$G(z)m[1-(m/(m+1))^2]/z$, tending to $2b/z^3>1$. Round to nearby
points. Old long noise totals $o(T)$, new noise is nonnegative,
and the cross terms summed in absolute value are $o(T)$ by the same cell bound.
The runs can be changed independently.

There are at most $O(d n^{-\eta})$ empty gaps for some $\eta>0$.
To check this, consider an empty gap away from the ends. If a
neighbour has $y>n^\alpha$ merge the empty gap into it, releasing
one mark and losing at most its own $A+o(L)$. Here $\alpha>0$ is
arbitrarily small and fixed. The neighbour has $r/y=1+o(1)$ and
$f$ varies by $o(1)$ on it. Otherwise merge the three gaps into
one, releasing two marks. All such triples have summed $A$ at
most $1.1x$ with the stated number of exceptions by the scan above,
taking $\alpha<.02$. The new noise is nonnegative and bias and
cross changes are $o(1)$. A single empty gap exceeds
$(1+\epsilon/2)x$ only $O(d n^{-\eta})$ times, by the single scan
at this higher threshold. Use a disjoint subcollection of at least
a fixed fraction of the remaining changes. There are $o(d)$ such
gaps by (21), so there are enough spare runs to spend the released
marks. The $O(L)$ tolerance allows only $O(1)$ profitable changes.

Finally the nonempty short gaps number $O(d L^{-1/10})$ and each
costs $O(L\log L)$, while the long gaps cost $o(T)$ by the scan
and (20). Thus (20) gives the claimed upper trial, also in mean
by the crude bound on bad samples.

## Comparing all counts with priced paths

**Paper.** We need concentration of the remaining training reward
and a way to compare short gaps in the fit with empty spacings.

### Concentration of the reduced reward

With high probability, simultaneously for $cd\le j\le n$,
$$
 |V_k-E V_k|\le n^{.02}\sqrt j.
 \tag{22}
$$
Here is a moment proof for $F_j$. On the good events above
$B\le C j L$ for its optimiser. Indeed $\sum A\le C jL$.
For a trial put marks near equal divisions with $\lceil cd\rceil$
parts and add arbitrary marks up to $j$. Refining and removing
the newly marked observation costs at most $C L$ per mark by
the minimum spacing bound. Apply (18).

Replace observation $i$ by an independent point. If both samples
are good, the positive decrease of $F_j$ is at most $C L$.
Deleting an unmarked point removes it from its gap. If deleting
a mark, mark the next unmarked observation on one side, passing
over a run of marks if necessary. The intervening gaps are empty.
Only the ends of the run can change nonzero terms, with endpoint
moves of $O(L/n)$ there. If all observations were marked, mark
the replacement. Use the change bound in (19), including insertion
into any gap. For unmarked deletion the decrease is at most
$$
 C\{q(I_i)+q(I_{\rm new})\},\qquad
 q(I)=\begin{cases}
 L& y\le C_0 L,\\
 l+\sqrt{L/y}& y>C_0 L .
 \end{cases}
$$
Use the old path for both gaps. Differentiate $r\log(r/(nl))$
in the count and subtract $\log f$ at the observation. The constant
one cancels, and the count bound applies for $C_0$ large. Thus
the sum of conditional squared positive decreases on good pairs
is $O(jL^3)$ since $\sum(r+y)q(I)^2\le C(j L^3+B)$.

Clip $F_j$ at $\pm n^4$. Outside the good events use this bound
with failure exponent as large as needed. Clipping is harmless in
mean by the minimum spacing tail. Write $Z$ for the centred clipped
variable and $Z_i$ for its resampled version. Apply Efron–Stein to
$|Z|^p$, $p$ a power of two. By exchangeability take only $Z>Z_i$
in each pair. The squared difference of powers is at most
$C_p(Z-Z_i)^2(|Z|^{2p-2}+|Z-Z_i|^{2p-2})$. Consequently
$$
 E|Z|^{2p}\le(E|Z|^p)^2+
 C_p j L^3(E|Z|^{2p-2}+L^{2p-2})+o(1).
$$
Starting with Efron–Stein on $Z$, induction and Hölder give
$\|Z\|_{2p}\le C_p\sqrt j L^2$. Take $p$ large and apply (19)
and a union bound. This gives (22).

For $j<cd$ include the possible extra free cut. The optimal
deterministic bias $B^*$ with that many gap pieces is of order
$n/(j+1)^2$ by Jensen and equal lengths. Outside the deterministic
spike reward the training value is
$$
 -B^*+O((j+1)L+n^{1/3}+\sqrt{B^* n^{1/3}}).
$$
Use (18) with the extra piece if present and maximise the upper
bound over $B\ge B^*$. For a trial round the bias-minimising cuts
to observations, dropping repetitions. Moving a cut by $O(L/n)$
costs $O(L)$ in bias by testing the old population heights.
Refine to the required count, leaving one cut free when appropriate.
The estimate holds also in mean. The loss is at least a fixed
multiple of $n/(j+1)^2$ by projection. Thus for $c$ sufficiently
small both selectors exclude this range by the upper trial.
For $j>dL^2$ use $D_k\ge j-O(L^2)$, (22) and the bounds past
$2n+1$. Henceforth take $cd\le j\le d L^2$.

### A deterministic price for each count

Use independent Poisson blocks in probability coordinates of
equal length $R\asymp n^{.09} n h$. Within each take paths as
in (18) with the block ends as fixed endpoints. **Use the
deviance expression on the right of (18)** for the block reward.
If the block contains $N$ points and $m$ marks, this means
$$
 F^{\rm block}=\sum_I r\log(r/(nl))-\sum_{i\text{ in block}}\log f(X_i)+R-N .
$$
Indeed $\sum_I(y-r)=R-N+m$. The offset has mean zero, cancels
in the sum upon conditioning on $n$ points, and is the same
for every choice of marks. It is essential in bounding fluctuations of the
unconditioned block values. It stays fixed when varying spacings
at fixed $N$. In the block calculations write $F$ for this reward
and $W(p)$ for the sum of the block maxima of $F-pm$.
Expectations of block quantities are **Poisson expectations**.
Put $t=n^{-.072}$. For each indicated $j$ there is a deterministic $p=p_j$ satisfying
$$
 .499x\le p\le C_c x,\qquad
 |F_j-E W(p)-pj|\le d n^{-.08}
 \tag{23}
$$
with high probability. Cutting a near-optimal path into blocks
gives a competing family with total priced shortfall at most
$O(d n^{-.08})$. When $j/d\to u_0$, $p_j/x\to1$.

All the local bounds below allow additional rewards bounded by
$2t$ per gap. At the lowest price pair successive gaps and use
the local $.995x$ scan. For a trial use $O(n^{.09})$ roughly equal
lengths. The cross bound absorbs half the bias and the coefficient
left against $m$ is at least $.001x$ for large $n$. Thus uniformly
at the stated prices the maximisers have
$$
 m\le C n^{.095},\qquad |\max(F-pm)|\le C_c n^{.095} L .
$$
Every optimal gap has physical length $O_c(h)$. Splitting a longer
one near its middle wins at least
$c_1 n l^3-C(\sqrt{n l^3 L}+L)$ by strict slope, integration by
parts and the count bound. These estimates have arbitrarily large
polynomial probability exponents. Block values and counts have
polynomial bounds in every fixed moment by Poisson tails and the
minimum spacing bound. Thus truncation costs negligible expectation.
Independence and Hoeffding give errors $o(d n^{-.08}/L^2)$ with
high probability for sums of block values or chosen counts.
Indeed there are $O(d n^{-.09})$ blocks. These bounds survive
conditioning on $n$ for any polynomial list of deterministic prices.

Minimise $E W(p)+pj$ over this price range. The minimiser is
interior. At the lower price a trial with $d L^4$ marks, alternating
long gaps with empty spacings as in (21), earns at least
$.0005x d L^4$ after pricing. The same boundary windows still fit.
At most $2dL^2$ marks could earn only $O(dL^3)$, so even the
smallest optimal count has larger mean than $j$. At the upper
price compare to $cd/2$ marks spread evenly. The single-gap
bound $A\le C L$, cross bound and trial bias $O_c(T)$ force even
the largest optimal count below $cd$ in mean for $C_c$ large.
Left and right derivatives of the expected maximum are negatives
of expected largest and smallest counts, by domination by the
point count. Randomise independently between these choices in
each block so the sum has mean $j$.

Inserting a fixed boundary only improves ordinary gap likelihood.
Conversely move each artificial boundary to an adjacent unmarked
observation and mark it, at cost $O(L)$ per boundary as in (19).
If the two adjacent pieces are empty erase the boundary. Adjust
the resulting count by adding marks or deleting cheap marks as
in (19) at $O_c(L)$ per change. This proves (23), since
$d n^{-.09}L=o(d n^{-.08})$, and the assertion about shortfall.
Apply (23) and $F_i\le W(p_j)+p_j i$ at neighbouring macroscopic
counts $i$. Two secants of (21) give the last assertion since
$v'(u_0)=1$.

### Trading a high gap for an empty one

In a family of block paths let $H$ count gaps with $y\le L^4$
and $A\ge .994x$. Let $H_1$ count those containing an elementary
spacing (between successive observations) of length at least
$.995x$. Let $Q$ count empty gaps with $y\ge .994x$.
For **optimal priced** paths at any price in (23), including
deterministic extra gap rewards bounded by $2t$, we claim
$$
 E H\le C L^{.9} E Q+O(d n^{-.001}),\qquad
 E H_1\le C E Q+O(d n^{-.001}).
 \tag{24}
$$
These estimates use the expectation over unconditioned blocks.
The distinction between $L^{.9}$ and $L$ matters for the first one.

Use three grids of cells of length $U=L^{24}$ with shifts
$0,U/3,2U/3$. The midpoint of each counted gap lies within $U/6$
of some cell centre. Since $U/6+L^4/2<U/4$ eventually, the entire
gap lies in that cell's middle half. Ignore cells within $3n^{.025}$
of block ends, including incomplete cells. Even counting all
points there costs $O(d n^{-.09}(n^{.025}+U))$ in expectation,
including a constant per block for gaps at the fixed endpoints.
Condition on the exterior and the
cell count, which may be restricted to $U\pm\sqrt U L$ by
Poisson tails. On a subwindow of length $O(L^6)$, for counts
$O(L^6)$, the conditional law has density ratio $1+o(1)$ against
the rate-one Poisson law, uniformly. Divide the probabilities
for the remaining count outside the subwindow and for the full
cell count, using Stirling. Larger counts are negligible. The
same comparison holds after prescribing up to two internal points
by the factorial density formula.

For integer $s$ from $\lfloor .994x\rfloor$ to $\lceil1.01x\rceil$,
the conditional probability of a gap in the middle half with
$y\le L^4$ and $s\le A<s+1$ is at most
$$
 C U e^{-s} L^{.9},
 \quad\text{or}\quad C U e^{-s}
 \text{ if the large elementary spacing is required}.       \tag{25}
$$
Cover the middle by overlapping windows of length $4L^4$ and
use the preceding Poisson comparison there. For $r\le L^{1.35}$
integrate the gamma density from the scan proof, now keeping
the factor $C/\sqrt{r+1}$. In the indicated band
$|dy/dA|\le C(1+\sqrt{r/L})$ on either branch, by the formula
$1/|1-r/y|$. Summation costs $O(L^{.85})$. For larger $r$,
$y\asymp r$. For dyadic $Y\le y<2Y$ use endpoint cells of length
$Y/L$. There are $O(U L^2/Y)$ boxes. The probability per box
is at most $C e^{-s}$. Indeed for either tail take the exponential
tilt $\lambda=\log(r_0/y_0)$ at level $A(r_0,y_0)=s$ for the
representative length. Then $|\lambda|=O(\sqrt{L/Y})$ and
$\lambda r-y(e^\lambda-1)\ge s-O(1)$ on that tail anywhere in
the box. The loss in the exponent is $O(Y(\sqrt{L/Y}/L)^2)$
by Taylor expansion of the optimal tilt. The exponential likelihood
ratio on the fixed core has expectation one. On each end strip
its running supremum has bounded expectation by the $L^2$ martingale
inequality since $(Y/L)(e^\lambda-1)^2=O(1)$. Multiply by independence.
This costs $O(L^{.65})$ after dyadic summation. For the second
bound in (25) use the gamma calculation for *all* $r\le C L^4$.
Conditional on $y$, the $r+1$ spacings are uniform on the simplex.
The additional factor is at most $(r+1)\exp(-.995x r/y)$,
summable with the preceding bounds since $y\le C(r+L)$.

We give the local replacement details to justify using (25) after
optimisation. Discard high gaps above $1.01x$, or with another
disjoint gap of $A>.15x$ within distance $2n^{.025}$ and length
at most $n^{.025}$. For this exclusion allow the cell edges as
additional fixed endpoints. The discarded expectation is
$O(d n^{-.001})$. Indeed use the insertion estimate for the high
gap and the independent scans on either side. The latter cost
at most $n^{.025} L^C e^{-.15x}$ per side, including scans anchored
at the high gap. Fixed cell edges within a gap are not used in
this exclusion. The same estimates allow us to suppose there is
only one high gap **of the winning path** in the cell. Throughout
we can discard failures of the global interval and spacing bounds with arbitrarily large
polynomial exponents. When conditioning on the exterior we need
only those bounds on exterior intervals, allowing the cell edges.
They extend across the cell on the good interior events below by
splitting at its ends.

In an optimiser using a retained high gap both neighbouring gaps
have lengths at least $n^{.012}$. For a shorter neighbour look
one gap further out. If this next gap has length at most
$n^{.025}$, merge the two. They lose at most $.30x+O(1)$ while
saving $p$. If longer, absorb the shorter neighbour into it,
losing at most $.15x+O(1)$. Indeed moving a long end over mass
$u\le n^{.012}$ changes its deviance by
$O((u+L)\sqrt{L/n^{.025}}+(u+L)^2/n^{.025})=o(1)$.
The change in $B+X$ is $o(1)$. Indeed this sum on
a gap is $\sum_{i\text{ inside}}\log(f(X_i)/f_I)$. At physical
length $l$, the $O(u+L)$ points entering or leaving cost
$O((u+L)(l+u/n))$ and the change of $\log f_I$ on the retained
points costs $O((nl+L)u/n)$. Both vanish even for $l$ as large
as the physical block length. The same estimates apply to
moving an end by $O(U)$ if the neighbouring mass is at least
$n^{.005}/2$, with that lower bound replacing $n^{.025}$ in
the deviance estimate. These comparisons concern the residual score,
including a bounded change in the mark term. A move need not
include any new marks inside the absorbed interval.

Now keep the exterior and count fixed. With conditional probability
at least $c U e^{-s}$ we can plant an empty spacing in the middle
half with length $e\in[s+10,s+11]$ and the following properties.

1. Gaps of length at most $n^{.025}$ near the cell disjoint from
   this spacing have $A\le .20x$.
2. Every other gap containing the planted spacing with both ends
   within $2n^{.005}$ of the cell has $A\le e-2$.

To verify this, integrate over the two end points with no point
between. Their mean number is comparable to $U e^{-s}$ and
the second factorial moment is $O((U^2+U)e^{-2s})$ by insertion,
including a shared endpoint. Given these endpoints and the void,
the remaining points are uniform off the void in the cell.
For this argument restrict the cell count further to
$U\pm .14\sqrt{U L}$. The previous uniform conditional bound (25)
and the Poisson tail $2\exp[-(.0098+o(1))L]$ discard only
$O(d n^{-.001})$ expected high cells (even multiplying by a
polynomial in $L$ for multiplicity). For internal disjoint scans
up to length $L^5$ use the small-window comparison, giving
$A\le C\log L$ simultaneously with probability tending to one.
For longer intervals the conditional mean shift is at most
$(.14+o(1))y\sqrt{L/U}$. Conditional binomial Bernstein on a
unit grid in the cell gives a further $O(\sqrt{y\log L})$
uniformly, including rounding. Thus $A\le .03x$ for all
internal disjoint intervals. Joining to the retained exterior
at a cell edge costs at most $.15x$ more by subadditivity.
Only intervals with sample endpoints excluded, or fixed cell
edges, are needed.

For the second property, an enlargement by $r\ge1$ observations
has extra length $u$ distributed locally as a sum of $r$ exponential
spacings, with $r+1$ choices of the two sides. Use
$$
 A(r,e+u)=e+A(r,u)-r\log(1+e/u).
$$
For $r\le L^5$, the same conditional comparison and gamma tails
give $A(r,u)\le C\log L$ simultaneously, and at most $.1\log L$
for any fixed finite range of $r$, with probability tending to one.
Since $u\le2r+C'\log L$, first take the finite range sufficiently
large and then $n$ large. The subtraction exceeds the error by
at least 2. For larger $r$ the planted spacing changes the deviance
by $o(1)$, and the two disjoint sides cost at most $.40x+O(1)$
by subadditivity of $A$ (the log-sum inequality). This proves
the two properties.

Under this replacement the priced optimum must use the planted
spacing. In fact a path with at most one mark within $n^{.005}$
of the cell can be copied back to the old sample for $o(1)$
change in reward, moving a mark inside the cell to the same rank
if necessary. If the single mark is close to a margin of that
neighbourhood, only the gap crossing the cell changes. More
explicitly, use the same rank for an internal mark and unchanged
exterior marks. The affected gaps have length at least
$n^{.005}-O(U)$, and their counts are unchanged. In (18) their
deviance changes by $o(1)$ by the end estimate, and moving the
$O(U)$ points within the cell costs $O(U^2/n)$ in the log-density
terms. On the other hand the original winner can replace its high
gap by the planted one, gaining at least $8$ up to $o(1)$, since
its neighbours were long. Thus a new winner must have two nearby
marks. A gap between consecutive such marks disjoint from the
plant loses by the preceding merge test if it has a second disjoint
neighbour on the side away from the plant (merge two at cost at
most $.40x$, or absorb into a long one). This test works also
if all nearby marks are on one side. The only possibility is a
gap containing the plant. Its neighbours again have lengths at
least $n^{.012}$ by the same test. The second property then forces
the planted gap itself by moving its ends over mass $O(n^{.005})$.
This changes the neighbours' deviance by
$O(\sqrt L\,n^{-.001}+n^{-.002})=o(1)$. All the extra rewards
on the affected gaps are $o(1)$.

For a fixed exterior and count for which a retained winner in the
band is possible, this proves a lower bound $c U e^{-s}$ for an
optimal empty gap in the indicated shifted band. Compare with
(25) and sum. Each planted spacing is counted in at most two
shifted bands and at most one cell per grid. This proves (24).

### What small forward loss forces

Let a path from (19) have $D_k\le C T$. Then with high probability,
simultaneously for all such paths,
$$
 H=O(d L^{-.05}) .                                           \tag{26}
$$
Here count the gaps before splitting at block boundaries, changing
either statistic by at most twice the number of blocks. To see
this, give the priced optimisation the additional reward
$t(L^{-.95}H-Q)$. Its expected optimum is at most $E W(p)+
O(t d n^{-.001})$ by (24) on its own winner. Both optimal values
concentrate as in (23). Apply the upper test to the split path,
using (23) and $Q\le C D_k/L^2+O(1)$ before splitting, by (20).
Since $n^{-.08}/t=n^{-.008}$ this proves (26).

This localises the count. First suppose $j/d$ is unbounded.
A trial alternating empty and long gaps as in (21) gives
$F_j\ge (1/2-o(1))x j$ for $j/d\to\infty$, $j\le dL^2$.
On the proposed path the gaps with $y>L^4$ have total
$A=O(T)$, by the reverse Taylor comparison with (20).
Among the others, group each run into triples followed by at
most one pair or single. Charge also one following large gap as
a slot, with one end exception. A run of length one costs at most
$.994x$ in noise except for (26). A run of length $m\ge2$ costs
at most $\lceil m/3\rceil(x+C\log L)$ apart from the scan excess,
and $\lceil m/3\rceil/(m+1)\le2/5$ for $m\ge2$.
Thus $F_j\le(.497+o(1))x j+O(T)$ by (18), a contradiction.
So $j/d$ is bounded on this loss range.

For compact $z=j/d$, $u(z)\ge z/2$ implies that the short gaps
in (21) must saturate the **single** scan in aggregate. The deficit
from $x$ per short gap is $O(T L^{-1/10})$ by (18), (21) and
the long scan. Hence the number with $A<.994x$ is $O(d L^{-1/10})$.
By (26) only $O(d L^{-.05})$ short gaps can have $y\le L^4$.
The other short gaps contribute $(1+o(1))A$ to (20) up to a
negligible additive error by the count bound and Taylor expansion.
Consequently
$$
 D_k/T\ge G(u(z))+z-u(z)-o(1).                               \tag{27}
$$
The right side without the error has unique minimum $g_0$ at
$z=u_0$. Below $u_0$ use $G(z)$, from there to $2u_0$ it rises
linearly, and beyond that $z/2\ge u_0$. Together with the upper
trial this gives the hindsight limit in mean and in probability,
and the minimum mean loss, in $T$ units.

## Empty gaps after selection

**Paper.** A small mean loss at a deterministic count need not
bound realised loss at a data-chosen count. Here one can transfer
the bound by slightly stretching the large elementary spacings.
The blocks in (23) are long enough to pay for their artificial
ends and short enough that stretching hardly changes each block law.

By (22), the upper trial and (27), there is a deterministic
$\epsilon_n\downarrow0$ such that with high probability perfect
CIC chooses from
$$
 \mathcal J_n=\{k:cd\le j\le d L^2,\quad E D_k/T\le g_0+\epsilon_n\}.
$$
Indeed the uniform score errors are $o(T)$ there and the outer
ranges were excluded above. Uniformly on this deterministic list
$j/d\to u_0$ and the expected number of empty gaps in the path
of (20) with $y\ge .994x$ is $o(d/L)$. To see this, on a set
of probability tending to one (27) bounds all losses from below
by $(g_0-o(1))T$, and outside any neighbourhood of $u_0$ by
$(g_0+\delta)T$ for some $\delta>0$. Use this first for count
localisation, then subtract $B$ from (20) using (21) in mean.
Each indicated gap costs at least a constant times $L^2$.

For each such $k$ take $p=p_j$ in (23), so $p\ge .999x$
eventually. Let $W^-$ be the sum of the block maxima at this
price with the extra charge $tQ$ for large empty gaps.
Then
$$
 0\le E W(p)-E W^- = o(t d/L),\qquad E Q^- = o(d/L),          \tag{28}
$$
where $Q^-$ counts them on these charged winners. Indeed test
with the split path from (20) in the conditioned experiment.
Use (23), the concentration around the Poisson means for both
values, the negligible boundary count and the preceding mean
bound. Taking expectations on the good event suffices because
the difference of the means is deterministic. Now
$W(p)\ge W^-+tQ^-$ on the Poisson blocks. By the second bound
in (24), $E H_1^-=o(d/L)$ too.

### A derivative detecting large empty gaps

Given the Poisson count $N$ in one block, generate ordered points
by independent mean-one exponentials $E_i$, $1\le i\le N+1$,
normalising the spacings by $R/\sum E_i$. Denote this factor by
$\alpha$. It is $1+O(L/\sqrt R)$ with high probability in every
block. Include the end spacings. Choose a smooth increasing
function $b_L$ which is zero below $.9955x$, one above $.9965x$,
with first two derivatives bounded by a constant. Put
$J=\sum_i b_L(E_i)$ in this block. With high probability even
the number above $.9955x-1$ is at most $n^{.094}$ per block by
binomial tails. The sum of these bounds over blocks is
$O(d n^{.004})$.

Change the exponentials, before normalisation, to
$E_i+s b_L(E_i)$, $|s|\le t$. Keep a given list of marked
**ranks**. Its derivative at zero is, up to an error specified
below,
$$
 Y=\sum_{I}\sum_{i\text{ in }I} b_L(E_i)(1-r_I/y_I).
 \tag{29}
$$
Indeed in probability coordinates the exact expression from
the first term of (18) with $l=y/n$ is
$J(N-m)/\sum E_i-\alpha\sum b_L(E_i)r_I/y_I$.
Returning to physical lengths changes the derivative by
$O(JR/n)$, as does the reference in (18). Each point moves at
speed $O(J/n)$ in physical coordinates and the divided difference
of the inverse CDF is positive with bounded logarithmic derivatives.
Where a spacing is moved $y_I\ge .995x$ and $r_I/y_I=O(1)$.
Thus for the charged winners or the competing paths of (23) the
total derivative error over blocks is $o(d/L)$, using
$O(J(L/\sqrt R+m/R+R/n))$ per block. The same linearisation
over $|s|\le t$ costs an additional $O(t\sum J)$ in the
difference quotient. Indeed each affected length changes by a
relative $O(t)$, including the common normalisation. All sums of
$Y$ below are over the blocks.

Two bounds for (29) suffice:
$$
 E |Y^-|=o(d/L),\qquad
 Y\ge \#\{\text{empty gaps}\}-o(d/L)
 \quad\text{on the competing split paths}.                    \tag{30}
$$
Here $Y^-$ uses the charged winners. The second bound holds with
high probability simultaneously for the indicated counts. We supply the details, since an elementary
spacing can lie inside a nonempty gap.

* In either family, at most $O(d n^{-.005}+d n^{-.08})$ gaps with
  $y\le n^{.01}$ have $A<.997x$, up to $O(1)$ end gaps per block.
  If one neighbour has length above $n^{.025}$ absorb into it as
  in (24). The reward loss is at most $.997x+O(1)$ and one
  saves $p$. Physical lengths are at most $R/(n\min f)$ here,
  enough for the moving-end estimate. Otherwise merge three,
  using the $1.05x$ triple bound and saving $2p$. Take disjoint
  changes by keeping a fixed fraction. The shortfall in (23)
  bounds their number on the competing paths and optimality
  excludes them on the charged paths. The scan estimates apply
  separately to the two families with high probability also in
  the Poisson experiment. Each such small gap carries at most
  one active spacing apart from negligible exceptions, as below.
* Two spacings above $.995x$ within distance $2n^{.01}$ occur
  only $O(d n^{-.01})$ times with high probability. Also discard
  the same order of active spacings with a disjoint adjacent-side
  interval of length at most $n^{.01}$ and $A>.20x$ within that
  distance. Use insertion as in (24), costing at most
  $C n L^C e^{-.995x} n^{.01}e^{-.20x}$ in expectation.
  For high probability group the line into cells of length
  $4n^{.01}$ and use independent triples of cells by residue
  class. Each bad cell carries at most $O(n^{.01})$ points on
  the count event, and a binomial tail for the number of bad
  cells suffices. Fixed ends cost at most $O(n^{.01})$ spacings
  per block. For every remaining active spacing, a gap containing
  it with $L^4<y\le n^{.01}$ has $A<.997x$: the spacing itself
  has length $O(L)$, so removing it and its endpoints changes
  deviance by $o(1)$, and the two sides together cost at most
  $.40x$. At $y\le L^4$ a surplus $r>y$ with $A\ge.997x$ is
  equally impossible. Removing the spacing and up to two points
  increases a surplus deviance apart from $O(\log L)$ for the
  points (apply the count change first at the original length).
* At $y>n^{.01}$ the absolute contribution per active spacing
  is $O(\sqrt L n^{-.005})$, summing to $o(d/L)$. The remaining
  contributions are nonnegative, at most one per gap counted
  by $H_1$, and exactly one for empty gaps of length at least
  $.997x$. End effects satisfy the same negligible bounds.
  This proves (30) by (28) and (24). For integrability on exceptional
  events one may use the exact derivative instead of (29):
  $b_L(E_i)>0$ requires $E_i\ge1$, and the exact derivative is
  bounded by a polynomial in the Poisson count. Equivalently
  truncate (29) off the good normalisation event.

### Why the two secants agree

Write $W_s$ for the uncharged priced block sum on the changed
exponentials. Uniformly in the prices being used,
$$
 E(W_t+W_{-t}-2W_0)=o(t d/L).                                \tag{31}
$$
Here is the smoothing argument. For one exponential the squared
Hellinger distance to its changed law is
$O(t^2 e^{-.9955x})$, by changing variables in the exponential
density. The Jacobian is $1+s b_L'$ and the density ratio differs
from one by $O(t)$ only in the upper tail. Tensorisation and
Cauchy–Schwarz bound total variation per block by
$O(t\sqrt{R e^{-.9955x}})=O(n^{-.025})$, also after averaging
over the count.

Along this change the maximum of the finitely many path rewards
is absolutely continuous. Almost everywhere use the derivative
of any active path. At the changed argument its velocity uses
$b_L(E_i)$ instead of $b_L(E_i+s b_L(E_i))$, an $O(t)$ difference
only on the upper tail. The resulting derivative error per block
is $O(t n^{.094})$ on the good event by the same calculation
as (29). At the argument itself take a fixed measurable maximiser
and its derivative in the direction $b_L$. This function is
bounded by $C n^{.094}$ there, regardless of ties. The exact
polynomial derivative bound handles exceptional events under
either law (the density change also preserves polynomially small
tails by the same product second-moment estimate). Its expectation
therefore differs from that at zero by $O(n^{.094-.025})$.
Summing over $O(d n^{-.09})$ blocks gives $o(d/L)$. Integrating
over either sign of $s$ proves (31). The block sums $W_{\pm t}$
concentrate about their means to $o(t d/L)$ by the same bounded
block argument as in (23), including after conditioning on $n$.

Test $W_{-t}$ with the charged winners at zero. By (28) and (30),
$E W_{-t}\ge E W_0-o(t d/L)$. Hence (31) gives
$E W_t\le E W_0+o(t d/L)$. In the conditioned experiment test
$W_t$ with the competing split paths from (23). The derivative
lower bound in (30) and simultaneous concentration now give
$o(d/L)$ empty gaps on **all** these paths with high probability.
The conclusion depends only on the observations. The auxiliary
exponentials can be integrated out since the bound holds
for every near-optimal path on the good event.

Finally the number of short gaps with $y\le L^4$ is
$O(d L^{-.05})$ on this list even without assuming small realised
loss. For (26) first bound $Q$ by the empty-gap result just proved,
then use the same reward test. The high-price merge bound in (30)
handles the ones below $.994x$. Their nonempty forward cost totals
$o(T)$, and so does the empty cost by the maximum spacing bound.
Larger short gaps have total $A=o(T)$ by (21) and $j/d\to u_0$,
and the long scan costs $o(T)$. Thus (20) gives $D_k/T=g_0+o(1)$
simultaneously on the list. The $O(nL)$ bound off the good event
completes the proof in mean.

## Polynomial widths and smaller

**Paper.** The same conclusion holds for **every sequence**
$0<w\le n^{-K}$ with a sufficiently large fixed $K$, with the
density, fits, mixing and scoring stated at the top. The exponent here
is a sufficient bound. The choices below already force $K>88$, and (33)
may raise it. We have not tried to reduce it. This argument does not locate the transition
to other spacing regimes.

Only the reduction to paths and the estimates at the two ends of
the count list need changing. Fix the interval and spacing events
in that reduction with failure probability $O(n^{-20})$ and
minimum spacing $n^{-b_1}$, taking $b_1$ large and fixed. Use
$\delta=n^{-2b_1}$ as the spike cutoff and $a_n=\log(1/(nw))$.
All constants in what follows, except $K$, can be chosen independently
of $w$. Take $K>4b_1$ and increase it at the end. We justify the
bounds on the means for arbitrarily small $w$ below.

**Small counts.** For $k\le 2cd+2$ the number $q$ of spikes
may be less than $j$. Let $B_s^*$ be the minimum population bias
in total units over $s$ intervals. On the good event,
$$
 V_k=\max_{0\le q\le j}\{q a_n-B^*_{k-q}\}
       +O(k L+n^{1/3}+\sqrt{(n/k^2)n^{1/3}}).
 \tag{32}
$$
For the upper estimate use (18) on the remaining intervals with
ordinary, possibly free endpoints. An occupied nonspike has
$A\le C L$. Indeed for $y\ge C_0 L$ use the interval bound and
for $y<C_0 L$ use the same lower-tail spacing test as in the
proof of (19) with one point fewer, starting at the first
observation. Changing the count by one costs $O(L)$ since the
width is at least $\delta$. Empty bins have $y=O(L)$. Extend
the nonspikes to cover the spikes at bias cost $O(n k\delta)$
by testing the old heights. The cross bound applies also with
free endpoints by the same cell proof. The omitted spike terms
after subtracting $q a_n$ are bounded above by $O(k)$, using
the reference and the linear terms in $A$. This gives the upper
estimate as for the small counts following (22).

For a lower trial take the bias minimiser for $s=k-q$ and use
$q$ of its $s-1$ internal boundaries to isolate single observations.
Its smallest length is at least $c_1/s$. Indeed splitting the
widest interval at the middle saves at least a constant times
$n l_{\max}^3$ by strict slope. Merging the shortest into a
neighbour costs at most $C n l_{\min}l_{\max}^2$ by testing
the neighbour's height. If necessary split first and merge into
the adjacent half. Thus an arbitrarily small ratio is impossible,
and zero widths are excluded by strict improvement. Move the
chosen boundaries to observations within $O(L/n)$ and expand to
width $w$, with cost $O(kL)$ in bias. Formula (18) with the new
gaps and the nonnegative noise gives the lower bound. This proves
(32). Since $B_s^*\asymp n/s^2$ and the loss always dominates the
projection bias at $k$, the centred error in (32) still excludes
$j<cd$ for sufficiently small fixed $c$. Fix such a $c$ now.

**The relevant counts.** Suppose $cd\le j\le n$ and a fit has
$q=j-u$ spikes, $u\ge1$. There are at most $2u+1$ extra free cuts
in the gaps between spikes. We claim
$$
 V_k\le q a_n+F_j+C_c(u+1)L.                                \tag{33}
$$
Collapse the spikes to marks, extending their neighbours as before.
Within each gap erase empty pieces by merging into occupied ones,
if present. Each added empty piece has length $O(L/n)$, so the
cost is $O(L)$ per piece. Indeed for an occupied interval with
count $r$ extending mass by $v$, the loss is at most
$r\log(1+C v/y)$. Use $r\le C(y+L)$, $y\ge n\delta/2$ up to a
fixed lower density factor, and the same spacing bound for
$r-1$ when $y$ is small. More explicitly, if $y<L$ and
$v=O(L)$, $r\log(1+C L/y)\le A(r,y)+r\log(C' L/r)+r=O(L)$.
A completely empty gap is left as one piece.

Replace each remaining free cut by the last observation on its
left in that piece, marking it. These marks are distinct. Movements
are at most $O(L/n)$ and changes of count at most one per piece.
Expansions have the bound just given, contractions cannot hurt at
fixed count, and deleting one point costs at most $O(L)$ by the
polynomial bound on the original height. Thus the reward apart
from $q a_n$ is bounded by that of a path with between $q$ and
$q+2u+1$ marks plus $O((u+1)L)$. Bring the number to $j$ as in
(23). Each addition costs $O(L)$, each deletion at count above
$j$ costs $O_c(L)$ by the cheap adjacent pair. This proves (33).
But a $j$-mark trial earns at least $j a_n+F_j-O(1)$, including
when a redundant cut is needed. Since $a_n\ge(K-1)L$, choosing
$K$ sufficiently large excludes every $u\ge1$. With all $j$
spikes present (19) and (20) follow as before. For the spike
contribution in (20) use $n\delta\log(1/\delta)$ to bound the
error per spike uniformly, by monotonicity of $v\log(1/v)$ at
zero.

**Large counts and centring.** For $k\ge2n+1$ the earlier trials
still give $V_k=n a_n+O(n)$. Every point outside a spike costs
at least $a_n-2b_1 L$ against the upper reward $a_n$ per point.
Hence at most $C n/((K-1-2b_1)L)$ such points remain. The count
bound $y\le C(r+L)$ on their occupied bins shows that the total
true probability of all occupied bins is less than $1/2$ for
$K$ large, including the spikes. Thus $D_k\ge n L/2-O(n)$ by
the empty terms of the divergence decomposition, enough to exclude
all these counts simultaneously.

For clarity, no upper bound on $a_n$ was used implicitly in
taking expectations. Let $s$ be the smallest sample spacing,
including endpoints. On $s>10\sqrt w$ the centred remainder
$V_k-\min(j,n)a_n$ is bounded in absolute value by
$C n(1+L+|\log s|)$ for every count. Use the singleton trials
for the lower bound, and for the upper bound at most $\min(j,n)$
occupied intervals shorter than $s/3$, each containing one point.
Here define $j=\lfloor(k-1)/2\rfloor$ also beyond $2n+1$.
Since $\Pr(s<v)\le C n^2v$, the remainder on discarded events
has negligible mean by Cauchy–Schwarz. On $s\le10\sqrt w$ use
$C n(1+L+a_n)$ times the probability $O(n^2\sqrt w)$, uniformly
negligible for our $K$. The loss bound $D_k\le C nL$ is unchanged.
This proves the extension.

In particular, for this density there is no positive deterministic
lower scale $b_n$ giving a necessary condition $w/b_n\to\infty$
for perfect likelihood CIC to match hindsight over all small
width sequences. Take $w=\min(n^{-K},b_n/n)$. This leaves open
whether equivalence to hindsight can fail at intermediate widths.

### Steps for a Lean proof

None of these steps is in Lean yet for real cuts and small $w$. The [least-squares proof](count-optimism.md#how-the-lean-proof-differs-at-short-widths)
does not carry over. There a bound on the score also bounds the loss. Here an empty gap gains $y$ in training and costs about $Ly$ in loss,
so the loss needs its own argument (steps 5 and 6).

1. *Good samples.* The least spacing is at least $n^{-b}$, the largest is $O(L/n)$, and all interval counts are close to their means.
2. *Spikes.* For $w\le n^{-K}$ and $cd\le j\le n$, every near-best fit isolates $j$ observations. This is (33), and gives (19).
3. *Loss.* The identity (20) for the fits of step 2, with mixing.
4. *Concentration.* $F_j-E F_j=o(T)$ for all $cd\le j\le dL^2$ at once. A shorter way than the moments in (22) may do: the sum of squared changes there
   gives a variance of $O(jL^3)$ by Efron–Stein, and neighbouring $F_j$ differ by $O(L)$, so a grid of $j$ with step $d/L^2$ is enough. This has not been checked in detail.
5. *Scans.* The limits (21) and the exchange of a high gap for an empty one, (24).
6. *Selection.* The bound on [empty gaps after selection](#empty-gaps-after-selection).
7. *The two ends.* Few bins by (32), and more than $2n$ bins.

Steps 1 to 3 and 7 can be done on their own. Steps 5 and 6 are the hard part.

## The corrected scores at the pair scale

**Paper.** At $w=1/n^2$ the corrected scores still track the mean loss curve.
For any fixed $K>0$ it holds throughout $n^{-K}\le w\le1$, with
any positive nonconstant continuous density that is $C^1$ up to
the ends of finitely many pieces. Keep the fits and scoring
convention stated at the top. With $D_k,V_k$ as there, define the
deterministic curve $\rho_k=E D_k$. Then
$$
 E\max_{k\le 1/w}
 \left|\frac{\rho_k-(V_k-E V_k)}{\rho_k}-1\right|\to0,
 \qquad \frac{E\rho_{\hat k}}{\min_k\rho_k}\to1 .
 \tag{34}
$$
Here $E\rho_{\hat k}$ is the total risk of repeating the fit on
**fresh data** at the selected count. The first formula uses
the common random centring at $f$. At the pair scale the
same-sample loss $E D_{\hat k}$ and the hindsight denominator
$E\min_k D_k$ are still to be compared. In particular (34)
cannot rule out fluctuations of the empty-gap loss.

**Proof.** Write $R_k^0=n/k^2+\min(k,n)$ and let
$A_\pi=\sum_I A(r_I,y_I)$ for an ordinary partition with all
observations assigned. On the uniform interval event of section 7,
$$
 A_\pi\le C k L^2,\qquad
 V_k=A_\pi-B-X+O(1),\qquad
 |X|\le C(n^{1/3}Z+\sqrt{B n^{1/3} Z}).
$$
Use $X$ with the assigned endpoints. The first bound uses Taylor
expansion for $y\ge C L$ and $r\le C'L$, $y\ge (\min f)n^{1-K}$
otherwise. The second uses (18) without marked points and the
bounded training change on mixing. In the third, $Z$ is the
cell average of squared oscillations plus one as in
[the cross bound](fit-then-count.md#uniform-control-of-the-cross-term),
with $E Z=O(1)$ and $Z=O(L)$ on the interval event. The proof
there uses only Lipschitz continuity and comparison of within-bin
squared deviations with bias, both available for $\log f$ here.
An equal-bin trial thus gives $B\le C R_k^0 L^2$ for the fit when
$k\le n$. For $k>n$ use $B=O(n)$.

We first show $R_k^0\le C L\rho_k$. On a sloping interval the
projection bound gives $D_k\ge c n/k^2$. Also for every partition
$$
 A_\pi\le C L\left(1+\sum_I A(y_I,(1-1/n)r_I+l_I)\right).
$$
Indeed for $r/y$ bounded above, reverse the deviance by Taylor
expansion near one and comparison away from one, using the mixed
mass. The error near one is $O(y/n^2)$ per bin since $l=O(y/n)$.
For a large ratio the reverse cost is at least $c r$ and
$\log(r/y)=O_K(L)$. Thus $E V_k\le C L(1+\rho_k)+C n^{1/3}$
by absorbing the cross term into $B$. Conversely the raw equal-bin
trial gives $E V_k\ge c\min(k,n)-C n/k^2-C$ for $k\ge2$.
Indeed $E X=0$ there. For $y\le1$ the zero count earns $y$
with probability bounded below. For $y>1$ the variance is
comparable to $y$ since every cell misses probability at least
$\min f/2$. The fourth centred moment is $O(y^2)$, so with
probability bounded below the absolute deviation is between
two positive constants times $\sqrt y$, yielding $A\ge c$.
Use this trial for $k$ above a sufficiently large multiple of
$n^{1/3}$ and the projection bound below it.

Finally for two samples satisfying the interval bounds and a
mixed fit $g$ from either, we have
$$
 \sum_{\rm pooled}\log^2(g/f)\le C R_k^0 L^3 .
$$
For $k>n$ use the uniform log bound. Otherwise separate
$\log(g/f_I)$, costing $O(L^3)$ per bin for $y\le C L$ and
$O(L)$ per bin for larger $y$ by the count bound. For
$\log(f_I/f)$ subdivide bins longer than $n^{-1/3}$ into lengths
between $n^{-1/3}$ and $2n^{-1/3}$. On each piece and remaining
bin the squared supremum is bounded by twice the spatial mean
square plus $O(n^{-2/3})$. Multiply by the pooled count, at most
$C(n l_{\rm piece}+L)$, using boundedness of $\log(f_I/f)$ on
the additive $L$ term. The sum is $O(B+n^{1/3}+k L)$.

Apply the [sign exchange proof](count-optimism.md#concentration-over-every-feasible-count)
to the affine reward $\sum_i\log(g(X_i)/f(X_i))$. On a good
sign vector the maximum of the retained rewards exceeds the chosen
one by at most a constant, since refitting raw empirical heights
beats every such fit and mixing costs at most two. The pooled bound
gives the Lipschitz constant. Hence with arbitrarily high polynomial
probability, simultaneously,
$$
 |V_k-E V_k|\le C L^2\sqrt{R_k^0}.
$$
There are at most $n^K$ counts, and $|V_k|\le C_K n L$ everywhere.
Since $R_k^0\ge n^{1/3}$, division by $\rho_k$ gives the first
limit, with polynomial control on the exceptional event. Comparing
the selected criterion to that at a minimum of $\rho$ gives
the second, using $D_k\le C nL$ on the exceptional event.

## The RMG penalty at one over n

**Paper.** Here is a result with a count cap. Use the irregular arm
only, $f(t)=1/2+t$ on the known unit interval, iid data, $w=1/n$,
and allow all cuts at the first $n-1$ order statistics, allocating
the observation **to the left**, as in [the benchmark](../sim/lscount/penalty.cpp).
Every bin is occupied. No smoothing is needed. Maximise ordinary total
log likelihood at each feasible count, with empirical heights. Subtract
$$
 p(k)=\log {n-1\choose k-1}+k-1+(\log k)^{5/2}
$$
to choose the count. Use exact optima with measurable ties. Write
$D=n\,{\rm KL}(f\Vert\hat f)$, $L=\log n$, $x=2L/3$,
$h=(x/n)^{1/3}$, $d=1/h$, $T=dx$. Put
$$
 a=f'^2/(24f),\qquad b=(\int a^{1/3})^3,\qquad
 G(u)=b/u^2,\qquad u_0=(2b)^{1/3},\qquad g_0=u_0/2 .
$$
For any deterministic cap $K$ with $\liminf K/d>u_0$ and
$K\le n^{1-\epsilon}$ for fixed $\epsilon>0$, RMG satisfies
$$
 \hat k/d\to u_0\quad\text{in probability},\qquad
 D_{\hat k}/T\to g_0\quad\text{in }L^1.
$$
In fact this attains [hindsight over all feasible counts](#the-count-oracle-beyond-twice-the-critical-count).
The shorter argument below suffices for a comparison through $2u_0d$. A [computer-assisted bound](#removing-the-count-cap) then removes the cap on RMG itself.
The question here is forward KL, distinct from the squared error
question in [Fit then count](fit-then-count.md#4-the-rmg-penalty-with-an-imposed-width-of-1n-is-a-separate-question).
The [AI referee reports](../reviews/growing-count-cic-referee.md#rmg-at-width-one-over-n)
cover this argument and the two extensions below. The referee checked
the repairs to the scan and walk bounds. No human has read this.

### A scan on observation endpoints

Use Poisson coordinates $s=nP[0,t]$. Write $r$ for the count, $y$
for the length in these coordinates and
$$
 A=r\log(r/y)-r+y,\qquad J=y\log(y/r)-y+r .
$$
The training gain over truth is $\sum A-B-X$, where
$B=n\sum\int_I f\log(f/f_I)$ and $X$ is the centred sum of
$\log(f/f_I)$ on the bins. Exactly $D=B+\sum J$.
Here $f_I=P(I)/|I|$. With failure $O(n^{-10})$ we use the interval
and cross term bounds of [the scans above](#scan-bounds), giving
$|X|\le C(n^{1/3}+\sqrt{Bn^{1/3}})$ and $A\le CL$ on every
admissible bin. Indeed $y\ge1/2$ and Poisson deviance tails apply at
observation anchors as detailed below. Also $J\le C\log L\, A$,
by comparing the two functions of $r/y$, since $r\ge1$ and
$y/r\le C L$ by interval concentration. Everywhere $D=O(nL)$.

Call a bin long for $y\ge nh/L^8$. The following simultaneous bounds
hold with the same failure convention.

1. Long bins have total excess over $C\log L$ per bin at most
   $d/L^{10}$. In disjoint singles or touching pairs the sum of
   the $A$'s has total excess over $x+C\log L$ per group at most
   $d/L^{10}$.
2. For $d\le k\le n^{1-\epsilon}$ the sum of $A$ over every
   partition into $k$ bins is at most
   $\lceil k/2\rceil(\log(n/k)+C\log L)+O(k/L^2+L)$.

For the long bound use the rounded dyadic grid proof above with
$O(d L^C)$ boxes. More explicitly, group lengths by factors two
starting at $nh/L^8$, round both endpoints on a mesh of the lower
length divided by $L^6$, changing $A$ by $o(1)$ on the interval
event. Indeed the centred count changes by
$O(\sqrt{yL/L^6}+L)$, and the quadratic expansion has remainder
$O(L^{3/2}/\sqrt y)$. At any fixed grid bin the tail is $\le2e^{-s}$
at level $s$. For each size class retain every fourth witness so
rounded intervals are disjoint. The factorial bound for $m$ such
witnesses is $(2\,\#\text{boxes}\,e^{-s})^m/m!$ before conditioning
on total count. Choose $s=C\log L$ large, $m=\lceil d/L^{14}\rceil$.
The same calculation from length $L^{50}$ upwards at $s=x-C_0$
for any fixed $C_0$ excludes all but $O(d/L^{10})$ such bins:
there are $O(n L^{12-50})$ boxes.

For the other assertions condition a rate-one Poisson process to have
$n$ points, at cost $O(\sqrt n)$ on failure probabilities. At an
inserted observation the spacings to either side have independent
exponential laws. An interior interval to the $r$th neighbour uses
$r$ spacings. For each side the chance of any $A\ge s$, $A\le CL$,
with $1/2\le y\le n$, is at most $L^C e^{-s}$. To see this, for
each exponential rate $q>0$ use the mean-one martingale
$q^r e^{(1-q)y}$ in the number of spacings. At $q=r/y$ its log is
$A$. A rate within $O(1/\sqrt r)$ in log scale costs $O(1)$.
For $r\le C' L$ take a mesh $L^{-1/2}$ in log rate on a range
$O(\log L)$ by $A\le CL$ and $y\ge1/2$. For larger $r$ group by
dyadic $R\le r<2R$ and use mesh $R^{-1/2}$ on a range
$O(\sqrt{L/R})$ around zero. In particular for $y\le L^{50}$
the total number of rates is only $O(\sqrt L\log L)$. Use the
maximal inequality and sum. To obtain the initial $A\le CL$ bound
one can instead use the fixed-$r$ gamma Chernoff bound and sum over
$r\le n$ and anchors. Endpoint bins need only the interval bound for
large $y$ and a direct endpoint scan for small $y$ (the last length
uses one extra exponential, or use the reversed Poisson count process).
Their total is $O(L)$ and they can be charged separately.

For pairs use the middle observation as anchor and both scans, summing
over integer levels. For disjoint witnesses retain every other one to
avoid shared endpoints. For $m$ retained witnesses the bound is
$(n L^C e^{-s})^m/m!$. Indeed insert their anchors, expose the
successive spacings only through the witnessing endpoints and integrate
over disjoint intervals. Equivalently apply Poisson insertion to all
the specified observations, with the void factor on each open spacing.
To avoid counting all possible stopping indices, for each integer
level and direction stop at the first crossing on that side (include
the restrictions on $y,A$). This only shrinks supports. The resulting
integrals factor after dropping disjointness. For singles use the left
anchor. Taking $m=\lceil d/L^{13}\rceil$ at $x+C\log L$, or
$m=\lceil k/L^4\rceil$ at $\log(n/k)+C\log L$, proves the assertions
after increasing $C$ and summing over counts. In the second case pair
consecutive bins throughout the partition.

### Long bins at the critical price

Round the cuts of the population trial with $\sim u_0 d$ bins of
equal $\int a^{1/3}$ to nearby observations. With the stated failure
probability the shifts are $O(L/n)$. Taylor expansion gives
$B/T=g_0+O(h)$ up to an additional $O(1/d+L/(nh))$ for rounding.
For any partition with $B=O(T)$ the largest width is $O(h^{2/3})$
by the linear slope. On its long bins, writing
$z_I=d\int_I a^{1/3}/\int a^{1/3}$, their bias divided by $T$
is $(1+O(h^{2/3}))b\sum z_I^3/d$. These estimates follow from
$\int_I f\log(f/f_I)=a(t_I)|I|^3+O(|I|^4)$ at any $t_I\in I$.

The second scan bound and $p(k)\ge(k-1)\log((n-1)/(k-1))$
force $k=O(d)$ for the penalised winner by comparison to this trial,
since $\log(n/k)\ge\epsilon L$. Use $-B-X\le -B/2+C n^{1/3}$.
The first scan now gives $B=O(T)$ and $X/T=O(L^{-1/3})$.
Write $u d$ for the number of long bins and $z=k/d$.
Short bins have total length $O(L^{-8})$, so Jensen gives
$B/T\ge G(u)-O(L^{-8})$ and $u$ is bounded away from zero.
Stirling gives $p(k)/T=z+O(\log L/L)$. The penalised cost relative
to truth divided by $T$ is at least
$$
 B/T+u+\frac1T\sum_{\rm short}(x-A)_+-O(L^{-1/3}).
$$
One may also add $1/(2d)$ per disjoint short-short pair in this
bound by retaining half the deficit sum and using the pair scan.
The trial costs at most $g_0+u_0+O(L^{-1/3})$. Strict convexity of
$G(u)+u$ gives $u=u_0+O(L^{-1/6})$, $B/T=g_0+O(L^{-1/6})$,
total short deficit $O(TL^{-1/3})$, and $O(dL^{-1/3})$ adjacent
short pairs. Also all but $O(dL^{-1/3})$ long bins have lengths
between fixed positive multiples of $h$. Indeed the Jensen residual
controls $\sum(z_I-\bar z)^2/d$ by expansion about their positive
mean. Thus apart from $O(1+dL^{-1/3})$ exceptions each short bin
has two such regular neighbours.

For later comparison consider any fitted count $k\le(2u_0+o(1))d$
whose $D/T$ is bounded. If $z\le u_0+o(1)$, projection alone gives
$B/T\ge g_0-o(1)$. For $u_0<z\le2u_0+o(1)$ start from the same trial
and insert $k-\lfloor u_0d\rfloor$ short bins at distinct internal
cuts, up to $o(d)$ excess bins added by splitting. Each insertion
can earn $x-O(\log L)$ within distance $h/L^3$ of the prescribed
cut. In Poisson coordinates seek a spacing of length in
$[x-5\log L,x-5\log L+1]$ between successive observations.
Use disjoint deterministic trials of length $2x$ with one point
near the start and a second at the desired distance, no others
between. There are $\gtrsim nh/(L^3 x)$ trials per window of success
probability $\gtrsim e^{-x}L^5$, giving failure smaller than any
inverse power of $n$ even after conditioning. The bias changes by
$o(T)$. Thus the fitted training gain divided by $T$ is at least
$-g_0+z-u_0-o(1)$ and at most $-G(u)+z-u+o(1)$ by the single scan.
Consequently $u\to u_0$ and $D/T\ge g_0-o(1)$. This argument
holds simultaneously, as the same trial serves all the counts.

### Why most cuts carry no short bin

This step distinguishes the observation grid from a Brownian scan
with arbitrary real endpoints. Take a short bin between regular
neighbours. Their fitted heights $l,r'$ differ from $f$ at the
interface by $O(h)$ by interval concentration. Except at
$O(d\log L/L)$ interfaces their deviations from their own population
averages are $o(h)$: discard long neighbours with $A>\sqrt L$
using the long scan (increase its $C$ if necessary). Consequently
$\gamma=\log(r'/l)\asymp h$ by the positive slope.

Use bin scores in Poisson form, sum of log heights on the observations
minus $n$ times the integral of the heights. Refitting optimises this
over unrestricted heights. Merge the short bin into the left at
height $l$ without refitting. The cost of this change is at most
$$
 A+C(h\sqrt{yL}+hL+h^2y)=A+o(1)
$$
by expanding the Poisson deviance at mean $n l |I|$ instead of $y$,
since $y<nh/L^8$. Deletion saves
$p(k)-p(k-1)=\log(n/k)+1+o(1)\ge \log(nh)-C$.
Thus $A\ge\log(nh)-C$ and even **after moving the merged cut**
the gain from that movement at the two fixed heights cannot exceed
$A-\log(nh)+C$. The scan above discards $O(d/L^{10})$ cases with
$y>L^{50}$ or $A>x+C_1\log L$. It remains to allow movement gain
$C_2\log L$.

Anchor at the left short endpoint in Poisson coordinates, inserting
an observation there. On the right skip $2L^{50}$ units to pass the
short bin. On the left skip the same distance. Consider movements
out to a further $R=n h L^{-2/5}$ on each side. All are feasible
apart from snapping to an observation, costing $O(hL)=o(1)$ by the
maximum spacing bound. Skipped pieces contain only polynomially
many points in $L$ and cost $o(1)$ at the fixed heights. For a
displacement of $s$ Poisson units to the right, the gain is
$-\gamma$ times the count plus $n(r'-l)$ times the physical length.
On the left the signs reverse. Taylor expanding the coordinate
conversion at the anchor $t$ gives centred Poisson walks with opposite
signs, plus opposite linear drifts with common coefficient
$\alpha=(r'-l)/f(t)-\gamma$. At displacement $s$ past the skipped pieces the remainder is
$O(h s^2/n)+o(1)$ by the bounded derivative of $1/f$ and
$|r'-l|=O(h)$. The skips contribute $o(1)$ uniformly.
Keep the dependence on $s$, since $hR^2/n=(2/3)L^{1/5}$.
Thus if $W_+,W_-$ denote the two signed centred walks, necessarily
$$
 W_\pm(s)\ \pm(\alpha/\gamma)s\ \le C(\log L)/h+C s^2/n
 \qquad (0\le s\le R).
$$
Importantly we need not condition on either fitted height.

Here is a direct probability bound under the inserted Poisson law.
The walks are independent and independent of the central scan.
By the Komlós–Major–Tusnády strong approximation for iid centred
unit Poisson increments (finite exponential moment), couple each
to standard Brownian motion with uniform error $O(L)$ except with
probability $O(n^{-10})$. Unit intervals cost the same by Poisson
and Gaussian tails. After scaling time to one and space by $\sqrt R$,
the barrier at time $v=s/R$ is bounded by $a_0+b_0v$, where
$a_0=C(\log L)L^{-3/10}$ and $b_0=C L^{-1/10}$. Indeed
$R^{3/2}v^2/n\le C L^{-1/10}v$ on the unit interval.
The unknown scaled drift is bounded in absolute value by $\log L$
except with probability smaller than any power of $1/L$, by the two
endpoint values. For a nonnegative drift the first Brownian motion
must stay below $a_0+b_0 v$, the second below
$a_0+(b_0+\log L)v$. For a negative drift interchange them.
By reflection the probabilities are respectively $O(a_0)$ and
$O(a_0(1+\log L))$ (for slope $b\ge0$ the probability is
$\Phi(a_0+b)-e^{-2a_0b}\Phi(b-a_0)$). Hence even allowing arbitrary
drift costs $O(L^{-3/5}\log^3 L)$.

The central scan probability is at most
$C\sqrt L\log L/(nh)$ by the rate mesh above. These three tests
use only $o(n)$ Poisson length around the anchor. Under the iid law
given an observation there, their joint probability is bounded by a
constant times the Poisson probability: the maximum point mass of
the count on the unused region divided by $\Pr({\rm Pois}(n)=n-1)$
is bounded. Regular neighbours ensure room on each side. Summing over
the $n$ anchors gives expected count $O(d L^{-1/10}\log^4 L)$.
On the good event each remaining short costs at most $CL\log L$
in forward loss. Their total is therefore $o(T)$ in mean, including
the previously discarded cases on that event. Long bins have
$J=(1+o(1))A$ uniformly and total $O(d\log L)$ there. The exceptional
event costs $O(nL)n^{-10}$. This proves both limits and, by the
bounded-count comparison, the claimed capped attainment.

### The count oracle beyond twice the critical count

**Paper.** In the preceding experiment the expected minimum of $D$
over **all feasible counts** is asymptotic to $g_0 T$. Thus the
capped RMG result above attains even this larger oracle. The proof
below uses a local comparison of spacing distributions. The AI referee
checked the corrected union bound. No human has read this.

We must guard against a fit buying many cuts by exploiting very
dense bins. At fixed training gain these can have much smaller
forward loss. We first reduce to almost alternating sequences of
long bins and short bins. Then we keep the positions and gains of
the short bins to high accuracy, and use the randomness left in
their counts and lengths.

#### Reducing the range of counts

It suffices to work on events of probability tending to one for a
lower bound, since $D$ is nonnegative. For the upper bound use the
preceding result with cap $\lfloor 3u_0d/2\rfloor$. Consider only
fits with $D\le 2g_0 T$. On the interval event $r/y\le CL$, so
$A\le C\log L\,J$ by the elementary deviance formulas. In particular
the training gain is $O(T\log L)$.

No partition with $k\ge n^{.9}$ can have such loss with high
probability. At least $k/2$ bins would have $r\le4n^{.1}$ and
$J\le C T/n^{.9}$. At an inserted observation the density of the
length to the $r$th neighbour is bounded by $C/\sqrt r$, and this
test puts it within $C\sqrt{rT/n^{.9}}$ of $r$. This gamma bound
transfers to the iid experiment with a constant by conditioning on
the unused region, since the lengths tested are $O(n^{.1})$.
Thus the expected number of possible interior bins passing both
tests is $O(n^{1.1}\sqrt{T/n^{.9}})=o(n^{.9})$.

Up to $n^{.9}$, a trial at $\lceil C d\log L\rceil$ can be refined
to any larger count in this range. Indeed the maximum spacing is
$O(L/n)$ and there is always a bin of width at least $n^{-.9}$
in which to add a cut. The alternating trial described below has
gain at least $(C/2-o(1))T\log L$. Hence $k\le C d\log L$ for some
fixed $C$. Write $z=k/d$. It suffices to treat $z\ge 2u_0$.

For these counts a trial alternating $\lceil(k+1)/2\rceil$ broad
bins of equal $\int a^{1/3}$ with short bins at their interfaces
gives gain at least
$$
 T\{z/2-G(z/2)-O(L^{-1/4})\}.
$$
Use spacing trials as before with windows $h/L^{30}$ and target
$x-40\log L$. They exist simultaneously even in all windows of
this length by using an overlapping deterministic cover with
smaller windows. The available mean number of successes per window
is $\gtrsim L^8$ and the number of windows is polynomial in $n$.
One unused interface can be rounded to an observation. The bias,
rounding, and cross-term estimates above are uniform here, since
the intended widths are between $c h/\log L$ and $C h$.

For the actual fit write $u d$ for the number of long bins.
Since $B\le D=O(T)$, $u$ is bounded below. Jensen gives
$B/T\ge G(u)-O(L^{-7})$. The single and pair scans bound its gain
in units $T$ by
$$
 \min(z-u,z/2)-G(u)+O(L^{-1/4}).
$$
The maximum occurs at $u=z/2$ since $-G'(z/2)\le1$.
On $[c,C\log L]$ the curvature of $G$ is at least
$c'(\log L)^{-4}$. Consequently $|u-z/2|=O(L^{-1/10})$,
$B/T\ge G(z/2)-o(1)$, and
$\sum_{\rm short}(x-A)_+=O(TL^{-1/10})$ by the single scan.
The pair scan now bounds the number of short-short adjacencies
by $O(dL^{-1/10})$, by pairing runs and paying a deficit of
$x-O(\log L)$ per pair. Long-long adjacencies satisfy the same
bound by counting runs. At most $O(d/L^3)$ long bins have physical
length above $hL$ by the bias bound.

The Jensen residual $B/T-G(u)$ is $O(L^{-1/4})$ from the same
comparison. Expansion about $\bar z\gtrsim1/\log L$ bounds the number
of long bins shorter than $h/L$ by $O(dL^{-1/4}(\log L)^3)$.
Thus all but $O(dL^{-1/10})$ short bins have long neighbours with
lengths in $[h/L,hL]$. Each such short must earn $A\ge x-50\log L$.
Otherwise move it to a spacing trial within $h/L^{30}$ of its left
end, keeping the two outside heights fixed, then refit. The adjacent
heights differ from the local $f$ by $O(hL)$ by interval concentration.
On portions of length $l=O(h/L^8)$ transferred to or from a neighbour
the discrepancy from the true Poisson score is bounded by
$$
 C\{hL(\sqrt{nl L}+L)+n l h^2 L^2\}=o(1)
$$
by integration by parts and the quadratic population bound.
The short bin scores relative to truth are $A+o(1)$ by the same
argument with $f_I$. Thus relocation would improve the likelihood.

#### A comparison inside one cell

In Poisson coordinates take cells of length $U=L^{500}$, merging
a partial last cell with its predecessor. Call a cell active when
some admissible gap of Poisson length at most $L^{100}$ between
its observations has $A\ge x-50\log L$.
Condition on its count within $\sqrt U L$ of its mean (allow a
factor two for the last cell). This holds everywhere with high
probability. For a gap use the credit
$$
 c=\min(1,J/A)-1/5 .
$$
Throughout the cell comparison take the maximum only over these
gaps of length at most $L^{100}$. Let $c_*$ be the least credit among admissible gaps in this cell
within $n^{-1/5}$ of its maximum $A$. For any mesh interval
$[s,s+\delta)$ in $[x-50\log L,x+C_1\log L]$, $\delta=L^{-P}$
with sufficiently large fixed $P$, uniformly over the admitted
cell counts and positions,
$$
 E[c_*\mid \text{cell maximum in this mesh interval}]\ge0.       \tag{22}
$$

In a rate-one process, per unit of left anchor, the density in $s$
of gaps to the $r$th next point on the high-count side $y/r=e^{-t}<1$
is
$$
 \frac{r^r e^{-r}}{r!}\frac{e^{-s}}{1-e^{-t}},
 \qquad s=r I(t),\quad I(t)=t-1+e^{-t},\quad
 J/A=B(t)/I(t),\quad B(t)=1-(1+t)e^{-t}.
$$
Here $B(t)$ is local notation. Change variables in the gamma density.
On $0<t\le5$ the ratio exceeds $1/5$, by differentiating
$I-5B=t-6+(6+5t)e^{-t}$. For $t<0$ it exceeds one.
For $t>5$ we have $r\le s/4$. Even counting every such witness
in the mesh interval enlarged by $n^{-1/5}$ on either side, its
possible negative contribution in expectation is at most
$$
 \left(\frac{1}{5(1-e^{-5})}+o(1)\right)
 U'\delta e^{-s}\sqrt{s/(2\pi)}
$$
where $U'$ is actual cell length. Sum $1/\sqrt r$ up to $s/4$.
These gaps have length $O(L)$. Conditioning on the cell count
changes intensities by $1+o(1)$ by the Poisson mass ratio outside
the prescribed gap, including its endpoints.

For positive contributions take $1/2\le t\le4$ with anchors at
distance at least $L^3$ from the cell ends. The width restriction
holds since $y\gtrsim L$. Given such a witness of exact score $s'$
in the mesh interval, the chance that all other admissible gaps have
score below $s'-2n^{-1/5}$ is at least $B(t)^2-o(1)$.
Indeed for fixed numbers of steps at each endpoint the interior
spacings converge to independent exponentials of mean $a=e^{-t}$
(uniform spacings conditional on their sum), the exterior ones to
independent exponentials of mean one. This is uniform by the simplex
density, also with the cell count fixed. Extending by one outside
spacing $E$ changes $A$ to first order by $t-(1/a-1)E$.
Removal reverses the sign. Thus each end needs the outside partial
sums above the line of slope $q=at/(1-a)$ and the inside sums below
that line. The infinite walk probabilities are $1-q$ and $1-a$.
For the first, the supremum $W$ of the walk with increments
$q-{\rm Exp}(1)$ has finite mean by exponential tails and satisfies
$W\overset{d}=(W'+q-E)_+$ with independent copy $W'$.
Taking means gives $\Pr(W=0)=E e^{-W'-q}=1-q$.
For the second use the exponential martingale for increments
$E_a-q$ with $E_a$ exponential of mean $a$ and exponent $1/a-1$.
At first positive crossing the overshoot has the law of $E_a$, so
the crossing probability is $a$ by stopping and letting time tend to
infinity (on noncrossing the martingale is bounded by one and tends
to zero). The product per end is $B(t)$. With finitely many steps
strict inequalities have no boundary mass and imply strict loss for
every nontrivial combination of moves.

To justify passage to all rivals, condition on the witness. Interior
points are uniform in the gap and exterior points are uniform in the
rest of the cell, independently. For fixed large $C$ and small
$\eta>0$, with failure tending to zero as $M\to\infty$, every removed
prefix or suffix of $j\le r$ spacings has length within
$\eta(j+M)$ of $aj$, and each added exterior prefix of $j\le C L$
has length within $\eta(j+M)$ of $j$. Sum exponential tails and
normalise the interior exponential sample by its sum. For exterior
windows of length $O(L)$ the Poisson mass ratio is $1+o(1)$ for
$O(L)$ points. For a total $m'\ge M$ changed spacings with
$m'\le\epsilon L$, Taylor expansion of $A$ gives a loss at least
$c m'-O(\eta m'+m'^2/L)$ since $a<q<1$ uniformly.
For $\epsilon L\le m'\le C L$ and overlap with the old gap,
divide counts and lengths by $L$. The limiting rival consists of
a retained fraction of the original gap and additional rate-one
pieces. By convexity and homogeneity of deviance it has a strict
loss unless the whole gap is retained with no additions. This
is uniform by compactness away from zero length, taking $\eta$ small.
For small length, with probability tending to one all subintervals
within the cell have count bounded by $C y+C'\log L$ by binomial
tails on a unit grid. Thus $A\le C'' y+O((\log L)^2)$ for $y\ge1/2$.
For overlaps with more than $C L$ spacings changed the length is
at least $c C L$ for large $C$. On a unit grid the count differs
from length by at most $O(L+\sqrt{y\log L}+ y L/\sqrt U)$ uniformly
by the same binomial bound. The resulting $A=O(L/C+\log L)$
excludes these rivals. On disjoint intervals replace the $O(L)$
term by $O(\log L)$ since the conditional exterior rate differs from
one by $O(L/\sqrt U)$. Thus no disjoint rival matters either.
This proves the lower probability by first taking the finite-step
limit and then increasing $M$.

Sum the positive contributions by Stirling and the Riemann
substitution $r=s'/I(t)$. The factor $1-e^{-t}$ cancels. In the
same units $U'\delta e^{-s}\sqrt{s/(2\pi)}$ the lower bound is
$$
 \int_{1/2}^4 B(t)^2 I(t)^{-3/2}
          (B(t)/I(t)-1/5)\,dt-o(1)>0.25-o(1).
$$
For a rational check subdivide at $i/20$, $10\le i\le80$.
Use the left value of increasing $B$ and right value of increasing
$I$, replacing each exponential by its upper Taylor polynomial of
degree 18. For each resulting upper value $v$ of $I$ bound $\sqrt v$
by $(1+\lfloor\sqrt{10^6v}\rfloor)/1000$. The sum of the 70 lower
rectangles exceeds $253/1000$. The negative coefficient is below
$0.202$, proving (22).

#### Transferring the cell bound through global selection

With probability tending to one, apart from $O(d L^{-1/10})$
exceptions, all selected shorts in the preceding reduction are
contained in single active cells. Indeed at level $x-50\log L$
the dyadic rounding bound starting at $L^{100}$ has
$O(n L^{12-100})$ boxes, so only $o(d/L)$ disjoint exceptions
occur with high probability. For smaller lengths count anchors
within $L^{100}$ of cell boundaries by the rate mesh (now up to
$L^{100}$) and the bounded local conditioning ratio. The expected
number passing is $O((n L^{100}/U)\sqrt L\log L\,e^{-x}L^{50})=o(d/L)$.
Likewise there are at most $d L^{54}$ active cells and at most
$d/L$ cells above $x+C_1\log L$ with probability tending to one,
taking $C_1$ large. For this last use of the mesh each anchor
needs only its cell, of polynomial length in $L$. Increase the
top threshold by at most one mesh step so all retained intervals
are complete. Call cells in the retained range eligible.

Condition on all cell counts, eligibility and the observations in
ineligible cells. The eligible cells are independent. Given the
counts, eligibility probability per cell is at least
$c U e^{-x}L^{50}$ by integrating the strict-winner lower bound
used in (22) over the first unit of the range. The maximum in any
mesh interval has conditional probability at most $L^{C_2}\delta$
given eligibility, for an absolute $C_2$ independent of $P$.
Indeed the gap intensity formula above and its low-count counterpart
(with absolute Jacobian) hold up to a bounded factor for
$y\le L^{100}$ by the conditional Poisson mass ratio. At this level
$r\le C L^{100}$ and $1/|1-y/r|$ is at most polynomial in $L$.
Sum over $r$. Conditional on the mesh values, the credits in (22)
remain independent with nonnegative means.

The following counting argument prevents the fitted cuts from exploiting
the types of the winning gaps after their scores are known. For each
$k$ allow a set of at most $C dL^{-1/10}$ exceptional eligible cells,
revealing their contents also. Among at most $d L^{54}$ eligible cells
the number of such sets is at most
$\exp(O(dL^{-1/10}\log L))=\exp(o(d/\log L))$ by the binomial
coefficient bound. Use a union bound over
these sets, **before** seeing which one the fit needs. For a given
fit put into this set every eligible cell touched by an exceptional
cut, meaning an endpoint other than one of the retained shorts.
There are sufficiently few by the long-long and exceptional short
bounds. A retained short has neighbouring lengths at least $h/L$,
so it cannot share its cell with another cut.

For each of the remaining eligible cells permit either no cut or
one gap with both endpoints inside it. Represent the latter by a
collapsed cut at the cell centre, counting the missing bin towards
$k$. Require the two adjacent exterior lengths at the centre to be
in $[h/(2L),2hL]$. All other cuts must be revealed observations.
Use the original width requirement on unaffected bins. Compute the
ordinary total log likelihood of this collapsed path with every
observation of a collapsed cell assigned to the left neighbour,
and add the lower mesh value of each used maximum. All other hidden
cells lie wholly in a single bin. Thus for each feasible subset $S$
of used cells, maximising over the remaining choices gives a score
$$
 b_S+\sum_{i\in S} a_i
$$
where $a_i$ is the lower mesh value, and $b_S$ depends only on
revealed information. Feasibility is independent of the unrevealed
data: reopening a used gap moves cuts by at most $O(U/n)$ and leaves
the neighbouring lengths well above the width floor.

Here are the errors in this representation. On the interval event,
all adjacent broad heights, also after shifting and reallocating
$O(U)$ observations, differ from $f$ at the centre by $O(hL)$.
Writing the broad score as $r\log(r/(n l))$ for physical length $l$,
the first derivatives in count and length are $1+\log\hat f$ and
$-n\hat f$. Thus reopening a short of count $r$ and mass length $y$
changes the sum on its two neighbours by
$-r(1+\log f_{\rm centre})+y+O(UhL)$.
This follows by integration along the segment of lengths and counts,
including when both ends of a broad bin move. Adding the short score
leaves $A+O(UhL)$. Consequently the actual fit uses only gaps within
$n^{-1/5}$ of their cell maximum on these cells: replacing one
gap costs $O(UhL)=o(n^{-1/5})$ in the error. And its subset has
proxy score within $C k\delta$ of the maximum, since every proxy
competitor can be opened at its cell maxima. The bounds on unrevealed
data used here hold on the original good event. No conditioning on
that event is needed for the probability argument.

We give the subset count explicitly. Generate each independent mesh
value by its quantile on an independent uniform coordinate. Except
with probability at most $\exp(-c d/\log L)$, at most $m=d/\log^2 L$
of these coordinates are within $L^{-100}$ of either endpoint.
Indeed their expected number is at most $\mu=2d L^{-46}$, so the
binomial tail is at most $(e\mu/m)^m$. This suffices even after
summing over the exceptional sets above and all $k\le n$, since
$\log n=o(d/\log L)$.
On this event the expected number of subsets within
$Ck\delta$ of optimality, counting zero off the event, is
$\exp(o(d))$. To see this, for each such subset separately map the
uniform cube by
$$
 v_i\mapsto (1-\eta)v_i+\eta\,1_{\{i\in S\}},\qquad\eta=L^{-100}.
$$
The inverse volume factor is at most $(1-\eta)^{-dL^{54}}=\exp(o(d))$.
Every differing coordinate moves in favour of $S$ against any
competitor. Except for the endpoint coordinates, the change in the
mesh value is at least $L^{-200-C_2}/2$, by the atom bound and
$\delta=L^{-P}$ with $P>C_2+300$. Hence at the image point every
maximiser differs from $S$ in at most $2d/\log^2 L$ places.
A Hamming ball of this radius in $dL^{54}$ positions has size
$\exp(o(d))$. This bounds the multiplicity of the images and proves
the expectation claim by change of variables.

For any fixed $\epsilon>0$, conditional on all mesh values and the
auxiliary uniforms, Hoeffding bounds the probability of total credit
below $-\epsilon |S|$ for a particular subset by
$\exp(-c_\epsilon |S|)$. Here $|S|=(z/2+O(L^{-1/10}))d$
for the actual subset and is bounded below by a positive multiple
of $d$. Sum over the near-optimal subsets using the expectation
bound, over exceptional sets and over counts. The endpoint exception
above can be discarded separately for each exceptional set. Thus
with probability tending to one the fitted subsets have average
credit at least $-\epsilon$, simultaneously. This argument uses
independence only **before** choosing the subset.

It follows that for $z\ge2u_0$, on the small loss range,
$$
 D/T\ge G(z/2)+(1/5-\epsilon)(z/2)-o(1).
$$
Here each retained gain is at least $x-50\log L$ and $z=O(\log L)$.
The minimum over $v>0$ of $G(v)+p v$ is $3g_0 p^{2/3}$.
Since $1/5>3^{-3/2}$, take $\epsilon$ small to get a strict gap
above $g_0$. Together with the earlier bounded-count comparison this
proves the full count oracle claim.

### Removing the count cap

**Computer-assisted.** For the same linear density and observation-cut
experiment at $w=1/n$, the maximiser of log likelihood minus $p(k)$
over **all feasible counts** has
$$
 \hat k/d\longrightarrow u_0\ \text{in probability},\qquad
 E\,{\rm KL}(f\Vert\hat f_{\hat k})\sim
 E\min_k{\rm KL}(f\Vert\hat f_k)\sim g_0 (x/n)^{2/3}.
$$
This uses the irregular arm with coefficient one. It does not cover
the combined procedure, a greedy shortlist, or the real-cut experiment
with smoothing. The numerical inequalities below use Arb interval
arithmetic outside Lean. An AI referee checked the argument and
reran the certificate. No human has read this.

It suffices to exclude $k>n^{.95}$ except with probability
$O(n^{-10})$. The width floor and the minimum density
ensure that every interior bin has $y\ge1/2$.
For independent mean-one exponentials with partial sums $Y_r$ define
$$
 W_q=\sup_{r\ge1:\,Y_r\ge1/2}(A(r,Y_r)-r/q)_+ .
$$
Take $q=n/k$, $t=\log(q-1)$. For $t\ge1$ and an independent copy
$W'_q$, the needed numerical bound is
$$
 \frac q2 E(W_q+W'_q-2t)_+ < .99 .                         \tag{23a}
$$

**Applying the bound.** Use a rate-one Poisson process from zero,
conditioning on the total as before. For an internal cut between two
interior bins, charge half of each adjacent reward after deducting its
count divided by $q$. The charge is at most $t$ plus half the
positive part in (23a), scanning spacings left and right from this
cut. Sum the latter nonnegative excess over **all** observation
indices, regardless of selection. Boundary bins and missed halves
cost $O(L)$ by the interval event. This gives simultaneously
$$
 \sum A\le k(1+t+.995)+O(L).
$$
Indeed for this comparison truncate each scan to $r\le n^{.1}$
and height $C L$, sufficient since $q\le n^{.05}$ and $A\le CL$
on all actual bins. Extend the independent exponential sequence
at either end if necessary. Each fixed index uses two independent
walks before conditioning. Split indices by residue modulo
$2\lceil n^{.1}\rceil+1$ and apply Hoeffding within each class.
A total deviation $.005k$ has failure smaller than every inverse
power even after summing over counts and conditioning. By Stirling,
$$
 p(k)\ge k[1+t+q\log(q/(q-1))]-O(L)
       \ge k(2+t)-O(L).
$$
For larger $k$ with $k/n\ge 1/(1+e)$, use the log-sum inequality
to split all but the final bin into single spacings. Their total
$A$ is bounded above by the sum of $A(1,E_i)=E_i-1-\log E_i$ on
the first $n$ exponentials. This has mean per point Euler's constant
below $.58$ and an exponential upper tail at $.65n$. The final bin
costs $O(L)$. The penalty divided by $n$ exceeds $.8$ eventually
by concavity of binary entropy plus the count fraction, checking
both endpoints. In both cases the bound $-B-X\le Cn^{1/3}$ and
the trial of cost $O(T)$ exclude the counts. The capped result now
applies with $K=\lfloor n^{.95}\rfloor$, since even on the exceptional
set forward loss is bounded by $O(L)$ per observation.

#### Certificate for the two scans

Write $F(s)=\Pr(W_q\ge s)$ for $s>0$ and set $F(0)=1$.
By splitting the excess according to whether each summand exceeds
$2t$, or directly by integration,
$$
 \tfrac12 E(W_q+W'_q-2t)_+
 =\int_{2t}^\infty F(s)\,ds+
   \tfrac12\int_0^{2t}F(s)F(2t-s)\,ds .
$$
For $t\ge26$ use geometric blocks $a\le r\le1.1a$ starting at
$a=1$ (real endpoints). If $A\ge s+r/q$, then $A/r\ge
(s+a/q)/(1.1a)$. Use the exponential likelihood martingale from
the endpoint scan at each of the two rates optimal for this last
per-spacing deviance: if $z-1-\log z$ equals the latter, the rate
is $1/z$. Beyond the corresponding boundary the log martingale is
at least $(s+a/q)/1.1$. Sum Ville's bound over sides and blocks.
The decreasing sum of $\exp(-a/(1.1q))$ is at most
$1+(\log(1.1q)+1)/\log(1.1)$ by integral comparison. Thus
$F(s)\le 25(t+1)e^{-s/1.1}$. Substitution gives an upper bound
$$
 q e^{-2t/1.1}[27.5(t+1)+625t(t+1)^2]<.02
$$
for (23a), decreasing from $t=26$.

For $1\le t\le26$ run [rmg_bound.py](../sim/lscount/rmg_bound.py)
with Python 3 and python-flint 0.9.0. All 114 interval checks pass.
The largest certified bound is below $.798$.
Here are the details of the certificate.

* For $t\in[t_0,t_0+\delta]$ use $Q=1+\exp(t_0+\delta)$ for $q$
  everywhere and $t_0$ in the threshold, by monotonicity.
  Use $\delta=1/10$ up to 9 and $1/2$ thereafter.
  Bound each integral by rectangles of width $\delta$, using the
  smaller argument for **each** tail factor. Stop the first integral
  at $2t_0+10$. The remaining integral is at most
  $2Q e^{-2t_0-10}$ by summing the fixed-rank gamma Chernoff bounds.
* At positive mesh level $s$ let $l_r<r<u_r$ solve
  $A(r,y)=s+r/Q$. Both increase. The lower boundary is convex and
  the upper concave by convexity of the deviance sublevel region
  after subtracting $r/Q$. Through rank 32 sum upper crossings from
  below the previous boundary. The probabilities are
  $e^{-u_r}u_{r-1}^{r-1}/(r-1)!$ (at one use $e^{-u_1}$).
  For lower crossings start at the first $l_r\ge1/2$, allowing
  **all** $Y_r\le l_r$ from then on. At that first rank use
  $G_r(l_r)$, where $G_r$ is the unit-rate gamma CDF of shape $r$.
  At subsequent ranks the probability of crossing from above is
  $G_r(l_r)-G_{r-1}(l_{r-1})+e^{-l_r}l_{r-1}^{r-1}/(r-1)!$.
  These formulas integrate the last exponential. They overcount
  repeated crossings, which is harmless.
* Thereafter take blocks $r$ to $2r$ doubling from 32. For either
  boundary the chord through its values at these ranks is easier
  to cross. Write $y$ for its initial value, $c$ for its slope
  and choose the nontrivial solution $\lambda$ of
  $\log\lambda=(\lambda-1)c$. It exceeds one on the lower side
  and is below one on the upper. The martingale
  $\lambda^j e^{(1-\lambda)Y_j}$ is constant on the chord.
  Starting at rank $r$ on the safe side, the crossing bound is
  $\exp((\lambda-1)y-r\log\lambda)$ times
  $1-G_r(\lambda y)$ on the lower side or $\lambda G_r(\lambda y)$
  on the upper. Indeed integrate the initial martingale over the
  safe half-line by changing rate. At the first upper crossing the
  memoryless exponential overshoot multiplies the expected stopped
  value there by $1/\lambda$. For $r>4096$ simply bound the factors
  by one. On either side also take the smaller of this and the
  geometric block bound $e^{-(s+r/Q)/2}$ above.
* Stop once $r/Q>80$. Remaining ranks contribute at most
  $2Qe^{-s-80}$ by fixed-rank tails. The code uses outward bounds
  for the gamma probabilities and checks the final inequality before
  converting any result to text.

### RMG and perfect optimism

**Paper.** RMG overcharges for optimism at the critical count. Keep
the [observation-cut experiment](#the-rmg-penalty-at-one-over-n)
with $f(t)=1/2+t$, $w=1/n$ and exact likelihood fits. Use total
negative log likelihood throughout. Write
$$
 \ell(g)=\sum_{i=1}^n\log g(X_i),\qquad
 C_n(k)=E[\ell(\hat f_k)-nP\log\hat f_k].
$$
This is $n$ times the [perfect CIC correction](count-optimism.md#definition-and-a-sufficient-condition-for-cic-attainment).
For a fixed index unavailable on a sample use the uniform density
there to define this expectation only. Conditioning on feasibility
gives the same asymptotics below for deterministic counts.
No human has read this comparison.

**Lean.** For every $c>0$ the ratio $C_n(k)/p(k)$ is positive for large
$n$ and tends to zero uniformly in $cd\le k\le u_0d$
([`rmg_exceeds`](../lean/RmgGap/Main.lean)). Here $u_0=(2b)^{1/3}$ and
$b=(\int_0^1 f^{-1/3})^3/24$, which is the $b$ of
[the penalty](#the-rmg-penalty-at-one-over-n). The proof checks the
argument below for $k\le u_0d$ and found no error in it. Four steps differ.

* The best deterministic grid is the trial. Its bias is at most
  $b/k^2(1+9/k^2)$ ([`optimal_upper`](../lean/RmgGap/Shares.lean)).
  Bins that nearly cover $[0,1]$ have a bias of at least $b/k^2$ up to a
  small relative error ([`bias_lower`](../lean/RmgGap/Shares.lean)).
  Both use the exact bias of one bin.
* The centred sum $X$ is bounded bin by bin. On a grid it has a Gaussian
  tail ([`wobble_tail`](../lean/RmgGap/Noise.lean)), and all but few long
  bins have a value of at most $(\log n)^{3/4}$.
* The number of short bins is not estimated in the mean. Its square is
  bounded by the shortfall of the training gain on each sample, and only
  the mean gain is needed ([`good_trade`](../lean/RmgGap/Trade.lean)).
* The scans fail with probability at most $4/(\log n)^4$. The bound of
  order $k\log^2n$ for all fits covers these samples.

Lean does not prove the explicit rate below, the statements for
$k>u_0d$, or those for the selected count.

Fix $0<c<u_0<M<\infty$. Uniformly for $z=k/d\in[c,M]$,
$$
 \frac{|C_n(k)|}{T}
 \le C_M\log L\,\{(z-u_0)_+ + L^{-1/6}\},
 \qquad
 \frac{p(k)}{T}=z+O(\log L/L),
$$
where the constant may also depend on $c$. In particular for
$k=\lfloor zd\rfloor$ with fixed $0<z\le u_0$,
$$
 \frac{C_n(k)}{p(k)}\to0,\qquad
 \frac{p(k)-C_n(k)}{T}\to z.
$$
Taking two distinct such $z$ shows that even differences of penalties
disagree to first order. At $z=u_0$ the discrepancy is asymptotic to
twice the leading total forward KL loss $g_0 T$. The conclusion is
about values on the count curve. It gives no estimate of the
one-bin increment of $C_n$.

**Proof.** Subtract the mean-zero term $\ell(f)-nP\log f$ inside
the expectation. The resulting variable is the training gain over
truth plus $D$, exactly
$$
 \ell(\hat f_k)-\ell(f)+D_k=\sum_I(A_I+J_I)-X_k .
$$
In particular the projection bias cancels. All terms on the left
are bounded in absolute value by $O(nL)$ since occupied heights
lie between $1/n$ and $n$. Work on the simultaneous good event of
[the endpoint scans](#a-scan-on-observation-endpoints), including
maximum spacing $O(L/n)$, of failure probability $O(n^{-10})$.
All counts in the displayed range are feasible there. Indeed round
the $k$-bin population trial with equal $\int_I a^{1/3}$ to nearby
observations. Its widths are comparable to $h$ uniformly before
and after rounding. By [the bias expansion](#long-bins-at-the-critical-price)
and the cross term bound its training gain divided by $T$ is at
least $-G(z)-O(L^{-1/3})$.

The exact fit does at least as well. The single scan gives
$\sum A=O(T)$, so $-B-X\le-B/2+O(n^{1/3})$ gives $B=O(T)$
and hence $|X|/T=O(L^{-1/3})$. Write $u d$ for its number of
long bins. The long and single scans respectively give
$$
 \sum A/T\le z-u+O(\log L/L).
$$
Indeed long bins contribute $O(d\log L)$ and each short bin is
allowed $x+C\log L$ apart from the controlled total excess.
As in the bias expansion, $u$ is bounded away from zero and
$B/T\ge G(u)-O(L^{-8})$. Comparing training gains therefore yields
$$
 F(u)\le F(z)+O(L^{-1/3}),\qquad F(v)=G(v)+v .
$$
Here $u\le z$, $F'(u_0)=0$ and $F''$ is bounded above and away
from zero on the compact range in use. For $z\le u_0$ expand at
$z$, where $F'(z)(u-z)\ge0$. For $z>u_0$ compare both sides with
$F(u_0)$ by Taylor expansion. In either case
$$
 0\le z-u\le C\{(z-u_0)_++L^{-1/6}\}.
$$
Thus $J\le C\log L\,A$ gives the claimed bound on taking expectations,
with negligible cost for failure of the event. The penalty expansion
is Stirling's formula. Finally $B/T\to G(u_0)$ at the critical count
by the trial comparison and Jensen, and $\sum J/T\to0$ in mean there.
This also gives the stated loss comparison directly.

**Paper.** For fixed $z>u_0$ and $k=\lfloor zd\rfloor$ the
correction is already of order at least $T$. More precisely,
$$
 \liminf C_n(k)/T\ \ge
 \begin{cases}
 z-u_0,&u_0<z\le 2u_0,\\
 z/2-G(z/2)+g_0,&z>2u_0 .
 \end{cases}
$$
Indeed the inserted-spacing trial in [the critical price argument](#long-bins-at-the-critical-price)
gives training gain at least $(z-u_0-g_0-o(1))T$ in the first
range. In the second use [the alternating trial](#reducing-the-range-of-counts).
These lower bounds hold in expectation too. On the good event the
rounded broad trial bounds the gain below by $-O(T)$ even if a
spacing trial fails, and off it the $O(nL)$ bound suffices.
Add $E D_k\ge(g_0-o(1))T$ by [the all-count oracle](#the-count-oracle-beyond-twice-the-critical-count),
allowing negligible cost for infeasibility. This argument does
not identify the exact leading correction above $u_0$.

**Paper.** For the capped RMG winner of [the observation-cut theorem](#the-rmg-penalty-at-one-over-n),
$$
 \frac{C_n(\hat k)}T\to0,\qquad
 \frac{p(\hat k)}T\to u_0\qquad\text{in }L^1.
$$
Here one evaluates a deterministic mean correction at a random
index. This is distinct from taking the optimism of the whole
selection procedure. The latter also satisfies
$E[\ell(\hat f_{\hat k})-nP\log\hat f_{\hat k}]=o(T)$.

**Computer-assisted.** The same limits hold
for the uncapped winner by [the count exclusion](#removing-the-count-cap).
The lower bound and these corollaries are unrefereed and no human has read them.

Indeed on the good event $c\le\hat k/d\le M$ for suitable constants,
and its long count divided by $d$ is $u_0+O(L^{-1/6})$.
[The two-sided test](#why-most-cuts-carry-no-short-bin) bounds the
expected number of short bins on this event by
$O(d L^{-1/10}\log^4 L)$ including the discarded cases.
Hence even after multiplying by $\log L$ the expected positive
excess of $\hat k/d$ over $u_0$ on this event vanishes. Apply the
uniform bound, paying $O(nL)$ on an event of probability $O(n^{-10})$.
For the selection procedure itself use the centred identity
$\sum_I(A_I+J_I)-X_{\hat k}$ before taking expectations. The bound
by $C T\log L\,\{(\hat k/d-u_0)_++L^{-1/6}\}$ in the uniform proof
holds pathwise on the good event, so the same argument applies.
The uncapped exclusion adds only the same failure cost.

### A pilot correction with a smaller RMG penalty

**Paper.** Even an $n$-dependent multiplier common to all counts
cannot match perfect optimism on a range straddling $u_0 d$.
The [preceding comparison](#rmg-and-perfect-optimism) forces it
to vanish below the transition and stay bounded away from zero
above it. This obstruction is unrefereed. No human has read it.

**Lean.** A sample-dependent correction matches perfect optimism
**in expectation, in relative error**. Take iid observations with
$f(x)=1/2+x$ on $[0,1]$, observation cuts, width $1/n$ and
exact fits. Fit a line by setting
$$
 \hat s=[12(\bar X-1/2)]_{-3/2}^{3/2},\qquad
 q(t)=1+\hat s(t-1/2),\qquad Q(dt)=q(t)\,dt,
$$
where brackets denote clipping. For $n\ge3$ use the total penalty
$$
 \boxed{\quad \widehat C_k=\frac{p(k)}{\log n}
      +n(P_n-Q)\log(\hat f_k/q).\quad}
$$
Minimise $-\ell(\hat f_k)+\widehat C_k$ over the original feasible
list. Equivalently minimise $-nQ\log\hat f_k+p(k)/\log n$.
The reference $\log q$ removes a common fluctuation in the penalty.
Only for expectations at unavailable indices set $\widehat C_k=0$.
[Reference scorer](../sim/linear_time/fit.py) function
<code>rmg_cic_scores</code> uses the left allocation at observations.

For any fixed $0<c<M<\infty$ and $d=(n/(\frac23\log n))^{1/3}$,
$C_n(k)>0$ eventually throughout the window and
$$
 \sup_{cd\le k\le Md}
 \left|\frac{E\widehat C_k}{C_n(k)}-1\right|\to0 .
$$
The [formal theorem](../lean/HistogramAIC/LikelihoodSnap.lean)
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.perfect_equivalence</code>
uses $n=m+1$ and $k=j+1$. It takes no comparison hypotheses.
Build with <code>lake build HistogramAIC.LikelihoodSnap</code>.
The expectation is taken before the absolute value. The
[one-sample ratio result](#consistency-of-the-random-correction)
below needs a separate concentration argument.
The [attainment theorem](#trading-cuts-for-a-long-gap) covers the
selected count over the full list. No human has read this proof.

#### A lower bound on perfect optimism

**Lean.** The key lower bound for relative error compares training
gain and forward KL using the same deterministic grid. Write
$R_n(k)=E D_k$, $G_n(k)=E[\ell(\hat f_k)-\ell(f)]$ with the
uniform fallback. The exact identity $C_n(k)=G_n(k)+R_n(k)$
is <code>Mean.perfect_eq</code>. No human has read this proof.

**Lean.** An [exact population grid](../lean/HistogramAIC/LikelihoodGrid.lean)
gives a deterministic alternative to matching leading terms.
For $f(x)=1/2+x$ the population Poisson score is maximised on
each fixed bin by its average density. Among $k\ge1$ consecutive
bins on $[0,1]$ the profiled score has a maximiser by compactness
when repeated cuts are allowed. Every maximiser has widths
$1/(3k)\le w_i\le3/k$. For $k\ge6$ its log height jumps sum
to at least $1/3$. See <code>Mean.Grid.exists_optimal</code>,
<code>Mean.Grid.Optimal.bounds</code> and
<code>Mean.Grid.Optimal.total_gamma</code> in the likelihood search
namespace.

Indeed, let $a,b$ be the adjacent heights at $t$. Moving just
this cut with heights fixed cannot increase the score. Its two
one-sided inequalities give $f(t)(\log b-\log a)=b-a$.
When one width is zero, the missing inequality follows from
$\log v\le v-1$. For $a<b$, the logarithmic mean lies between
the harmonic and arithmetic means, so
$$
 2ab\le(a+b)f(t),\qquad 2f(t)\le a+b .
$$
Substitute $a=f(t)-w_i/2$ and $b=f(t)+w_{i+1}/2$.
The widths are nondecreasing and width divided by height is
nonincreasing. These inequalities also hold when $a=b$, in
which case both widths vanish. The largest width is therefore
at most three times the smallest. Since the widths sum to one,
all are positive. The log jumps telescope between the first
and last heights.

**Lean.** Let $B_k$ be the difference between the population
Poisson score of the truth and that of this optimal grid, per
observation. The [population comparison](../lean/HistogramAIC/LikelihoodBias.lean)
gives
$$
 n B_k\le R_n(k),\qquad B_k\le 2/k^2,\qquad
 E[\mathrm{base}]=-n B_k .
$$
Here $\mathrm{base}$ is the empirical Poisson score of the fixed
grid at population heights minus the empirical score of the truth.
See <code>Mean.Grid.Optimal.risk_lower</code>,
<code>Mean.Grid.Optimal.bias_upper</code> and
<code>Mean.Grid.Ok.base_mean</code>. On each fitted bin the
population average improves the population score. The optimal
grid improves it further. The uniform fallback is also covered
since the constant height one is available on every population
grid. For the upper bound, on a bin of width $w$ with mean height
$g$ the deviance $f\log(f/g)-f+g$ is at most $2(f-g)^2\le2w^2$.
Compare with $k$ equal bins. The expectation identity follows
by integrating the count in each deterministic bin.

**Lean.** Use Poisson scores $\ell(g)-n\int g+n$, so heights may
be held fixed during the moves. At each deterministic cut $t$
let $J$ be the right height minus the left height and $\gamma\ge0$
the corresponding difference in log heights. Keep the cut or move
it a distance $u$ left or right. For $[t-u,t+u]\subset[0,1]$,
$0<u\le1/4$, $nu\ge2$ and $nu^3\le2^{-21}$, let
$$
 V_t=\max\{0,nuJ-\gamma N_{(t,t+u]},-nuJ+\gamma N_{(t-u,t]}\}.
$$
The [movement proof](../lean/HistogramAIC/LikelihoodMove.lean)
gives
$$
 E\sum_t V_t\ \ge\ \frac{\sqrt{nu/2}}{1024}\sum_t\gamma_t .
$$
See <code>Mean.grid_gain</code> in the likelihood search namespace.
This expectation needs no independence between decisions. Disjoint
windows will be needed to realise the gains simultaneously.

For either window of mass $p$, $1\le np$ and $p\le1/2$. Its
centred count $Y$ has $EY^2\ge np/2$ and
$EY^4\le144(1+np)^2$ by the
[fourth moment bound](../lean/SharpCount/UpsLimitLoss.lean).
With $s=\sqrt{np}$, split at $|Y|=64s$ to get
$s^2Y^2\le64s^3|Y|+Y^4/4096$. Hence $E|Y|\ge s/256$
and $E(\pm Y)_+\ge s/512$. Use the right move when
$J\ge\gamma f(t)$ and the left move otherwise. Integrating the
linear density gives mean gain at least $-\gamma nu^2/2$ before
taking the positive part. The restriction on $nu^3$ ensures
$1024nu^2\le\sqrt{np}$, which leaves the stated gain.

**Lean.** Take $u=2^{-7}n^{-1/3}$ on the population-optimal grid.
For $cd\le k\le Md$ the [window proof](../lean/HistogramAIC/LikelihoodBias.lean)
<code>Mean.Grid.comparison</code> uses $k\ge6$ and $6u\le1/(3k)$
eventually, so the move windows are disjoint. Since
$\sqrt{nu/2}=n^{1/3}/16$, the gain before snapping is at least
$n^{1/3}/(3\cdot16\cdot1024)$ in expectation.

**Lean.** The [snapping proof](../lean/HistogramAIC/LikelihoodSnap.lean)
uses any observation in $(z-v,z]$ for the chosen position $z$,
where $H=2+\log n$ and $v=8H/n$. Shifting a cut left assigns
crossed observations to the higher bin. The log likelihood can
only increase, and the Poisson integral costs at most $nvJ$ at
a jump $J$. These jumps sum to at most one. Since $v\le u$
eventually and each original width is at least $6u$, the snapped
widths are at least $2u\ge1/n$. Each internal right endpoint
occupies its bin. An observation in $(1-v,1]$ occupies the last.
Refitting heights can only improve the Poisson score.

Require a hit for each of the three possible positions of every
cut and for the endpoint 1. Each window has mass at least $v/2$,
so the probability that any window is empty is at most
$4n\exp(-nv/2)\le4/n^3$. On failure, including infeasibility,
the crude score difference is at most $10n^2 H$. Thus
<code>Mean.Grid.expected_cost</code> bounds the expected cost by
$8H+40H/n\le48H$. Eventually this is below half the guaranteed
gain. The resulting <code>Mean.Grid.snap</code> and
<code>Mean.Grid.comparison</code> give
$$
 G_n(k)\ge E\sum_t V_t-nB_k-\delta n^{1/3}
 \ge \delta n^{1/3}-nB_k,\qquad
 \delta=1/(3\cdot16\cdot2048).
$$

#### Pilot error and selection

**Lean.** The [mean error bound](../lean/HistogramAIC/LikelihoodOptimism.lean)
uses the actual same-sample pilot, including its reference term.
Let $H=2+\log n$, $R_n(k)=E D_k$ with the uniform fallback and
$\pi_n(k)$ the probability the count is unavailable. For the linear
law, $w=1/n$, $\log n\ge1$, $1\le k\le n$ and $\epsilon>0$,
$$
 |E\widehat C_k-C_n(k)|\le 29k+\epsilon R_n(k)
    +22H/\epsilon+89+2nH\pi_n(k).
$$
See <code>Mean.mean_error</code> in
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search</code>.
The argument $j$ counts cuts, so $k=j+1$. The declaration
<code>Mean.perfect_raw</code> identifies the centred expectation
with the original training minus population log likelihood.
The estimate is zero on infeasibility.

For $e=\hat s-1$, set $u(x)=(x-1/2)/f(x)$ and $S=\sum_i u(X_i)$.
Then $q/f=1+eu\ge1/6$, $Pu=0$, $ES^2\le n$ and $Ee^2\le11/n$.
Bounding the log remainders on this range gives
$|n(P_n-Q)\log(q/f)|\le8ne^2+S^2/n$ in <code>Mean.ref_bound</code>.
This accounts for the constant 89. Apply the pilot inequality below
to the fitted log ratio and the reduced price bound to the count.
On infeasibility the centred gap costs at most $2nH$.

The declaration <code>Mean.missing_rate</code> gives constants
$\rho>0$ and $C\ge0$ with $\pi_n(k)\le C/n$ eventually for all
$k-1\le\rho n$. On the [block event](#trading-cuts-for-a-long-gap)
at $A=1$, take the left endpoints of successive isolated gaps
until there are enough cuts. Their spacing and the margins ensure
valid width, and the last bin contains an observation.

**Lean.** The [uniform transfer](../lean/HistogramAIC/LikelihoodMean.lean)
uses <code>Mean.MovingGain</code>, proved by
<code>Mean.moving_of_grid</code> from the preceding grid comparison.
The common benchmark $nB_k$ is at most $KHk$ with $K=2/c^3$
since $k\ge cd$.
The exact identity $C_n(k)=G_n(k)+R_n(k)$ gives both
$C_n(k)\ge\delta n^{1/3}$ and $R_n(k)\le C_n(k)+KHk$.
Taking $\epsilon=1/H$ above gives
$$
 |E\widehat C_k-C_n(k)|\le(29+K)k+C_n(k)/H+(111+2C)H^2 .
$$
Since $k+H^2=o(n^{1/3})$ uniformly, <code>Mean.equivalence</code>
gives $E\widehat C_k/C_n(k)\to1$ uniformly on the window. This
route avoids a scan bound on $D_k$.

**Paper.** The following stronger event bounds also control the
realised error. This argument is unrefereed. No human has read it.

Write $e=\hat s-1$, so $E e^2=O(1/n)$ and $|e|\le C\sqrt{L/n}$
except with probability $O(n^{-10})$. For every occupied fit $g$
put $D(g)=nP\log(f/g)$. Then
$$
 P\log^2(g/f)\le C L\,D(g)/n .
$$
Indeed $|\log(g/f)|\le C L$ and
$\log^2 v\le C L(v-1-\log v)$ in this range, with $P(g/f)=1$.
Consequently $|n(P-Q)\log(g/f)|\le C|e|\sqrt{nL D(g)}$.
Also $|n(P_n-Q)\log(q/f)|=O(L)$ on the good event, by expanding
the log to first order in $e$ and applying Hoeffding to the single
bounded function $(t-1/2)/f(t)$.

On the compact count range the preceding scan proof gives
$D_k=O(T\log L)$ on that event. Subtract
$n(P_n-P)\log(\hat f_k/f)$ from the proposed correction. The
difference is bounded uniformly there by
$$
 O(d+L\sqrt{T\log L}+L)=o(n^{1/3}).
$$
Everywhere the quantities are $O(nL)$. The subtracted variable has
mean $C_n(k)$, proving the first limit. This also controls error
against the centred **realised** gap, which can itself fluctuate.

For selection compare with $j=\lfloor u_0d\rfloor$. On the good
event subtract a common constant so the criterion becomes
$$
 D_k+n(P-Q)\log(\hat f_k/f)+p(k)/L .
$$
The absolute middle term is bounded by
$C L\sqrt{D_k}\le D_k/L+C'L^3$ simultaneously over the whole
list. Drop the nonnegative price at the winner. Since $p(j)/L=O(d)$,
$E D_j\sim g_0T$ and failure costs $O(nL)n^{-10}$, we get
$E D_{\tilde k}\le g_0 T+o(T)$. The reverse comparison follows
from [unrestricted hindsight](#the-count-oracle-beyond-twice-the-critical-count).

#### A finite-sample comparison in Lean

**Lean.** The [formal proof](../lean/HistogramAIC/LikelihoodPilot.lean)
works per observation. Write $P$ for the true probability law,
$v=g/f$, $r=q/f$ and $K(g)=-P\log v$. For each candidate assume
$v>0$ almost surely, $Pv=1$, and integrability of $v,\log v,r\log v$.
Take $H\ge2$ with $\log v\ge-H$ and $|1-r|\le\delta$ almost surely.
For any $\epsilon>0$ the pilot error satisfies
$$
 |P\log v-P(r\log v)|\le\epsilon K(g)+2H\delta^2/\epsilon .
$$
The proof bounds $\log^2 v$ by $8H(v-1-\log v)$ and integrates
Young's inequality. This controls errors for a pilot and candidate
chosen together on the same sample.

Give candidate $g$ any extra price $\rho_g$ per observation. If its
corrected score beats or ties candidate $j$ and $\rho_g\ge0$, then
$$
 \boxed{(1-\epsilon)K(g)\le
 (1+\epsilon)K(j)+\rho_j+4H\delta^2/\epsilon.}
$$
Only this pairwise comparison is required. The correction uses the
empirical and pilot averages of $\log(g/q)$ plus $\rho_g$.
The declarations in namespace
<code>OracleCount.HistogramAIC.LikelihoodPilot</code> are
<code>log_sq_le</code>, <code>pilot_error</code>,
<code>score_iff</code> and <code>oracle_bound</code>.
<code>correction_error</code> bounds the error relative to
$(P_n-P)\log v$ by the pilot error bound plus
$|\rho_g|+|(P_n-Q)\log r|$.

**Lean.** <code>linear_pilot</code> and
<code>slope_sq</code> give the pointwise bounds
$\delta=|\hat s-1|$ and $\delta^2\le144(\bar X-7/12)^2$.
In the [iid linear experiment](../lean/HistogramAIC/LikelihoodLinear.lean),
<code>centered_mean</code> and <code>centered_second</code>
integrate the centred variable and its square against the density.
For $n>0$, <code>mean_square</code> and <code>iid_slope_mse</code>
then give
$$
 E(\bar X-7/12)^2=11/(144n),\qquad E\delta^2\le11/n .
$$

**Lean, conditional.** <code>mean_relative_error</code>
converts an integrable error envelope and a positive lower bound
on mean optimism into a relative bias bound. <code>mean_bound</code>
integrates the risk comparison and <code>attainment</code> gives
the ratio limit assuming a sharp trial, positive oracle, vanishing
slack and negligible relative remainder.

**Lean.** For [occupied histograms](../lean/HistogramAIC/LikelihoodOccupied.lean),
<code>fromSample</code> takes a partition of $(0,1]$ into right-closed
bins of width at least $1/n$, observations in $(0,1]$, and a witness
observation in each bin. <code>count_total</code> proves that the
counts sum to $n$. <code>Occupied.fit</code> verifies the hypotheses
above, including normalization and integrability. In particular
$1/n\le g\le n$ on $(0,1]$, so $H=2+\log n$ suffices.

For $n>0$, let $a$ and $b$ be any two rules returning such occupied
histograms and prices per observation. Their counts may differ and
depend on the full sample. Assume integrable forward losses and
integrable comparator price. If $\rho_a\ge0$ and the score
$-Q\log(g/f)+\rho$ of $a$ is at most that of $b$ almost surely,
<code>iid_oracle</code> gives, for every $\epsilon>0$,
$$
 (1-\epsilon)E K(g_a)\le (1+\epsilon)E K(g_b)+E\rho_b+
 \frac{44(2+\log n)}{\epsilon n}.
$$
This includes selection using the same sample as the clipped pilot.

**Paper.** Use $\epsilon=1/L$ and $\rho_j=p(j)/(nL)$. On multiplying
the bound by $n$, the mean pilot remainder is at most $44HL$.
Take the critical count on feasibility and the one-bin trial
otherwise. The fallback costs $O(n)$ with probability $O(n^{-10})$.
Thus the mean pilot remainder is $O(L^2)$ and the trial price
is $O(d)$, both negligible beside $T$. This gives another route
to the selection limit. No human has read this argument.

#### Exact selection and hindsight in Lean

**Lean.** The [search module](../lean/HistogramAIC/LikelihoodSearch.lean)
constructs the list, selects a count and compares its expected KL
to hindsight. Build with <code>lake build HistogramAIC.LikelihoodSearch</code>.
Declarations here are in
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search</code>.

For $n>0$ index the list by $i=0,\ldots,n-1$, requesting $i+1$ bins.
A cut vector is a map from $i$ labels to the $n$ observation indices.
The width test orders the cuts. The bins must cover $(0,1]$ and
contain observations, including the last bin. Thus the sample
maximum cannot serve as a cut. Conversely every admissible list of
observation cuts can be specified by its labels. There are at most
$n$ occupied bins.

* <code>finite_min</code> breaks ties by the first minimiser in a
  fixed enumeration. <code>exact_mle</code> and <code>entry_exact</code>
  maximise the sum of log fitted heights over valid vectors for the
  given count. The cost is minus the exponential of the log likelihood
  on valid vectors and zero elsewhere. This is an existence proof
  over real numbers, not a floating-point algorithm.
* <code>fallback</code> duplicates the one-bin fit at its own price
  when a count is unavailable. <code>valid_one</code> covers samples
  in $(0,1]$. <code>meas_selected_count</code> and
  <code>meas_selected_hist</code> give measurability of the returned
  count and joint measurability of the density in sample and location.
* <code>wins</code> compares pilot scores. The true density inside
  $\log(g/f)$ only adds a common term. <code>best_le</code> compares
  true losses on the same list. <code>search_oracle</code> proves the
  preceding expected inequality for the selected fit against **any**
  measurable index and nonnegative count price, including the
  integrability checks. <code>reduced_oracle</code> uses
  $\rho_k=p(k)/(n\log n)$ and charges the price of the hindsight fit.
  <code>unpriced_oracle</code> sets all prices to zero.

**Lean, conditional.** Let $H_n$ be the expected minimum forward KL
per observation on this list. For the pilot alone,
<code>unpriced_attainment</code> proves that the selected expected
loss divided by $H_n$ tends to one if $H_n$ is eventually positive
and $(2+\log n)/(nH_n)\to0$. In the inequality take
$\epsilon=\sqrt{(2+\log n)/(nH_n)}$. Both the slack and the
remainder divided by $H_n$ then vanish.

The next section discharges both rate hypotheses in Lean.
For the reduced price, the [long-gap argument](#trading-cuts-for-a-long-gap)
below avoids the sharp risk estimates for attainment.

#### A lower bound for hindsight

**Lean.** For iid observations with $f(x)=1/2+x$ on $[0,1]$ and
the exact observation-cut list at $w=1/n$, the clipped linear pilot
**without the extra price** attains same-sample count hindsight.
Let $\hat g_k$ be the empirical likelihood fit at count $k$ with
the fixed measurable tie rule above. Let $\hat k$ minimise
$-Q\log\hat g_k$ and $H_n=E\min_k {\rm KL}(f\Vert\hat g_k)$ over
the same feasible counts. The [attainment proof](../lean/HistogramAIC/LikelihoodAttainment.lean)
gives
$$
 nH_n\ge c n^{1/6}\ \text{eventually for some }c>0,\qquad
 \frac{nH_n}{\log n}\to\infty,\qquad
 \frac{E\,{\rm KL}(f\Vert\hat g_{\hat k})}{H_n}\to1 .
$$
The declarations are <code>hindsight_floor</code>,
<code>hindsight_grows</code> and <code>pilot_attains</code> in
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search</code>.
The last theorem takes no statistical hypotheses. Build with
<code>lake build HistogramAIC.LikelihoodAttainment</code>.

**Lean.** The [comparison with squared loss](../lean/HistogramAIC/LikelihoodFloor.lean)
holds simultaneously over all entries on any sample of distinct
interior observations. Write $g$ for the occupied fit and
$D=n\,{\rm KL}(f\Vert g)$. With the same cuts let $g_-$ allocate
observations at cuts to the right, as in the squared-loss library.
Then <code>Search.entry_bound</code> in the likelihood pilot namespace
gives an admissible squared-loss partition with
$$
 n\int_0^1(g_- - f)^2\le 4+24D+8D^2 .
$$
The proof includes unavailable counts, which use the one-bin fit.

Write $v=g/f$ and $d=f(v-1-\log v)$. The integral of $d$ is $D/n$.
The pointwise bounds $g\le2d+4$ and $(g-f)^2\le2(g+f)d$ follow
from $v-1-\log v\ge(\sqrt v-1)^2$. Integrating the first bound on
a bin of width at least $1/n$ gives $g\le2D+4$
(<code>Occupied.height_bound</code>). For an interior bin the two
endpoint conventions exchange one observation for another. Only
the first and last bins can change height. Each contributes at
most one to $n\int(g_--g)^2$ by the width floor. Applying
$(a+b)^2\le2a^2+2b^2$ gives the displayed bound.

The quadratic term in the preceding loss comparison makes a direct
comparison of means insufficient. Instead, keep the random lower
bound from the [squared-loss block argument](../lean/SharpRisk/Positive.lean)
before integrating. <code>OracleCount.SharpRisk.linear_witness</code>
gives an integrable $W$ with $EW\ge c_0n^{1/3}$, bounded above by
both $2n^{1/3}$ and the minimum total squared loss over arbitrary
real partitions, almost surely. Each block contributes at most one.

Put $R=n^{1/6}$. For $D\le R$ the quadratic bound gives
$W\le4+32RD$. For $D>R$ use $W\le2R^2\le2RD$.
Both apply to the hindsight choice. Taking expectations proves
$c_0R^2\le4+32R\,nH_n$, hence the claimed lower rate.
The conditional comparison above finishes the proof without the
sharp asymptotics or the numerical certificate.

#### Trading cuts for a long gap

**Lean.** For iid observations with density $1/2+x$ on $[0,1]$,
fix any $A>0$. There exist $\rho>0$ and $C\ge0$ such that for all
sufficiently large $n$, outside a measurable event of probability
at most $C/n$, there are at least $\rho n$ disjoint gaps $(a,b]$
of length at least $A/n$ between consecutive observations.
Each has a preceding and a following observation, with both
flanking spacings at least $1/n$. See [the block proof](../lean/HistogramAIC/LikelihoodBlocks.lean),
<code>Blocks.block_count</code> in the search namespace above.
The conclusion <code>Many</code> supplies disjoint containers
for the gaps. As usual, the observations are almost surely distinct.

Take an integer $L>A+7$ and $\lfloor n/L\rfloor$ disjoint blocks
of length $L/n$. In coordinates scaled by $n$ from the block's
left end, require one observation in each of $(2,3]$ and
$(L-3,L-2]$ and none elsewhere in the block. Each window has
mass at least $1/(2n)$. For $n\ge4L$ the mass outside the block
is at least $1-2L/n\ge e^{-4L/n}$. Summing over the $n(n-1)$
disjoint assignments of labels gives success probability at least
$p=e^{-4L}/8$ by <code>grid_prob</code>.

Set $\rho=p/(8L)$. The expected number of successes is at least
$4\rho n$. Replacing one observation affects at most two blocks,
so [Efron–Stein](../lean/CountClt/Efron.lean) gives variance at most
$2n$ in <code>var_bound</code>. Chebyshev bounds the probability
of fewer than $2\rho n$ successes by $1/(2\rho^2 n)$.
Discard the first and last successes to guarantee observations
on both sides of every retained gap. This leaves $\rho n$ or
more once $\rho n\ge2$.

**Lean.** For the same linear law at $w=1/n$, let $\tilde k$
minimise $-nQ\log\hat f_k+p(k)/\log n$ over the exact occupied
observation-cut fits, with the measurable tie rule above. Then
$$
 \frac{E\,{\rm KL}(f\Vert\hat f_{\tilde k})}
      {E\min_{k\ {\rm feasible}}{\rm KL}(f\Vert\hat f_k)}\to1 .
$$
The [attainment theorem](../lean/HistogramAIC/LikelihoodExchange.lean)
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.reduced_pilot_attains</code>
takes no further hypotheses. It concerns the risk ratio only.
The [mean optimism theorem](#a-pilot-correction-with-a-smaller-rmg-penalty) uses the grid comparison above.
No human has read this proof.

Fix $M>0$. With probability $1-O_M(1/n)$ the selected likelihood
fit $g$ at each feasible count $k$ satisfies, for some $\delta_M>0$,
$$
 D=n\,{\rm KL}(f\Vert g)\ \ge M(k-8)
 \qquad\text{or}\qquad D\ge\delta_M n .
$$
This follows from <code>Trade.valid_exchange</code> on the same
block event for every count. The point is that when total loss
per bin is bounded, two cuts can be freed cheaply. A long isolated
spacing offers a better use for them unless the fit is already
very low on many such spacings.

**Lean.** The [fixed-count exchange](../lean/HistogramAIC/LikelihoodPath.lean)
uses the following deterministic form. Give each possible bin a
weight in $[0,1]$ such that two neighbours of weight below one
can be pooled at score cost at most $B\ge0$. If twice the total
weight of a $k$-bin likelihood maximiser is below $k-8$, replacing
one bin by one to three valid pieces gains at most $2B$ in
maximised Poisson score. See <code>Trade.no_gain</code> in the
search namespace. Split first. Each new piece adds at most one
to the weight. In a path of length $j$ and weight $d$ with
$j>2d+1$, some consecutive pair has both weights below one.
Indeed, scan disjoint pairs and skip any pair costing at least
one in weight. Each merger adds at most one to the weight, so
the inequality still holds when a second merger is needed.
The resulting path gives valid observation cuts at the original
count. Its score is log likelihood minus $n$, so a larger gain
would contradict maximality.

**Lean.** To [construct the weights](../lean/HistogramAIC/LikelihoodExchange.lean),
put $T=2M$ and $B=32(2T+6)T$. Give a bin weight zero if replacing
its empirical height by the true density at either endpoint costs
at most $B/2$ for both choices. Otherwise give it weight one.
Use the additive score $N\log h-n|I|h$ for height $h$ on $I$
with count $N$. Refitting maximises each term. Trial heights need
no normalisation. Neighbours of weight zero can share the trial
height at their common cut, so pooling costs at most $B$.

If $D_i=n\int_i d\le T$, the local bounds and $n|I|\ge1$ give
$g\le2T+4$ and $n\int_I(g-f)^2\le2(2T+6)T$.
For $u=f(t)$ at either endpoint the score cost is at most
$$
 n|I|\{g\log(g/u)-g+u\}\le2n|I|(g-u)^2
 \le8n\int_I(g-f)^2\le B/2 .
$$
The middle step integrates a linear residual from the endpoint.
Thus $T$ times total weight is at most $D$ by
<code>Trade.weight_bound</code>. If $D<M(k-8)$ we can apply
<code>Trade.no_gain</code>.

Choose $A=8(2B+2)$ and apply the block estimate above. Each gap
$(a,b]$ lies in one bin. If its height is at least $1/4$, insert
the missing cuts at $a,b$. The flanking spacings ensure that
nonempty remainders have valid width and are occupied, with $a$
counted on the left and $b$ in the gap. Keep the old height on
the remainders and refit the gap. Its score gain is
$t-1-\log t\ge t/2-1$ with $t=n(b-a)g\ge A/4$.
This exceeds $2B$, contradicting maximality at fixed count.
Thus $g<1/4$ on every such gap by <code>Trade.gap_low</code>.
There $(g-f)^2\ge1/16$ and $(g-f)^2\le2(g+f)d\le5d$.
Summing $d\ge1/100$ over the disjoint gaps in
<code>Trade.many_loss</code> gives $\delta_M=\rho/100$ since $A\ge1$.

**Lean.** The [price bounds and local inequalities](../lean/HistogramAIC/LikelihoodReduced.lean)
are <code>reduced_bounds</code>, <code>pooling_cost</code>,
<code>endpoint_residual</code> and <code>gap_gain</code> in the
same search namespace. For $\log n\ge1$, $1\le k\le n$, the total
extra price $P=p(k)/\log n$ satisfies $P\le29k$ and
$P\log n\le29n$ by the two binomial bounds and
$(\log k)^{5/2}\le27k$. The declaration <code>hindsight_eq</code>
checks that changing the price leaves hindsight unchanged.

**Lean.** <code>Trade.exchange</code> applies the alternative at the
measurable hindsight winner, including the one-bin fallback.
The [block proof](../lean/HistogramAIC/LikelihoodBlocks.lean)
<code>Blocks.countGap_of_exchange</code> therefore supplies
<code>CountGap</code> for the [transfer to attainment](../lean/HistogramAIC/LikelihoodReduced.lean).
For any $a>0$ take $M=29/a$. On the first alternative
$P\le aD+232$. On the second $P\le aD$ eventually. Failure
costs at most $29C_M$ in expectation since its probability is
at most $C_M/n$. Thus <code>charge_bound</code> gives
$EP/n\le aH_n+O_a(1/n)$. Using the preceding lower rate in the
pilot inequality gives the result by <code>reduced_attains</code>.
Build with <code>lake build HistogramAIC.LikelihoodExchange</code>.

#### Consistency of the random correction

**Paper.** In the [same observation-cut experiment](#a-pilot-correction-with-a-smaller-rmg-penalty),
with the same pilot, zero correction on unavailable counts and any fixed $0<c<M<\infty$,
$$
 E\sup_{cd\le k\le Md}
 \left|\widehat C_k/C_n(k)-1\right|\longrightarrow0 .
$$
This includes data-dependent indices confined to the window. It does
not identify the optimism of selecting the index. Three AI agents
[refereed the proof](../reviews/growing-count-cic-referee.md#random-correction-at-2a894876).
No human has read it.

**Lean.** [<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.cic_consistency</code>](../lean/HistogramAIC/LikelihoodCICConsistency.lean)
proves the displayed limit for every fixed $0<c\le M$. Its only
hypotheses are these inequalities. With $n=m+1$, $k=j+1$ and
$d=(n/(\frac23\log n))^{1/3}$, [<code>worst</code>](../lean/HistogramAIC/LikelihoodRandom.lean)
takes the maximum over $1\le k\le n$, using zero outside the window.
The maximum is inside the expectation. The proof bounds it by an
integrable random variable for all sufficiently large $n$ and uses
a uniform positive lower bound on $C_n(k)/n^{1/3}$ in the window.

[<code>estimate</code> and <code>perfect</code>](../lean/HistogramAIC/LikelihoodOptimism.lean)
use the same exact observation-cut search with occupied bins $(l,r]$
of width at least $1/n$. For unavailable counts the estimate is zero
and the fit for the expected gap defaults to one bin. Lean writes
the clipped pilot as a density ratio $q/f$ relative to the sampling
law, so subtracting the reference term cancels the common $\log f$.
Build with <code>lake build HistogramAIC.LikelihoodCICConsistency</code>.
No human has read this proof.

**Idea.** Recover the centred gap
$Z_k=n(P_n-P)\log(\hat f_k/f)$ as a directional derivative of training
gain. Move broad cuts according to the accumulated count error.
Inside rare cells dilate the winning short interval at a rate depending
on its count and length. This second motion matters because the two
Poisson deviances need not agree. Independent blocks make the two
secants of the maximum concentrate. A change of variables makes their
expectations agree to the required accuracy. We only need to identify
the derivative on the original fitted paths.

Work in physical coordinates $u=nt$, with intensity
$\lambda(u)=f(u/n)$, and Poissonise until conditioning on $n$.
Use $l$ for length in these coordinates, $y=\int_I\lambda$,
$g=r/l$, $dM=\lambda\,du-dN$ (here $M$ in a differential denotes
the residual process). On a bin use reward
$$
 F_I=r\log g-\int_I\log\lambda\,dN+y-r=A-B_I-X_I .
$$
The offset vanishes in the full conditioned sum. Write $H=nh$,
$a=.08$, $b_*=.06$, $\tau=n^{-b_*}$ and $R\asymp H n^a$.
Divide the domain into equal deterministic blocks of length $R$.
Below, polynomial factors in $L$ are denoted by $\mathrm{poly}(L)$
and may change at each occurrence. All window estimates are
simultaneous over the integer indices. Use the interval, spacing, cross
term and disjoint scan events [above](#a-scan-on-observation-endpoints).
We may increase constants in their tail bounds. We detail additional
exceptions below. It suffices for supplementary events to fail with
probability $o(L^{-3})$ under conditioning, since on the original
scan and pilot events $|Z_k|+|\widehat C_k|=O(T\log L)$ uniformly,
and elsewhere the deterministic bound is $O(nL)$.

**Block comparison.** Let $W(p)$ sum independent block maxima of
$\sum(F_I-p)$ with fixed block ends, interior observation cuts,
occupied bins of length at least one and bin counts $r\le C_* H$
(round down). Take $C_*$ sufficiently large depending on $c,M$.
Use zero on blocks without paths. For each $k$ in the window there
is a price on a deterministic mesh of step $n^{-2}$ in
$[(1/2+\eta)x,Cx]$, for constants $\eta>0,C<\infty$, such that
the fitted path split into blocks has priced reward within
$$
 O((d n^{-a}+n^a)\,\mathrm{poly}(L))=o(d\tau)
 \quad\text{of }W(p).                                           \tag{32}
$$
Moreover any global competitor of maximum length at most $C_*H/3$
has priced reward at most $W(p)+o(d\tau)$, regardless of its count.

Include in each local event the [endpoint scan](#a-scan-on-observation-endpoints)
$A\le C'L$ for occupied bins touching a deterministic block end.
From the left use the gamma tail for the $r$th point in mass
coordinates. From the right the excluded left observation is the
$(r+1)$st point, and replacing $r+1$ by $r$ in the deviance
costs at most $1+\log n$ upwards. Sum over ranks up to $3R$
and increase the tail exponent before summing over blocks.
The whole block uses the ordinary Poisson count bound.

On the interval and scan events a bin of length $O(H)$
has $|F_I|\le C' L$, by $A\le C'L$, $B_I=O(l^3/n^2)$ and
$|X_I|\le C'(l/n)(\sqrt{lL}+L)$ by integration by parts.
All global fitted lengths are $O_c(H)$. Bisecting a longer bin
at a nearby observation wins at least
$c' l^3/n^2-C'(\sqrt{l^3 L}/n+L)$ by the difference of the two
empirical heights and strict convexity of $v\log v$ on bounded
heights. A disjoint pair of total length $O_c(H)$ can be merged
for $O_c(L)$ by averaging lengths. Choose $C_*$ with ample slack
for these fits and the local changes below. To split at a block
boundary keep consecutive cuts on either side far enough away
to leave occupied pieces of length at least one. Only cuts within
$O(L)$ need be dropped by the spacing bound. New lengths increase
over the trimmed bins by at most $O(L)$. Conversely, at a block
join drop the artificial cut and any internal cuts within two
units of it, merging across the join. Either operation costs
$\mathrm{poly}(L)$ per join, including price. The reverse operation
needs no count cap on the merged bin.

Uniformly on the price interval, block winners have at most
$n^a\mathrm{poly}(L)$ bins and absolute value at most
$n^a\mathrm{poly}(L)$. Indeed in each block at most $O(n^a)$
disjoint touching pairs exceed $x+C'\log L$ in combined $A$.
Use the [anchor factorial proof](#a-scan-on-observation-endpoints)
with $R$ replacing $n$ in the numerator and $m=\lceil n^a\rceil$,
omitting boundary pairs. Also
$\sum |X_I|\le C R(\sqrt{HL}+L)/n=O(n^a L)$ by the individual
bound. Pair successive bins and compare with a rounded equal trial
of lengths comparable to $H$. In particular the block reward
uses the offset even before conditioning. These local events can have failure
$O(n^{-30})$ per Poisson block.

Minimise $W(p)+pk$ first on the continuous price interval.
At the lower endpoint every maximiser has total count above $Md$.
Indeed for smaller counts the global pair scan (omit boundary
pairs), cross bound and $B\gtrsim n/(Md)^2$ give priced value
$\le -c_M T$. The cross bound applies to block partitions too,
or glue first at negligible cost. The alternating trial at $Kd$
for fixed large $K$ gives at least
$(-G(K/2)-\eta K-o(1))T$ after splitting. Choose $K$ first,
then $\eta$ small. At the upper endpoint every maximiser has
count below $cd$ by the single scan $A\le C'L$, the cross bound
and comparison with a rounded $cd/2$ trial, taking $C$ large.
Thus at a minimiser the sums of smallest and largest winning
counts bracket $k$. Switch blocks one at a time to come within
$n^a\mathrm{poly}(L)$ of $k$. Glue and restore the exact count
by cheap disjoint merges as above or splits. For splits there
are $\gtrsim d$ bins of length at least a small constant times
$H$ by the upper length bound and total length. This proves (32)
by optimality. Rounding the price costs $O(1/n)$.

**Which short bins matter.** With $y<H/L^8$ defining short as
before, all but $O(d\log L/L)$ short bins are isolated between
long bins. To verify this, consider maximal runs of $m\ge2$ shorts.
For bounded $m$, absorb pairs into the left long neighbour,
retaining one short if $m$ is odd. For the retained bin insert
a spacing earning $x-O(\log L)$ within $H/L^{30}$ of the old
last short's start, using the simultaneous [spacing trial](#reducing-the-range-of-counts).
For even $m$ simply extend the left neighbour. Changes of $B,X$
on the broad neighbours cost $O_m(1)$ by the interval bound on
the moved strip and the change in log average $O_m(h/L^8)$
times the centred count on the common part. The old short $B,X$
cost $O(m)$ by their individual bounds. The old short $A$ sum
is at most $\lceil m/2\rceil(x+C'\log L)$ plus scan excess.
For $m=2q$ or $2q+1$ this saves at least
$q(2p-x)-O(m\log L)$ apart from old neighbouring long $A$
and scan excess. The odd case earns back one spacing reward.
Since $2p-x\ge 2\eta x$, the leading saving is $\gtrsim\eta m L$. For $m$ above
a sufficiently large fixed constant depending on $\eta$, replace
the whole stretch including the neighbouring long bins by
$O(1+m/L^8)$ roughly equal pieces of length at most $2H$,
rounded to observations (one piece suffices on short stretches).
Their total priced cost and the old neighbours' rewards are
$O((1+m/L^8)L)$, with constants independent of $m,\eta$.
This gives the same saving by pairing. At domain ends use this
last construction also for bounded runs at cost $O(L)$.
Use alternating runs to avoid shared neighbours. By (32) and
the upper comparison the total possible improvement is $o(d\tau)$,
and old long $A$ sum to $O(d\log L)$. This proves the assertion.

For isolated shorts replace just the short by that same spacing
trial, extending or trimming the neighbours. The same estimates
give $A\ge x-C_0\log L$ except for $O(d/L^5)$ bins, by taking
$C_0$ large, using the long scan excess over $C'\log L$ and
again testing disjoint changes together. Set $s_0=x-C_0\log L$.
The dyadic grid scan from length $L^D$ upwards excludes all but
$O(d/L^5)$ such high bins with $y>L^D$, taking $D>C_0+50$.
These conclusions persist on the split path with
$O(d n^{-a}\mathrm{poly}(L))$ further exceptions.

**Two motions.** Use separate flows, each for signed time at most
$\tau$, within fixed blocks and at fixed point count. Write $v$
for velocity in $u$ coordinates, interpolated linearly between
observations and fixed block ends. For a fixed path the exact
derivative of its block reward is
$$
 -\int(g-\lambda)\,dv+\int (v/\lambda)\lambda'\,dM .           \tag{33}
$$
This follows by differentiating lengths and the reference term
and integrating by parts. We give estimates uniform along each
flow starting on the interval event, intersected for the broad
motion with the spacing event below. For the broad motion group
successive physical spacings, including both end spacings, into
fixed rank groups of size between $m=\lfloor H/L^{100}\rfloor$
and $2m$ (use zero motion if too few). With $M$ reset at the
left block end, prescribe at group ends the values of
$$
 V(u)=M(u)/\lambda(u)-
 \frac{u-u_{\rm left}}R\,M(u_{\rm right})/\lambda(u_{\rm right}).
$$
Distribute each increment $\Delta V$ among its spacings $s_i$
in proportion to $\phi(s_i)$, a bounded smooth function zero
up to two and one from three onwards, between zero and one.
Smoothly floor the denominator $\sum\phi$ at a small constant
times $m$ and switch off the entire block smoothly if any group
has sum below twice that floor (fully on above three times).
Use zero flow also for block counts above $3R$.

Require every group sum to exceed four times the floor initially.
Each group spans at least $m/4$ by interval concentration.
On a fixed grid of disjoint six-unit intervals require occupied
outer unit intervals and an empty middle four for a success.
These independent Poisson trials have probabilities bounded
below, and distinct successes witness distinct spacings.
A Chernoff bound and a union bound over consecutive strings
of $\lfloor m/30\rfloor$ trials give the required positive
fraction in every such group except with probability
$O(n\exp(-c' m))$ plus the interval failure probability.

On this intersection $|v|\lesssim\sqrt{RL}$, $|v'|\lesssim\sqrt{L/m}$,
$|v-V|\lesssim\sqrt{mL}$ by interval concentration. These
bounds persist with relaxed constants. At group ends the residual
changes at rate $\lambda v$, so its maximum stays $O(\sqrt{RL})$
by Gronwall. Differences across a group change at rate
$O(|\Delta V|+m\sqrt{RL}/n)$, giving the same increment bound
$O(\sqrt{mL})$. Individual spacing speeds are $O(\sqrt{L/m})$.
These estimates up to the first switch imply each weight sum
changes by $O(\tau\sqrt{mL})=o(m)$, so no switch is reached.
Consequently on lengths up to $O(H)$ residual increments change
by at most
$O(\tau l(\sqrt{L/m}+\sqrt{RL}/n))$, preserving the interval
bound there. No interval crosses the width floor.

On a long bin of the split fit the first term in (33) equals
$-\int_I\log(g/\lambda)\,dM+o(1)$ uniformly, evaluated at the
starting sample. Indeed $g-\lambda$ has supremum and variation
$O(h L^4)$ there. Replacing $v$ by $V$ costs
$O(hL^4\sqrt{mL})=o(1)$ by integration by parts (use increments
on left-open, right-closed bins). The bridge slope costs
$O(hL^4 H\sqrt{L/R})=o(1)$, and differentiating $1/\lambda$
costs $O(h L^4 H\sqrt{RL}/n)=o(1)$. Replacing
$(g-\lambda)/\lambda$ by its logarithmic counterpart costs
$O(h^2L^8\sqrt{HL})=o(1)$ by variation and the residual bound.
These estimates hold at moved positions also. To compare the
last integral to its initial value, pull it back by the linear
interpolation of the motion. The log ratio changes in supremum
and variation by $O(\tau(\sqrt{L/m}+\sqrt{RL}/n))$ (the log
height is constant on the bin), and the continuous measure
changes by at most that order times length. Both errors are
$o(1)$ by the same residual estimate. The second term in (33)
over a block is $o(1)$ by integration by parts, bounded by
$C\sqrt{RL}(\sqrt{RL}+R\sqrt{L/m})/n$.

On short bins the broad first term is $O(L)$ and is $o(1)$
for $y\le L^D$. Indeed use the slope bound up to length $m$
with $|g-\lambda|\le C(\sqrt{L/l}+L/l+l/n)$, and beyond it
use $|v(\mathrm{right})-v(\mathrm{left})|\le C\sqrt{lL}$
from $V$ and the approximation error, separating the variation
of $\lambda$ by integration by parts. The same $O(L)$ estimate
works up to $O(H)$.

For the short motion partition each block into equal fixed cells
of length $\asymp U=L^E$, $E$ sufficiently large after $D,C_0$.
Consider admissible internal observation pairs of rank difference
at most $L^{D+2}$. Put $\delta=L^{-P}$ with $P$ sufficiently
large after $E$, and set $s_*=s_0-\delta$. On a cell whose
maximum $A$ exceeds $s_*-1$
with unique winner $[i,j]$, give points on that interval velocities
$$
 v(u)=(u-u_i)\log(y/r)
$$
and points to its left zero velocity. Taper linearly from the
right endpoint velocity to zero over another length $l$ to its
right, using the positive part smoothed over a fixed fraction
of $l$ near the end of the taper. Use only winners of length
$\le L^{D+4}$ and at distance at least $3L^{D+4}$ from cell
ends. Apply smooth switches, fully on below half the length cap
and beyond twice the margin, and fully on at $A\ge s_*$.
Switch off on cell counts above $4U$ (take cell lengths between
$U$ and $1.1U$), and near any of the following degeneracies,
using zero up to $\delta$ and one from $2\delta$ onwards.

* a point within $\delta$ of a cell end,
* any pair length within $\delta$ of one,
* the winning score within $\delta$ of another candidate score.

Products of smooth switches suffice. For the last switch use
all competitors against the winner. Thus the field is smooth
on ordered configurations, with derivatives through order two
bounded by $\mathrm{poly}(L)$ locally in each cell. At cell
crossings the affected cells are switched off. Coincident points
have equal velocities by interpolation (at a winner endpoint
use the corresponding endpoint value). This flow too preserves
ordering and every width test, including across cells since
moving points are well inside. The second term of (33) summed
over blocks is $O(\mathrm{poly}(L))$ by absolute values.

First consider every admissible witness with $A\ge s_0$ and
$y\le L^D$ between observations. Except for $O(d/L^4)$ witnesses,
each lies well inside a cell of ordinary count, the cell-edge
and width tests pass with margin $4\delta$, and every other
candidate score differs from **this witness's score** by more
than $4\delta$. This allows ties between other candidates.
For the boundary claim count left anchors within $10L^{D+4}$
of an end, using the anchor scan at $s_0$ and allowing
$L^{D+2}$ candidate ranks per qualifying anchor on the interval
event. Choose $E$ large enough to absorb this factor. For the other claims the expected number of candidate
witnesses above $s_0-2$ is $\le d\,\mathrm{poly}(L)$.
Given an inserted left anchor and rank difference $r$, the
density at mass length $y$ is
$e^{-A}r^r e^{-r}/((r-1)!\,y)$, bounded by
$\mathrm{poly}(L)e^{-s_0}$ in the indicated range for $y\ge1/2$.
Thus the witness's own near-width test costs an additional
$O(\delta)$ in the length integral. Given its endpoints the
interior points are ordered iid with density bounded by a
constant, and exterior points are Poisson. For any other pair
integrate one endpoint distinct from the two fixed ones, summing
over possible ranks. The one- and two-point intensities cost
only polynomial factors in $L$. A near tie to the witness
restricts length to measure $\le\delta\,\mathrm{poly}(L)$
since $|1-r'/y'|$ is bounded below by an inverse polynomial
at these levels, on either branch. The same bound applies to
near-width and cell-edge tests on free points. These local
estimates transfer to fixed $n$ by the bounded mass ratio on
the complement of a cell or the short anchor window. Taking
$E$, then $P$, large makes the expected discarded count
$o(d/L^8)$, so Markov suffices. Count and spacing tails handle
the caps. For each retained isolated fitted gap the cell winner
must be that gap. Replacing it by any candidate changes training
reward by the difference of $A$'s up to $O(h\,\mathrm{poly}(L))$
by the [neighbour calculation](#transferring-the-cell-bound-through-global-selection)
with broad lengths $\gtrsim H/L^8$. This error is smaller than
$\delta$. A higher score would therefore give a strict
improvement, contradicting optimality. Only now do we use the
separation from the witness as separation from the winner.
All switches are fully on for this fitted gap. In particular the
score switch has slack $\delta$ even for a witness at $s_0$.
The [persistence estimate](#concentration-on-the-price-mesh-in-lean)
below keeps the switches fully on for both signs of time.

On this gap (33)'s first term is
$(y-r)\log(y/r)=A+J$ at zero, and changes by
$O(\tau\,\mathrm{poly}(L))$ along the flow by the local derivative
bounds. Its contribution to $Z_k$ differs by $o(1)$ since
$|\log(\lambda/(y/l))|=O(l/n)$. On long bins the short motion
costs $o(1)$ by variation against a bounded polynomial in $L$.
On arbitrary bins of length $l=O(H)$ the first term is
$O(L\log L)$. In fact the velocity increment due to a winning
gap of length $q$ is bounded by
$C\min(q,l)|\log(y_q/r_q)|$, with log factor $O(\log L)$
for $q\lesssim L$ and $O(\sqrt{L/q})$ for larger $q$ by interval
concentration. Only the two endpoint cells matter for the
increment. Multiply by the preceding height error bound and
allow $O(l\,\mathrm{poly}(L)/n)$ for intensity variation.
These bounds persist since displacements are at most
$\tau\,\mathrm{poly}(L)$. Each exceptional bin also contributes
$O(L\log L)$ to $Z_k$ by $A+J-X_I$. The discarded bins therefore
cost $O(d\log^2 L)=o(n^{1/3})$. Splitting costs only polynomial
factors per join. Together the two fixed-path derivatives,
even evaluated at separate times in $[-\tau,\tau]$, sum to
$Z_k+o(n^{1/3})$ uniformly.

**Smoothing and concentration.** For completeness the total
variation cost per Poisson block of either flow for $|t|\le\tau$
is at most
$$
 C\tau n^{a/2}\mathrm{poly}(L).                               \tag{34}
$$
Given the count, let $\rho$ be the ordered point density,
proportional to $\prod_i\lambda(u_i)$. Write
$D_\rho v=\mathrm{div}\,v+v\cdot\nabla\log\rho$ for the
divergence of the vector of point velocities. Twice integrating
by parts gives
$$
 E(D_\rho v)^2
 =E\left[\mathrm{tr}((Dv)^2)-v^\top(\nabla^2\log\rho)v\right].
$$
Indeed integrate against $-\partial_i D_\rho v$ times $v_i$,
then transfer the weighted derivative in $j$ from
$\partial_i v_j$ to $v_i$. There is no boundary term since
the field is tangent to each flat face, hence its tangential
derivative is tangent there too. The curvature term is bounded
by $C E\sum v_i^2/n^2$. For the short field the Jacobian is
cell diagonal and each active cell costs $\mathrm{poly}(L)$.
Their expected number is $\le R\,\mathrm{poly}(L)e^{-s_0}$
by the same witness integral.

For the broad field compute the trace in linear spacing
coordinates omitting the very last spacing. On the ordinary
event the Jacobian is block lower triangular by rank group,
since the endpoint residual at the block end is fixed given
count. In each complete diagonal block the derivative of
$\Delta V$ has entries $O(1)$, multiplied by a vector of
normalised weights of norm $O(1/\sqrt m)$. The derivative
matrix of the weights has Frobenius norm $O(1/\sqrt m)$
by the quotient rule. Thus the squared Frobenius norm of
this diagonal block is $O(1+|\Delta V|^2/m)=O(L)$.
In the last group the increment is fixed given previous
spacings. The omitted spacing contributes a repeated column
of norm $O(m^{-3/2})$ to the retained weight derivatives
through the denominator. This gives the same bound. The
absolute trace of the square is bounded by the sum of these
diagonal block bounds. Exceptional events cost negligibly
by the polynomial bounds from the smooth floors and count
cutoff (take arbitrarily large tail exponents). This proves
$E(D_\rho v)^2\le n^a\mathrm{poly}(L)$ after averaging counts.
Differentiate the integral of a smooth bounded test function
composed with the flow, using the autonomous flow identity
$\partial_t(\psi\circ\Phi_t)=v\cdot\nabla(\psi\circ\Phi_t)$.
Integration by parts and Cauchy–Schwarz prove (34).

For each motion write $W_t$ for the priced maximum sum at the
changed observations. On ordinary initial blocks each summand
and its time derivative wherever defined are bounded by
$B_*=n^a\mathrm{poly}(L)$ throughout. Indeed the rank cap
implies lengths $O(H)$, and the bounds for (33) apply per
bin. In the block count argument the reward change per bin
is $o(1)$ apart from the common reference integral in (33),
so the same price margin works. Feasible rank paths stay fixed.
The maximum is absolutely continuous with derivative almost
everywhere given by any active path. For concentration replace
summands by zero on initially exceptional blocks of probability
$O(n^{-30})$, using the local events in the block comparison
and motion bounds only, with a common truncation for both
motions and all prices. Denote expectations of these truncated
sums by $w_t$. At a changed configuration take a fixed measurable
maximiser's derivative clipped to $[-B_*,B_*]$, zero if no path.
Its expectation differs from that at zero by at most twice
$B_*$ times (34). Removing initially exceptional blocks costs
at most $O(B_* n^{-30})$ more per block. Integrating for either
sign gives, uniformly in mesh prices,
$$
 |w_\tau+w_{-\tau}-2w_0|
 \le C d\tau\,\mathrm{poly}(L)(\tau n^{a/2}+n^{-30})
 =o(d\tau).
$$
Hoeffding over independent blocks puts $W_0,W_{\pm\tau}$ within
$o(d\tau)$ of their respective centres simultaneously for the
mesh, also after conditioning. Indeed the exponent at $d\tau/L$
is at least $d n^{-a-2b_*}/\mathrm{poly}(L)$, and no truncation
occurs with high probability.

Finally a random choice among distant prices would not suffice.
For each $k$ fix a **deterministic** mesh minimiser of $w_0(p)+pk$.
Write this price as $p_k$ and the price in (32) as $p'$.
If the split fit has reward $F$ before pricing and count $k'$,
uniform concentration and (32) give
$$
 F+p_k(k-k') \le W_0(p_k)+p_k k
 \le W_0(p')+p'k+o(d\tau)
 \le F+p'(k-k')+o(d\tau).
$$
Both count errors cost $O(L|k-k'|)=o(d\tau)$. Thus the same
path is within $o(d\tau)$ of optimality at the deterministic
price. Test both moved maxima with this path. Summing the two
forward secants over the two motions
bounds $Z_k$ from above up to $o(n^{1/3})$, and the backward
secants bound it from below with the same accuracy. The two
deterministic bounds differ by $o(d)$ after replacing maxima
by their centres. Thus for deterministic numbers $z_{nk}$
(the summed forward mean secants),
$$
 \sup_k|Z_k-z_{nk}|=o(n^{1/3})
$$
on the indicated events. Necessarily $\sup_k|z_{nk}|=O(T\log L)$
by intersection with the scan event. The failure bounds at the
start now give the display in mean too. Since $E Z_k=C_n(k)$,
we can replace $z_{nk}$ by $C_n(k)$. The [pilot error](#pilot-error-and-selection)
including reduced price is uniformly $o(n^{1/3})$ in mean
supremum by $D_k=O(T\log L)$ on the scan event. Divide by the
[uniform lower bound](#a-lower-bound-on-perfect-optimism).

#### Concentration on the price mesh in Lean

The conditional results below record intermediate steps. The
[final theorem](#consistency-of-the-random-correction) uses the
scheduled motions and bounds the required population secants by
first derivatives. All hypotheses needed along this route are
discharged, including the block, scan and trial estimates.

**Lean.** [The finite probability bound](../lean/HistogramAIC/LikelihoodMesh.lean)
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.BlocksAt.concentrate</code>
controls three residuals at each price in a finite mesh of size $m$.
These are the deviations from the deterministic centres for the
baseline and for the sums of the two motions at positive and negative
time. Suppose each measurable residual outside a common exceptional
set $A$ is represented on an auxiliary probability space by a sum
of $b$ independent centred variables bounded in absolute value by $R$.
The representation is required on a conditioning event of probability
$\alpha>0$ on which the sample has law <code>iid n</code>.
Independence is required before conditioning, separately for each sum.
For $b,R>0$, the additional failure probability for absolute deviations
above $u=te$ is bounded by
$$
 \frac{6m}{\alpha}\exp\left(-\frac{u^2}{2bR^2}\right).
$$
The proof uses Hoeffding's lemma, both signs and a union bound.
No human has read this proof.

**Lean.** On the equal physical grid of $b$ blocks $(l_i,r_i]$,
[<code>PoissonGrid.independent</code>](../lean/HistogramAIC/LikelihoodPoissonGrid.lean)
proves independence of the entire records
$t\mapsto N((l_i,\min(t,r_i)])$ under the Poisson mixture of the
linear law with mean count $n$. Conditioning on size $n$ recovers
the ordered iid sample exactly. The conditioning mass $\alpha$
satisfies $1\le C\sqrt n\,\alpha$ for $n\ge1$.

[<code>PoissonGrid.Family.concentrate</code>](../lean/HistogramAIC/LikelihoodPoissonGrid.lean)
applies the mesh bound to any three families of measurable functions
of the respective local records, bounded by $B$ on the mesh. Their
centred summands have bound $R=2B$. The centres are sums of Poisson
expectations. For each count the construction selects a deterministic
minimiser of the expected baseline price objective $w(p)+pk$.
The concentration bound uses no exceptional set for the representation.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodPoissonGrid</code>.

**Lean.** The record recovers the exact local menu.
[<code>PoissonGrid.decode_meas</code>](../lean/HistogramAIC/LikelihoodDecode.lean)
decodes coordinate $k$ (starting at zero) as the supremum of rationals
$q<2$ with record count at most $k$, including zero in the supremum.
On a sample of size $n$ this returns the sorted local observations
with multiplicity, padded to length $n$ with the value 2. The padding
retains the original sample size in the width and likelihood formulas.
[<code>Match.paths</code>](../lean/HistogramAIC/LikelihoodDecode.lean)
shows that every capped path has the same count and gain before and
after decoding. Outside observations cancel in the difference of
the centring offsets. No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodDecode</code>.

**Lean.** The clipped baseline is a measurable sum of local scores.
[<code>PoissonGrid.best_meas</code>](../lean/HistogramAIC/LikelihoodLocalScore.lean)
proves measurability of the priced maximum by following each possible
observation cut recursively. The empty menu contributes zero.
[<code>clipped_sum</code>](../lean/HistogramAIC/LikelihoodLocalScore.lean)
gives the independent representation for the sum of maxima clipped
to $[-B,B]$, centred at the sum of their Poisson expectations, with
summand bound $2B$ after centring. The decoder uses the smallest $n$
local observations when more than $n$ occur under the Poisson law.

If $C$ bounds absolute one-bin gains and $H$ bounds the winning block
counts in the bracket, [<code>bracket_bound</code>](../lean/HistogramAIC/LikelihoodLocalScore.lean)
bounds each maximum by $H(C+|p|)$ in absolute value at mesh price $p$.
For $B$ at least this large,
[<code>clipped_eq</code>](../lean/HistogramAIC/LikelihoodLocalScore.lean)
recovers the original sum $W_0(p)$ exactly on that event. This
baseline bound alone does not justify truncation along the motions
or the comparison of the Poisson expectations.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodLocalScore</code>.

**Lean.** The finite-sum form of (33) holds for each fixed path.
Write $y_z=\phi_t(z)$ in the original coordinates on $[0,1]$ and
$v_z=\partial_t\phi_t(z)$. For a bin $(l,r]$ with count $k$ the
derivative of its reward with fixed membership is
$$
 -k\frac{v_r-v_l}{y_r-y_l}
 +n\{f(y_r)v_r-f(y_l)v_l\}
 -\sum_{l<X_i\le r}\frac{v_{X_i}}{f(y_{X_i})}.
$$
[<code>Variation.Chain.deriv</code>](../lean/HistogramAIC/LikelihoodVariation.lean)
sums this expression over the original cuts when the map is strictly
increasing at the time in question, the moved left endpoint is
nonnegative and the time derivatives exist throughout the block.
[<code>Chain.transport</code>](../lean/HistogramAIC/LikelihoodVariation.lean)
identifies the reward with that of an admissible moved path when
the endpoints remain in $[0,1]$ and every moved width is at least $1/n$.
The original path can be stored once for both motions. The derivative
estimate against the optimism gap still requires the specific fields.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodVariation</code>.

**Lean.** For one occupied legal bin $(l,r]$ inside $[0,1]$ let
$k$ be its count, $y=n(F(r)-F(l))$ its expected count and
$g=k/(n(r-l))$. Write $Z_I$ for the empirical sum of $\log(g/f)$
in the bin less $n$ times its population integral there.
[<code>Variation.gap_bound</code>](../lean/HistogramAIC/LikelihoodDilation.lean)
and [<code>leading_eq</code>](../lean/HistogramAIC/LikelihoodDilation.lean)
give
$$
 |Z_I-(y-k)\log(y/k)|\le(k+y)(r-l),\qquad
 (y-k)\log(y/k)=A+J.
$$
Indeed the log density differs from the log of its bin average
by at most $r-l$. For velocity $(z-l)\log(y/k)$ on the bin,
[<code>dilation_bound</code>](../lean/HistogramAIC/LikelihoodDilation.lean)
bounds the absolute difference between the reward derivative and
$A+J$ by $[n(r-l)^2/2+2k(r-l)]|\log(y/k)|$.
No human has read this proof.

**Lean, conditional.** [<code>Variation.active_error</code>](../lean/HistogramAIC/LikelihoodDilation.lean)
compares the derivative at any $|t|\le\tau$ with the **initial** $Z_I$.
Assume a strictly increasing motion starting at the identity with
time derivatives on the bin. Throughout the interval the moved bin
must stay legal in $[0,1]$, its count and $n$ times its width must
be at most $P$, and the velocity must be the displayed dilation
evaluated at the current configuration. Then the error is at most
$$
 \frac{3P^2(1+\log(2P))+6P^2}{n}+16P^2\log(2P)\tau .
$$
The expected count changes at speed at most $2P\log(2P)$ and the
leading expression is $8P$-Lipschitz in that count on the stated
range. Activation of the field and the number of exceptions still
need proof. No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodDilation</code>.

**Lean.** [<code>Width.barrier</code>](../lean/HistogramAIC/LikelihoodWidthFlow.lean)
gives a scalar criterion for preserving the width test. If $f$ has
a time derivative on $[-\tau,\tau]$ and it vanishes whenever
$|f-w|\le\delta$, $\delta>0$, then $f(t)\ge w$ iff $f(0)\ge w$
throughout. Clip $f$ to $[w-\delta,w]$. Its derivative is zero
even at the two corners because clipping contracts distances.
Thus the clipped value is constant, including for an initial tie.
No human has read this proof.

**Lean, conditional.** Work in the original $[0,1]$ coordinates.
Assume strictly increasing maps starting at the identity, with
time derivatives at every possible cut given by the following
rules on the whole time interval. Possible cuts include both
block ends and all observations in the block. Put $w=1/n$ with
$n>0$. Let $S$ be the smooth transition from zero to one on $[0,1]$.

* [<code>Width.spacing_stable</code>](../lean/HistogramAIC/LikelihoodWidthFlow.lean)
  preserves every width test for the broad rule. The velocity at
  a cut sums the spacing increments up to that cut. Each increment
  is an arbitrary coefficient times $S(ns-2)$ at current spacing $s$.
  If two cuts are within $2w$, all intervening spacings have zero
  weight, so the endpoint velocities agree.
* [<code>Width.cells_stable</code>](../lean/HistogramAIC/LikelihoodWidthFlow.lean)
  proves the same for a finite sum of cell velocities. Each cell
  has a time-dependent candidate $[a,b]$ and amplitude. Use the
  current dilation on $[a,b]$, zero to the left, and replace $z-a$
  on the right by $(2b-a-z)S(2(2b-a-z)/(b-a))$. For $h=w+\delta$
  and cell $(L,R)$ multiply by $S((a-L-h)/h)S((R-2b+a-h)/h)$.
  Multiply also by $S((|s-w|-\delta)/\delta)$ for every current
  pair distance $s$ inside that cell. When $|s-w|\le\delta$, any
  cell moving either endpoint must contain both by the support
  margin. Its pair switch then gives zero.

[<code>Width.cells_error</code>](../lean/HistogramAIC/LikelihoodWidthFlow.lean)
gives the <code>active_error</code> bound above for a legal bin
with possible cuts, assuming the short rule holds on the whole
block, the moved block stays in $[0,1]$ and the same count and
scaled width caps hold. Throughout the motion one cell disjoint
in its interior from all others must have the moved bin as its
candidate with unit amplitude, $a-L,R-2b+a\ge2h$, and every
internal pair at least $2\delta$ away from the width threshold.
These conditions imply exact dilation on the bin. Constructing
the trajectories and bounding the initial exceptions remain open. No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodWidthFlow</code>.

**Lean, conditional.** [<code>Width.cells_speed</code>](../lean/HistogramAIC/LikelihoodCellSpeed.lean)
proves <code>Speed</code> and width preservation for the short rule
above. On a block in $[0,1]$ take cells contained in the block with
disjoint interiors, $0<\tau\le1$, and strictly increasing maps
starting at the identity with the indicated time derivative throughout
the block. At every time require each candidate of nonzero amplitude
to be a legal moved bin in $[0,1]$ with absolute amplitude at most one,
count and scaled length at most $P\ge1$. Assume every original legal
bin of length $s$ in the block has count at most $3ns+6J$ for
$J\ge0$. [<code>Width.scheduled_count</code>](../lean/HistogramAIC/LikelihoodCellSpeed.lean)
supplies this from <code>Pair.Ready</code> at the scheduled scan level.

Put $Q=P\log(2P)$. At most one cell contributes to the velocity
at each point and the taper never exceeds the candidate length.
Thus both speed and displacement are at most $Q/n$. The velocity
vanishes near the block ends, which therefore stay fixed.
A moved bin of width $s'$ originally had width at most $s'+2Q/n$.
Since $ns'\ge1$, its count divided by $ns'$ is at most
$3+6Q+6J$. The two endpoint velocities now bound the log width
derivative term by $2Q(3+6Q+6J)$. The mass and observed reference
terms together cost at most $6Q$. Hence in the notation of the
motion comparison one can take
$$
 U=2Q(3+6Q+6J)+6Q,\qquad V=0
$$
on every capped path. No human has read this proof.

**Lean.** [<code>Width.margin</code>](../lean/HistogramAIC/LikelihoodCellSpeed.lean)
gives $\tau U\le p-A$ eventually for the scheduled scan level,
$P=(\log n)^D$ with any fixed integer $D\ge1$,
$\tau=n^{-b}$ with $b>0$, $A=$ <code>Pair.price</code> and
$p=$ <code>Pair.bottom</code> at $1/(2M D_n)$ with fixed
$M,\gamma>0$. Indeed $U\le360P^4$ eventually and the price
margin grows as $\gamma\log n/(1152M^3)$.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodCellSpeed</code>.

**Lean.** [<code>Width.Rule.pick</code>](../lean/HistogramAIC/LikelihoodCellWinner.lean)
implements the short candidate on one cell $(L,R)$ at the current
sample. Fix a rank cap $k_0$, a scaled length cap $P\ge\max(1,k_0)$,
a cell count limit, a score threshold $s_*$ and an original-coordinate
tolerance $\delta>0$. Consider internal observation pairs of legal
width with count at most $k_0$. Score a pair by $A$, using the count
in its left-open, right-closed interval. Return zero amplitude on
overflow, an empty menu or a tie for first place
([<code>Rule.tie_off</code>](../lean/HistogramAIC/LikelihoodCellWinner.lean)).
For a strict winner the switches use the transition $S$ above.

* The score switch runs from $s_*-1$ to $s_*$, with $s_*=s_0-n\delta$
  here because the distance tolerance is in original coordinates. Each winning score
  difference has its own switch from $n\delta$ to $2n\delta$.
* The scaled distances of the two endpoints from the respective
  cell ends have switches from $3P$ to $6P$. The scaled length
  switch decreases from one at $P/2$ to zero at $P$.
* For each point in the closed cell the distance to the nearer
  end has a switch from $\delta$ to $2\delta$.

[<code>Rule.coordinates</code>](../lean/HistogramAIC/LikelihoodCellWinner.lean)
proves the two selected endpoints and the product amplitude measurable.
[<code>Rule.valid</code>](../lean/HistogramAIC/LikelihoodCellWinner.lean)
supplies the candidate bounds for cells in $[0,1]$.
[<code>Rule.Clear.on</code>](../lean/HistogramAIC/LikelihoodCellWinner.lean)
gives unit amplitude when a pair passes the count, eligibility and
fully-on tests. Ties among its competitors are harmless.
No human has read this proof.

**Lean, conditional.** [<code>Rule.speed</code>](../lean/HistogramAIC/LikelihoodCellWinner.lean)
gives the short speed and width bounds above with this selector,
dropping the candidate hypothesis. Under the same cell geometry
and trajectory conditions, with $n\delta\le1$,
[<code>Rule.error</code>](../lean/HistogramAIC/LikelihoodCellWinner.lean)
gives the displayed active-bin error for a fixed pair if it passes
the fully-on tests throughout and every internal pair stays at
least $2\delta$ from the width threshold. The latter condition
operates through the separate width gate.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodCellWinner</code>.

**Lean, conditional.** [<code>Rule.Initial.error</code>](../lean/HistogramAIC/LikelihoodCellPersist.lean)
needs the tests only at time zero. Use a block in $[0,1]$,
cells inside it with disjoint interiors, and strictly increasing
maps starting at the identity whose time derivative on the block
is the selected cell field throughout $[-\tau,\tau]$. In the
original coordinate write $\delta$ for the distance tolerance,
$e=n\delta$ for the score tolerance and $Q=P\log(2P)$.
Assume $4(2P+1)\tau Q\le e\le1$. In the chosen cell require
the initial count limit and pair eligibility, and the following
initial margins.

* The pair scores at least $s_*+e$ and beats every other candidate
  by at least $4e$. Its scaled length is at most $P/4$ and its
  scaled distances to the respective ends are at least $7P$.
* Every point in the closed cell is at least $4\delta$ from its
  ends. Every internal pair distance differs from $1/n$ by at
  least $4\delta$.

Then the active-bin error bound holds throughout. The cell ends
stay fixed and each point moves at most $\tau Q/n$.
[<code>Rule.Initial.persist</code>](../lean/HistogramAIC/LikelihoodCellPersist.lean)
shows that no pair enters or leaves the menu. For each eligible
pair [<code>Rule.score_change</code>](../lean/HistogramAIC/LikelihoodCellPersist.lean)
bounds the score change by $4(2P+1)\tau Q$. Indeed the expected
count moves by at most $4\tau Q$, stays above or equal to $1/2$,
and the observed count is unchanged. This leaves $2e$ between
winner and competitors and keeps the score switch fully on.
Trajectory construction and the probability of initial exceptions
remain open. No human has read this proof.

**Lean.** [<code>Rule.persistence_budget</code>](../lean/HistogramAIC/LikelihoodCellPersist.lean)
verifies $4(2P+1)\tau Q\le e\le1$ eventually for
$P=(\log n)^D$, $e=(\log n)^{-E}$ and $\tau=n^{-b}$ with
fixed nonnegative integers $D,E$ and $b>0$.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodCellPersist</code>.

**Lean, conditional.** Given two block-local maps whose action on the
decoded sample is measurable, [<code>Moves.family</code>](../lean/HistogramAIC/LikelihoodMotionScores.lean)
uses the clipped baseline and the sum of the two separately clipped
maxima at each signed time. With clipping level $B$, the three scores
have common bound $2B$ per block before centring. This construction
uses the concentration theorem above and the same deterministic
baseline price for both motions.

[<code>Moves.test</code>](../lean/HistogramAIC/LikelihoodMotionScores.lean)
proves the fixed-path <code>Motion</code> test under the following
conditions on the split paths. Both maps start at the identity,
are strictly increasing, fix block ends and preserve the width
floor on the chosen paths. The coordinate derivatives must exist
throughout the time interval. Each transported path's priced block
score must be at most $B$, and the summed derivative over both
motions must be within $e$ of the optimism gap throughout. For the
endpoint comparison, clipping below can only help and clipping above
leaves the maximum at least the transported path's value. This
one-sided argument does not control the second difference of the
expectations. The next comparison reduces that bound to estimates for
the two concrete fields.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodMotionScores</code>.

**Lean, conditional.** The price margin also controls the change of
the maximum when the winning path changes. In one block let $p>A$
be the bottom price and the pair price, $B$ the winner count bound,
$N$ the coarse count bound and $C$ the absolute gain bound per bin.
Assume the block lies in $[0,1]$, $C,p,(C+p)N\ge0$, a feasible
trial with $u\le N$ bins earns at least $-Cu$, and every feasible
path with $k$ bins and gain $s$ satisfies
$$
 s-Ak+(C+p)N\le (p-A)B .
$$
Use the same cap $2K$ throughout. These are the local
<code>BlockTest</code> hypotheses. [<code>Variation.block_test</code>](../lean/HistogramAIC/LikelihoodMovedBound.lean)
derives them from the [endpoint tests](#bracketing-histogram-prices-in-lean)
by grouping adjacent bins in pairs.

Assume strictly increasing maps starting at the identity and fixing
both ends, differentiable in time throughout $[-\tau,\tau]$, $\tau>0$.
Suppose every original path's absolute reward derivative is at most
$Uk+V$ there, with $U,V\ge0$ and $\tau U\le p-A$. For $q\ge p$,
[<code>Variation.moved_cap</code>](../lean/HistogramAIC/LikelihoodMovedBound.lean)
bounds every moved path's priced reward by $(p-A)B+\tau V$.
If the width test between possible cuts is preserved in both
directions at time $t$ in that interval,
[<code>Variation.maximum_change</code>](../lean/HistogramAIC/LikelihoodMovedBound.lean)
bounds the absolute change in the priced maximum by
$$
 \tau(U\max(B,N)+V).
$$
Indeed paths with $k>\max(B,N)$ trail the original maximum by at
least $(p-A)(k-\max(B,N))$ by comparison with the trial. This
pays for the excess derivative. Every moved path comes from an
original path by pulling its observation cuts back. The original
winner gives the other inequality.
[<code>Moves.increment</code>](../lean/HistogramAIC/LikelihoodMovedBound.lean)
gives the same bound after clipping on a decoded local record
satisfying the hypotheses, since clipping contracts distances.

[<code>Moves.local_of_speed</code>](../lean/HistogramAIC/LikelihoodMovedBound.lean)
applies this path bound under the hypotheses of
<code>Moves.paired_local</code> with the endpoint tests on each
block, mesh prices at least $p$, both maps satisfying the speed and
width conditions above, and clipping ceiling at least
$(p-A)B+\tau V$. Only the summed slope approximation for the
selected split remains in the motion test. The width criteria above apply to trajectories following the two rules.
The short speed estimate above leaves the broad speed and the
summed approximation to prove.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodMovedBound</code>.

**Lean.** A finite difference argument avoids differentiating the
winning maximum. Let $F,G,H$ be the baseline, forward and backward
scores on one probability space, all measurable and bounded by $B$
in absolute value. Suppose a measurable backward map $T$ changes
expectations of measurable tests bounded by one by at most $\delta$.
Outside a measurable set of probability at most $\eta$, suppose
$G\circ T=F$, $F\circ T=H$ and both $|G-F|,|F-H|\le L$ for $L>0$.
Then [<code>Variation.second_bound</code>](../lean/HistogramAIC/LikelihoodSecant.lean)
gives
$$
 |E G+E H-2E F|\le L\delta+8B\eta.
$$
Indeed clip $G-F$ to $[-L,L]$ and call the result $g$. Off the
exceptional set $g-g\circ T=G+H-2F$. On it the discrepancy is
at most $8B$ since $|g|\le2B$. Apply the test bound to $g/L$.
No human has read this proof.

**Lean.** [<code>BoundedField.flow</code>](../lean/HistogramAIC/LikelihoodFlow.lean)
constructs a global signed flow for a bounded locally Lipschitz
autonomous field on a finite-dimensional real normed space.
For any finite time horizon the speed bound gives a large enough
closed ball for Picard–Lindelöf. Local Lipschitz continuity gives a
single Lipschitz constant on that compact ball. Uniqueness makes
the solutions agree on overlapping intervals and gives the flow
law. At fixed time the solution depends continuously on the initial
point.

For a bounded locally Lipschitz scalar velocity $v(X,z)$ on
$\mathbb R^n\times\mathbb R$, move each observation by
$X_i'=v(X,X_i)$ and an extra point by $z'=v(X,z)$.
[<code>Transport.sample_eq</code>](../lean/HistogramAIC/LikelihoodFlow.lean)
identifies moving the sample with applying the extra point map
to each observation. [<code>Transport.mono</code>](../lean/HistogramAIC/LikelihoodFlow.lean)
gives strict increase at every signed time. Two trajectories from
distinct points cannot meet since reversing time would recover
both from one point. [<code>Transport.family</code>](../lean/HistogramAIC/LikelihoodFlow.lean)
constructs the measurable pair of block motions from such fields,
a nonempty finite mesh, positive step and nonnegative clipping level.

Assume also that the velocity vanishes at the two block ends and
at the padding value $2$ for every sample. Apply the map determined
by a decoded block record to every point of a Poisson batch.
[<code>Transport.decode_shift</code>](../lean/HistogramAIC/LikelihoodFlow.lean)
shows that decoding the resulting record gives the moved sample,
including when the record has fewer or more than $n$ points.
Sorting, padding and retaining the first $n$ values commute with
the increasing map. Thus [<code>Transport.shift_inverse</code>](../lean/HistogramAIC/LikelihoodFlow.lean)
recovers the original batch by the opposite signed shift.
No human has read this proof.

**Lean, conditional.** [<code>Moves.comparison_of_flow</code>](../lean/HistogramAIC/LikelihoodFlow.lean)
supplies the two score identities and measurability in the finite
difference comparison above for such a field. It requires the
stated expectation change bound for the backward shift, and the
<code>Moves.increment</code> hypotheses off a measurable event of
probability at most $\eta$, with $\tau(U\max(B,N)+V)\le L$.
Here $B$ denotes the winner count bound. Build with
<code>lake build HistogramAIC.LikelihoodFlow</code>.
No human has read this proof.

**Lean.** [<code>Broad.transport</code>](../lean/HistogramAIC/LikelihoodBroadFlow.lean)
constructs the broad motion for a fixed plan of labelled spacing
groups, internal group boundaries and ranks, $n>0$, $l\le r$ and
weight floor $d>0$. In original coordinates the boundary values
are the residual bridge above divided by $n$. The implementation
clamps point coordinates to the block and floors the density at
$1/2$, which has no effect inside $[0,1]$. Each boundary value
multiplies the difference between the cumulative weight fractions
in its left and right groups. A spacing contributes linearly
between its ends. The velocity is bounded and locally Lipschitz
and vanishes outside the open block. The denominator uses a hard
floor at $d$ since the product of switches already vanishes if
any group weight is at most $2d$.

[<code>Broad.motion_stable</code>](../lean/HistogramAIC/LikelihoodBroadFlow.lean)
preserves all width tests at every real time if no initial cut lies
strictly inside any listed spacing. In fact any spacing between
cuts at distance at most $2/n$ has zero weight.
[<code>Broad.at_cut</code>](../lean/HistogramAIC/LikelihoodBroadFlow.lean)
recovers the sum of group increments times the fractions of weight
up to a cut whenever all group weights are at least $3d$ and the
same consecutiveness condition holds. Build with
<code>lake build HistogramAIC.LikelihoodBroadFlow</code>.
No human has read this proof.

**Lean.** [<code>Broad.group_unique</code> and <code>Broad.group_size</code>](../lean/HistogramAIC/LikelihoodBroadRanks.lean)
construct the grouping for $N\le n$ decoded points in the block.
Number the $N+1$ spacings from zero, including both end spacings.
For $0<m\le N+1$ and $N$ within the count cap, take groups of
$m$ spacings, appending the remainder to the final group. Each
spacing belongs to exactly one group, of size between $m$ and $2m$.
[<code>Broad.inactive</code>](../lean/HistogramAIC/LikelihoodBroadRanks.lean)
gives the identity motion when the decoded count exceeds the cap
or $N+1<m$. For distinct in-block observations,
[<code>Broad.Ordered.boundary_count</code>](../lean/HistogramAIC/LikelihoodBroadRanks.lean)
identifies the rank used by the bridge with the actual count
through each internal boundary.
[<code>Broad.Ordered.bridge_eq</code>](../lean/HistogramAIC/LikelihoodBroadRanks.lean)
checks the sign and scale at that boundary. Multiplying the bridge
by $n$ gives $V$ above with $M(u)$ equal to **expected mass minus
observed count**, as required by (33).

[<code>Broad.selected_stable</code>](../lean/HistogramAIC/LikelihoodBroadRanks.lean)
proves width stability on every finite batch with $n>0$ decoded
slots, including ties, padding and truncation. The decoder lists
the in-block points in increasing order with ties allowed and
padding at the end, so no cut lies strictly inside a listed spacing.
[<code>Broad.move_meas</code> and <code>Broad.move_inverse</code>](../lean/HistogramAIC/LikelihoodBroadRanks.lean)
give measurable shifts with inverse at the opposite time. The
decoded count selects the transport and stays fixed along the flow.
Build with <code>lake build HistogramAIC.LikelihoodBroadRanks</code>.
No human has read this proof.

**Lean.** [<code>Broad.velocity_diff</code>](../lean/HistogramAIC/LikelihoodBroadSpeed.lean)
identifies the velocity difference across a single spacing for
any nondecreasing sample, $N\le n$, $n>0$. It is the group bridge
increment times the spacing weight divided by the floored group
weight, times the global switch. Only this spacing contributes,
even for tied coordinates. For weight floor $d>0$, if every
absolute bridge increment in original coordinates is at most $D$,
[<code>Broad.rank_bound</code> and <code>Broad.ranks_bound</code>](../lean/HistogramAIC/LikelihoodBroadSpeed.lean)
give $D/d$ for a single velocity difference and $nD/(2d)$ for the
Lipschitz constant on all ranked endpoints. This uses zero weight
for spacings of length at most $2/n$. Build with
<code>lake build HistogramAIC.LikelihoodBroadSpeed</code>.
No human has read this proof.

**Lean, conditional.** [<code>Broad.width_change</code> and <code>Broad.active</code>](../lean/HistogramAIC/LikelihoodBroadSpeed.lean)
require the increment bound throughout $[-\tau,\tau]$. Then
spacing lengths change by at most $D\tau/d$. If this is at most
$1/n$ and every group initially has at least $3d$ spacings of
length at least $4/n$, the switch stays fully on. Each such
spacing keeps length at least $3/n$ and hence unit weight.
No human has read this proof.

**Lean.** [<code>Broad.field_bound</code>](../lean/HistogramAIC/LikelihoodBroadPersist.lean)
bounds the absolute velocity at any point by the largest absolute
bridge value for the rank plan on a nondecreasing sample (or zero
if there are no internal boundaries). When the global switch is
nonzero, the cumulative weight fractions decrease across groups
because the groups are ordered. Their consecutive differences
are nonnegative and telescope to at most one. This argument
also covers a partially active switch. Build with
<code>lake build HistogramAIC.LikelihoodBroadPersist</code>.
No human has read this proof.

**Lean, conditional.** [<code>Broad.Initial.displacement</code> and <code>Broad.Initial.velocity_bound</code>](../lean/HistogramAIC/LikelihoodBroadPersist.lean)
use initial bounds on a nondecreasing sample in a block
$[l,r]\subseteq[0,1]$. In original coordinates assume absolute
bridge values at most $B$, absolute bridge increments at most $D$,
absolute unbridged residuals (after division by the density) at
internal boundaries at most 2, and absolute slope of the linear
bridge correction at most 1. If $18\tau\le1$, then for $|t|\le\tau$
all velocities are bounded by $2B$ and the sample moves by at most
$2B\tau$ in supremum norm. Indeed a displacement of size $M$
changes a bridge value by at most $9M$, so the maximum displacement
satisfies $M\le\tau(B+9M)$.
[<code>Broad.Initial.controlled</code> and <code>Broad.Initial.active</code>](../lean/HistogramAIC/LikelihoodBroadPersist.lean)
therefore give the preceding moving increment bound with
$D+36B\tau$ in place of $D$. For $N\le n$, the initial large
spacings and $(D+36B\tau)\tau/d\le1/n$ suffice for full activation.
No human has read this proof.

**Lean.** [<code>Broad.initial_event</code>](../lean/HistogramAIC/LikelihoodBroadScan.lean)
supplies the initial bridge bounds for the linear density on one
event of probability at least $1-n^{-4}$ for $n>0$ iid observations.
The event works simultaneously for all equal grid blocks of width
$w_b\ge 1/n$, all integer group sizes $m>0$ and all integer count
caps $c$ satisfying the two inequalities below. Here $c$ is the
block cap, separate from the lower endpoint of the count window.
With $J=\log(507n^{10})+2$, put
$$
 e_k=2\sqrt{Jk}+6J+4,\qquad b_k=2e_k/n,\qquad s_k=2(k+e_k)/n.
$$
Require $2nw_b+7J\le c$ and $b_c\le w_b$. The decoded count is
at most $c$ and the preceding bounds hold with
$$
 B=2b_c,\qquad D=b_{2m}+(2b_c+b_c/w_b)s_{2m}.
$$
[<code>Broad.Window.err</code> and <code>Broad.Window.increment</code>](../lean/HistogramAIC/LikelihoodBroadScan.lean)
use the interval deviance scan. On intervals with at most $k$
points the absolute count error is at most $e_k$ and the length
is at most $s_k$. For widths below $1/n$ use the upper count bound
on a containing interval of width $1/n$ inside the block.
Consecutive group boundaries enclose at most $2m$ points, including
the final group. The two terms multiplying $s_{2m}$ account for
variation of the density denominator and the linear correction.
Build with
<code>lake build HistogramAIC.LikelihoodBroadScan</code>.
No human has read this proof.

**Lean.** [<code>Broad.activation_event</code>](../lean/HistogramAIC/LikelihoodBroadWindows.lean)
supplies both the initial bounds and full activation throughout
$[-\tau,\tau]$ for the linear density. Fix $n>0$ and an integer
$m\ge2$. Put $p=e^{-6}/4$. The exceptional probability for $n$
iid observations is at most
$$
 n^{-4}+n^2 e\sqrt n\exp(-p(m-2)).
$$
In addition to the preceding grid and cap conditions, require
$m+J\le nw_b/4$, $0<3d\le p(m-2)$, $18\tau\le1$ and
$(D+36B\tau)\tau/d\le1/n$, with $d$ the weight floor.
The event works simultaneously for all such choices with this $m$.

[<code>Broad.abundant_event</code>](../lean/HistogramAIC/LikelihoodBroadWindows.lean)
uses the fixed-sample spacing comparison. For independent
exponential spacings, a spacing exceeds 6 with probability $e^{-6}$.
The exponential moment of minus the number of successes bounds
the chance of fewer than $pq$ successes in a window of at least
$q$ spacings by $\exp(-pq)$. The comparison costs $e\sqrt n$,
and there are at most $n^2$ rank windows.
[<code>Broad.Abundant.witnesses</code>](../lean/HistogramAIC/LikelihoodBroadWindows.lean)
uses $q=m-2$ to avoid both artificial endpoints. Each successful
gap in scaled cdf coordinates gives a distinct physical spacing
of length at least $4/n$ in original coordinates since $f\le3/2$.
Build with
<code>lake build HistogramAIC.LikelihoodBroadWindows</code>.
No human has read this proof.

**Lean.** [<code>Broad.scheduled_event</code>](../lean/HistogramAIC/LikelihoodBroadSchedule.lean)
discharges the numerical conditions for all sufficiently large $n$.
Take the equal grid with <code>Pair.joins</code> internal boundaries,
$m=\lfloor H/(\log n)^{100}\rfloor$ with $H=n/\mathrm{scale}(n)$,
$c=\lfloor 3nw_b\rfloor$, weight floor $d=pm/8$ and
$\tau=n^{-3/50}$. Here $p=e^{-6}/4$. Outside one measurable event
of iid probability at most $2/n^4$, all blocks satisfy the initial
bridge and spacing bounds above and all broad switches are fully on
throughout the signed time interval.
[<code>Broad.sizes</code> and <code>Broad.Sizes.budget</code>](../lean/HistogramAIC/LikelihoodBroadSchedule.lean)
use $\sqrt n(\log n)^2\le m\le nw_b/128$ eventually. The coarse
inequalities $e_c,e_{2m}\le m$ suffice to verify activation.
The sharper expressions for $B$ and $D$ remain in the conclusion
for the reward estimates. Build with
<code>lake build HistogramAIC.LikelihoodBroadSchedule</code>.
No human has read this proof.

**Lean.** [<code>Broad.approximation_event</code>](../lean/HistogramAIC/LikelihoodBroadApprox.lean)
bounds the broad velocity along the motion by comparison with the
initial centered residual $C$. On the same event as above, simultaneously
on every block, for $|s|\le\tau$ and every $x\in[l,r]$,
$$
 |v_s(\phi_s(x))-C(x)|\le D+18B\tau .
$$
[<code>Broad.field_group</code>](../lean/HistogramAIC/LikelihoodBroadApprox.lean)
expresses the velocity as a convex combination of the two endpoint
values of the moving bridge, with zero at either outer endpoint.
Order preservation keeps the tag between the corresponding endpoints.
[<code>Broad.Window.approx</code>](../lean/HistogramAIC/LikelihoodBroadApprox.lean)
uses the initial scan on each side of the tag, each containing at most
$2m$ observations. This costs $D$. The shift of either endpoint costs
at most $9\cdot 2B\tau$. No scan of the transported sample is needed.
Build with <code>lake build HistogramAIC.LikelihoodBroadApprox</code>.
No human has read this proof.

**Lean.** [<code>Broad.Ready.freeze</code>](../lean/HistogramAIC/LikelihoodBroadDerivative.lean)
compares the likelihood reward derivative on each bin with its
expression at the initial coordinates. Keep the actual velocity
$v_s(x)=\partial_s\phi_s(x)$ in both expressions. Write $S(\phi,v)$
for <code>Variation.slope</code> at time $s$, $k$ for the bin count
and $Q=n(D+36B\tau)/(2d)$. On the event above, for every ordered
pair of admissible cuts in a block and $|s|\le\tau$,
$$
 |S(\phi,v)-S(\mathrm{id},v)|\le 2kQ^2\tau+24nB^2\tau .
$$
For the width $w_s$ between the cuts,
[<code>Broad.Initial.cut_change</code>](../lean/HistogramAIC/LikelihoodBroadDerivative.lean)
uses $|w'_s|\le Qw_s$ and $Q\tau\le 1/2$ to bound the maximum width
by $2w_0$. Thus $|w_s-w_0|\le 2Q\tau w_0$, which controls the change
of denominator even at the width floor. The remaining terms use
$|v_s|\le 2B$, displacement at most $2B\tau$ and $f\ge 1/2$.
The next two steps compare the expression at the initial coordinates
with the centered log likelihood gap.
Build with <code>lake build HistogramAIC.LikelihoodBroadDerivative</code>.
No human has read this proof.

**Lean.** [<code>Broad.moment_eq</code>](../lean/HistogramAIC/LikelihoodBroadMoment.lean)
gives a discrete expression for the integral needed in the comparison.
On a bin $(l,r]$ with $k$ distinct observations put
$D(t)=N(l,t]-n(F(t)-F(l))$, $d=D(r)$ and
$P=\sum_{l<X_i\le r} D(X_i)$. Then
$$
 P=n\int_l^r D(t-)f(t)\,dt+(d^2+k)/2 .
$$
The term $k/2$ comes from counting each point at its own rank.
The proof sums the ranks and applies
[<code>observed_integral</code>](../lean/HistogramAIC/LikelihoodGapScan.lean)
to $f$. Only observations inside this bin must be distinct, so
repeated padding values are harmless.

**Lean.** [<code>Broad.Window.linear_gap</code>](../lean/HistogramAIC/LikelihoodBroadMoment.lean)
applies on a scanned block with strictly increasing observations
inside the block. Put $w=r-l$, $u=k/(nw f(r))-1$ and $e=e_K$ for
the count error bound at cap $K\ge k$. If $2e/(nw)+w\le 1/2$ then
$$
 \left|\mathrm{binGap}-\left(du+\frac{P}{nf(r)^2}\right)\right|
 \le 8(e+1)w^2+2|d|u^2+2(d^2+k)/n .
$$
The three terms bound the cost of replacing $1/f(t)$ by
$f(t)/f(r)^2$ in the prefix integral, linearizing the log ratio
and dropping the rank correction. The next result checks this
condition on long bins.
Build both results with <code>lake build HistogramAIC.LikelihoodBroadMoment</code>.
No human has read this proof.

**Lean.** [<code>Broad.slope_identity</code>](../lean/HistogramAIC/LikelihoodBroadComparison.lean)
compares the derivative at the initial coordinates with the same
discrete expression. Write $v$ for the velocity along the motion,
$R(z)=(v(z)-v(l))f(z)+D(z)/n$. Then
$$
 S(\mathrm{id},v)-du-\frac{P}{nf(r)^2}
 =-nu(R(r)+wv(l))-
 \sum_{l<X_i\le r}\left(\frac{v(X_i)}{f(X_i)}-
 \frac{v(l)}{f(r)}+\frac{D(X_i)}{nf(r)^2}\right).
$$
[<code>Broad.Window.compare</code>](../lean/HistogramAIC/LikelihoodBroadComparison.lean)
bounds $R$ using the initial bridge approximation. If $|v|\le U$
and $|R|\le R_*$ on the bin, each summand has absolute value at
most $4R_*+12Uw$.

**Lean.** [<code>Broad.long_event</code>](../lean/HistogramAIC/LikelihoodBroadComparison.lean)
combines these bounds with the cost of freezing coordinates.
For fixed $W\ge1$ and all sufficiently large $n$, outside an event
of iid probability at most $2/n^4$, the absolute difference between
the moving reward derivative and the initial centered gap is at most
<code>longCost</code>. This holds simultaneously for all blocks,
$|s|\le\tau$ and occupied bins between admissible cuts satisfying
the width floor, count cap $2\lceil 4WH\rceil$ and expected count
at least $H/(\log n)^8$. Since $f\le2$ this gives physical width
at least $H/(2(\log n)^8)$, sufficient for
<code>Broad.long_height</code> by the group size bound.
Build with <code>lake build HistogramAIC.LikelihoodBroadComparison</code>.
No human has read this proof.

**Lean.** [<code>Broad.Growth.long_rate</code>](../lean/HistogramAIC/LikelihoodBroadLimit.lean)
gives $\mathrm{longCost}=O((\log n)^{-40})$ for every fixed $W\ge1$.
Writing $L=\log n$, the local bound $R_*$ is $O(n^{-2/3}L^{-49})$
and the relative height bound is $O(n^{-1/3}L^9)$. In the endpoint
term the factor $n$ cancels both powers of $n$, leaving $L^{-40}$.
The estimates include rounding in the group size, block count and
count cap. [<code>Broad.long_uniform</code>](../lean/HistogramAIC/LikelihoodBroadLimit.lean)
therefore gives error at most any fixed $\varepsilon>0$ for all
sufficiently large $n$, simultaneously on the long bins and times
above, with the same $2/n^4$ failure bound. This handles the long-bin
part of the broad derivative comparison.
Build with <code>lake build HistogramAIC.LikelihoodBroadLimit</code>.
No human has read this proof.

**Lean.** [<code>Broad.tiny_uniform</code>](../lean/HistogramAIC/LikelihoodBroadTiny.lean)
gives a vanishing broad reward derivative on every eligible bin
of expected count $y\le n^p$ for fixed $0<p<1/3$, uniformly over
blocks and signed times, with failure probability at most $2/n^4$
eventually. There is no extra count cap in this result.
[<code>Broad.polylog_uniform</code>](../lean/HistogramAIC/LikelihoodBroadTiny.lean)
gives the paper's case $y\le (\log n)^P$ for any fixed real $P$
on the same scan and activation event as the long-bin comparison.

For $y\le M$ the initial width is at most $2M/n$, so the scan bounds
the count by $6M+6J$ and the moving width is at most $4M/n$.
[<code>Broad.Initial.tiny</code>](../lean/HistogramAIC/LikelihoodBroadTiny.lean)
bounds the absolute derivative by
$$
 (6M+6J)Q+4M(2Q+2B)+(6M+6J)4B.
$$
Here $Q=O(n^{-1/3}(\log n)^{51})$ controls the relative width speed
and $2B$ controls the velocity. This bound concerns only the broad
motion. The short motion still has to recover the gap on selected bins.
Build with <code>lake build HistogramAIC.LikelihoodBroadTiny</code>.
No human has read this proof.

**Lean.** [<code>Broad.speed_event</code>](../lean/HistogramAIC/LikelihoodBroadBound.lean)
proves the logarithmic bound for every occupied admissible bin under
the path count cap, including the intermediate short bins. For fixed
$W\ge1$, eventually outside a measurable event of iid probability at
most $2/n^4$, the absolute broad derivative is at most $C_W\log n$
per bin throughout the signed time interval in every block.
Summing gives <code>Speed</code> with unit charge $C_W\log n$ and
zero fixed charge.

[<code>Broad.Window.slope_le</code>](../lean/HistogramAIC/LikelihoodBroadBound.lean)
uses the initial coordinates. Put $D=|k-y|$, $V=|v(r)-v(l)|$ and
$w=r-l$. The difficult product is $DV/w$. The scan gives either
$D\le19J$ or $D^2\le49Jnw$. The first case uses $V\le2Qw$.
In the second, combine this speed bound with $V\le2(R_*+D/n)$
and $(nV-2D)^2\ge0$ to get
$$
 DV/w\le 2D^2/(nw)+2nQR_* .
$$
[<code>Broad.Growth.broad_rate</code>](../lean/HistogramAIC/LikelihoodBroadBound.lean)
uses the sharper bounds $Q=O(n^{-1/3}L^{151/3})$ and
$R_*=O(n^{-2/3}L^{-148/3})$ so $nQR_*=O(L)$.
Build with <code>lake build HistogramAIC.LikelihoodBroadBound</code>.
No human has read this proof.

**Lean.** [<code>Rule.total_lip</code>](../lean/HistogramAIC/LikelihoodCellExtension.lean)
gives a locally Lipschitz extension for each fixed initial sample,
$n>0$. Freeze the rank counts, eligibility tests and representatives
of distinct cuts. Evaluate the continuous switches at the moving
coordinates, floor the mass at $1/2$ inside the logarithm and the
tent denominator at $1/n$, and sum over labelled pairs. Clip the
total velocity to the radius bound divided by $n$.
[<code>Rule.motion_stable</code>](../lean/HistogramAIC/LikelihoodCellExtension.lean)
proves that for ordered nonoverlapping cells inside the block, at
every real time, every allowed pair passes the minimum width test
exactly when it passed initially. Near the cutoff both velocities
vanish. The cell collars keep a moving point far enough from the
ends that its partner must lie in the same cell, where the pair
switch shuts off the motion. Build with
<code>lake build HistogramAIC.LikelihoodCellExtension</code>.
No human has read this proof.

**Lean.** [<code>Rule.path_deriv</code>](../lean/HistogramAIC/LikelihoodCellAgreement.lean)
identifies the velocity along this flow with the short selector for
every sample of positive size, every tagged point and every real time
when the block lies in $[0,1]$ and the cells satisfy
<code>Rule.Layout</code> (ordered, possibly touching or degenerate).
Order and width stability preserve eligibility. The two floors are
inactive on eligible pairs. Each loser has a competitor whose
separation factor is zero, including all maximizers in a tie.
Consequently the sum gives exactly the selected profile, and the
radius bound makes the final clipping redundant. Build with
<code>lake build HistogramAIC.LikelihoodCellAgreement</code>.
No human has read this proof.

**Lean, conditional.** [<code>Rule.path_speed</code>](../lean/HistogramAIC/LikelihoodCellAgreement.lean)
and [<code>Rule.Initial.path_error</code>](../lean/HistogramAIC/LikelihoodCellAgreement.lean)
now give the preceding short speed and slope estimates for the
constructed motion. The speed lemma uses the count scan for the
block, $J\ge0$ and $0<\tau\le1$. The slope estimate requires
the initial margins, $n\delta\le1$ and
$4(2P+1)\tau\,\mathrm{radius}(P)\le n\delta$.
No human has read this proof.

**Lean.** [<code>Short.scheduled</code>](../lean/HistogramAIC/LikelihoodCellSchedule.lean)
supplies the scan and numerical margins for the short motion on the
decoded iid blocks. Write $L=\log n$. Take fixed natural exponents
$D,P,E$ with $E\ge2$, cell target $U=L^E$, rank cap
$\lfloor L^{D+2}\rfloor$, scaled length cap $L^{D+4}$, cell count
limit $\lfloor4U\rfloor$, original tolerance $1/(nL^P)$ and score
threshold $\theta-L^{-P}$. Divide each block of original width $b$
into $\lfloor nb/U\rfloor$ equal cells. Their scaled lengths lie in
$[U,1.1U]$ eventually. The scan gives at most $3.3U+6J\le4U$
observations per cell. For $D\ge1$,
[<code>Short.Scale.small_pair</code>](../lean/HistogramAIC/LikelihoodCellSchedule.lean)
also checks the rank and length bounds on legal bins with $y\le L^D$.

Outside one event of iid probability at most $2/n^4$, all blocks
satisfy <code>Speed</code> for every path count cap, width stability
and the scheduled price margin, simultaneously for every $\theta$.
This holds eventually for fixed positive $M,\gamma$. The time step
is $n^{-3/50}$. The iid bound does not give a failure probability
under the unconditioned Poisson law.

**Lean, conditional.** [<code>Short.Scale.controlled</code>](../lean/HistogramAIC/LikelihoodCellSchedule.lean)
also gives vanishing derivative error uniformly in signed time on
pairs satisfying <code>Rule.Initial</code>. The score, competitor,
edge and width margins in that condition require separate exception bounds.
Build with <code>lake build HistogramAIC.LikelihoodCellSchedule</code>.
No human has read this proof.

**Lean.** [<code>Rate.Insert.anchored</code>](../lean/HistogramAIC/LikelihoodInsertion.lean)
gives a fixed-sample alternative to the inserted-anchor estimate.
Fix up to $d$ observation labels including both endpoints. Impose a
measurable restriction $G$ on those coordinates. For $1\le K\le M$,
the probability of $G$ and a pair with count in $[1,K]$, mass length
in $[1/2,M]$ and excess at least $s$ is at most
$P(G)K(2M)^d e^{-s}$. Indeed, complete the fixed coordinates with a
fresh iid sample. Compared with using that entire fresh sample, at
most $d$ counts change. At each of the $K$ possible likelihood tilts
the log likelihood ratio changes by at most $d\log(2M)$.

[<code>Rate.Insert.pairs_bound</code>](../lean/HistogramAIC/LikelihoodInsertion.lean)
sums over ordered labels. For a deterministic measurable left-end
region $T$, the expected number of such pairs of length at most
$2M/n$ is at most $16nP(T)KM^3e^{-s}$ for $n>0$. The same bound
controls $t$ times the probability of at least $t$ pairs.
[<code>Rate.Insert.mem_witness</code>](../lean/HistogramAIC/LikelihoodInsertion.lean)
checks that the length cutoff and lower mass bound are automatic for
legal bins with mass length at most $M$ on regular samples.
Build with <code>lake build HistogramAIC.LikelihoodInsertion</code>.
No human has read this proof.

**Lean.** [<code>Short.Scale.exceptions</code>](../lean/HistogramAIC/LikelihoodCollar.lean)
specialises this estimate to the scheduled grid. Write $L=\log n$,
$d=\mathrm{scale}(n)$ and $s_0=2L/3-C\log L$ for natural $C$.
On a regular sample with the block scan bound, a legal observation
pair with excess at least $s_0$ and mass length at most $L^D$,
$D\ge1$, either has both endpoint margins required by
<code>Rule.Initial</code> in one cell or is counted by <code>Short.bad</code>.
This count uses $M=L^{D+2}$ and left anchors within $10L^{D+4}/n$
of a cell boundary. There are at most $n/L^E$ cells.

[<code>Short.Scale.boundary_bound</code>](../lean/HistogramAIC/LikelihoodCollar.lean)
bounds the iid mean of this count by $1280d/L^q$ whenever
$E\ge C+5D+13+q$ and the deterministic scale conditions hold.
At $q=8$, [<code>Short.Scale.tail</code>](../lean/HistogramAIC/LikelihoodCollar.lean)
bounds the probability of at least $d/L^4$ such pairs by $1280/L^4$.
Build with <code>lake build HistogramAIC.LikelihoodCollar</code>.
No human has read this proof.

**Lean.** [<code>Short.Scale.edge_test</code>](../lean/HistogramAIC/LikelihoodEdgeTest.lean)
handles the edge test on **all** observations of the cell. Under
the same regularity, scan and pair conditions, once the two endpoint
margins hold, failure gives a third label within $4/(nL^P)$ of a
boundary. Its distance from the left anchor is at most $2L^E/n$.
The factor $L^E$ here cancels the inverse cell size in the total
boundary mass. Hold all three labels fixed in the likelihood estimate.
[<code>Short.projection_le</code>](../lean/HistogramAIC/LikelihoodEdgeTest.lean)
bounds the number of affected pairs by the number of triples.

[<code>Short.Scale.edge_bound</code>](../lean/HistogramAIC/LikelihoodEdgeTest.lean)
bounds the iid mean triple count by $16384d/L^q$ for
$P\ge C+5D+11+q$ under the deterministic scale conditions.
At $q=8$, [<code>Short.Scale.edge_tail</code>](../lean/HistogramAIC/LikelihoodEdgeTest.lean)
bounds the probability of at least $d/L^4$ triples by $16384/L^4$.
Build with <code>lake build HistogramAIC.LikelihoodEdgeTest</code>.
No human has read this proof.

**Lean.** [<code>Short.Scale.width_test</code>](../lean/HistogramAIC/LikelihoodWidthTest.lean)
checks the width margin $4/(nL^P)$ around $1/n$ for every ordered
observation pair strictly inside the cell, outside a set counted by
<code>Short.widthCount</code>. The witness lies in the cell and
satisfies the regularity, scan, excess and mass conditions above.
For the witness itself, localise its right endpoint to a strip
centred at its left endpoint plus $1/n$. For any other pair choose
one endpoint outside the two witness labels. Given the other labels,
this endpoint lies in one of two strips shifted by $\pm1/n$ if the
test fails. [<code>Short.others_bound</code>](../lean/HistogramAIC/LikelihoodWidthTest.lean)
sums over the remaining endpoint, allowing it to coincide with
either witness label. The two coincidences contribute $2$ to the
factor $8L^E+2$.

[<code>Short.Scale.width_bound</code>](../lean/HistogramAIC/LikelihoodWidthTest.lean)
bounds the iid mean number of exceptional witnesses by $20736d/L^q$
for $P\ge C+E+6D+13+q$ under the deterministic scale conditions.
At $q=8$, [<code>Short.Scale.width_tail</code>](../lean/HistogramAIC/LikelihoodWidthTest.lean)
bounds the probability of at least $d/L^4$ by $20736/L^4$.
Build with <code>lake build HistogramAIC.LikelihoodWidthTest</code>.
No human has read this proof.

**Lean.** [<code>Short.Tie.band_length</code>](../lean/HistogramAIC/LikelihoodTieStrip.lean)
bounds the mass lengths giving a near tie. Write $A(r,y)$ for
the excess at count $r$ and mass length $y$. Its supporting line
at $y$ has slope $1-r/y$. Evaluating the line at $r$ shows that
$B|1-r/y|\ge1$ if $0<r,y\le B$ and $A(r,y)\ge1$. On either side
of $r$, the lengths at these levels with $|A(r,y)-t|<v$ have
diameter at most $2Bv$. Thus a free endpoint has probability at most
$16Bv/n$ per side. [<code>Short.Tie.event_bound</code>](../lean/HistogramAIC/LikelihoodTieStrip.lean)
sums over the two orientations, the two sides and both possible
counts, with $B=4L^E$ and $v=4/L^P$ in the scheduled application.

[<code>Short.Scale.tie_bound</code>](../lean/HistogramAIC/LikelihoodTieStrip.lean)
bounds the iid mean exceptional witness count by $655360d/L^q$
for $E\ge D+2$ and $P\ge C+2E+8D+17+q$ under the deterministic
scale conditions. At $q=8$, [<code>Short.Scale.tie_tail</code>](../lean/HistogramAIC/LikelihoodTieStrip.lean)
bounds the probability of at least $d/L^4$ by $655360/L^4$.
Under the same witness and scan conditions as the width test,
with $s_0\ge1+4/L^P$, [<code>Short.Scale.tie_test</code>](../lean/HistogramAIC/LikelihoodTieStrip.lean)
gives absolute score separation of at least $4/L^P$ from every
other eligible pair outside this exception. Competitors may tie
each other.
Build with <code>lake build HistogramAIC.LikelihoodTieStrip</code>.
No human has read this proof.

**Lean.** [<code>Short.Replace.best_menu</code>](../lean/HistogramAIC/LikelihoodReplacement.lean)
and [<code>Short.Replace.extract</code>](../lean/HistogramAIC/LikelihoodReplacement.lean)
give fixed-count optimality of any three consecutive bins on a
priced winning path. Their two inner cuts may be replaced while
retaining the rest of the path. The price cancels.

[<code>Short.Replace.compare</code>](../lean/HistogramAIC/LikelihoodReplacement.lean)
bounds the change in training reward from below. Let $[A,B]$ be
the cell, $N$ its count and $Q=4N+n(B-A)$. Suppose the old and new
inner cuts lie in the cell, $B-A\le\varepsilon\le1/4$, and both
old neighbour heights are within $\varepsilon$ of $f(A)$. The new
three-bin reward minus the old one is at least the change in the
middle bin's excess minus $2Q\varepsilon$. Indeed, use the old
neighbour heights as trial heights for both triples. In the middle
bin subtract its excess to leave the trial reward at its average
density. Outside the cell these trial fits agree. Inside it, comparison
with the constant height $f(A)$ costs at most $Q\varepsilon$ per
triple by the log Lipschitz bound on $[1/4,\infty)$.

**Lean, conditional.** [<code>Short.Scale.activate</code>](../lean/HistogramAIC/LikelihoodReplacement.lean)
combines this comparison with the scan, endpoint margins and three
exception tests above. Assume the triple's total count fits the cap,
the two flanks outside the cell are legal bins and the neighbour
bounds hold with $2Q\varepsilon<4/L^P$. A competitor ahead by
$4/L^P$ would improve the fit. Absolute separation therefore gives
the signed gap and all of <code>Rule.Initial</code>.
Build with <code>lake build HistogramAIC.LikelihoodReplacement</code>.
No human has read this proof.

**Lean.** [<code>Short.flanks</code>](../lean/HistogramAIC/LikelihoodFlanks.lean)
and [<code>Short.price_level</code>](../lean/HistogramAIC/LikelihoodFlanks.lean)
verify the deterministic margins eventually for fixed $E\ge2$, $P$
and $C$. If both neighbours have mass length at least
$2n\,\mathrm{longWidth}(n)$, the scan guarantees occupied flanks
after removing the cell. The height tolerance is the block count
error divided by $n\,\mathrm{longWidth}(n)$ plus the block width.
It is $O(n^{-1/5})$, enough for $2Q\varepsilon<4/L^P$.

[<code>Short.Scale.excluded_tail</code>](../lean/HistogramAIC/LikelihoodFlanks.lean)
combines the boundary, edge, width and tie tests on the iid sample.
For $E\ge C+5D+21$ and $P\ge C+2E+8D+25$, under the deterministic
grid conditions, the probability of at least $4d/L^4$ excluded
ordered pairs is at most $693760/L^4$.

**Lean, conditional.** [<code>Short.Flanks.fitted</code>](../lean/HistogramAIC/LikelihoodFlanks.lean)
gives a cell satisfying <code>Rule.Initial</code> for each unexcluded
short high pair on a fixed-count optimal block path with long
neighbours, under regularity, the block scan and the deterministic
margins. The total count in the three bins must still fit the
path's single-bin cap. The block count bound alone need not give
this for the smaller path cap.
Build with <code>lake build HistogramAIC.LikelihoodFlanks</code>.
No human has read this proof.

**Lean.** [<code>Short.Bisect.split</code>](../lean/HistogramAIC/LikelihoodBisection.lean)
proves that on a block with scan bound $J\ge1$, every legal bin
of width $d$ with $nd^3\ge10^6J$ can be split at an observation
in the middle third for a gain strictly above $J$. The scan bounds
the count errors on the bin and its left piece by $nd^2/100$.
If splitting earned at most $J$, the left count would also be
within $nd^2/100$ of its prediction under the pooled height.
The linear trend rules this out.

[<code>Short.Bisect.short</code>](../lean/HistogramAIC/LikelihoodBisection.lean)
applies the split to each bin of a priced winner with $p\le J$.
Splitting respects the cap. With $d_0=W/\mathrm{scale}(n)$, take
$J$ to be the larger of the price and the scan bound. When
$8\cdot10^6J\le nd_0^3$, every winning width is below $d_0/2$.
[<code>Short.Bisect.triple_cap</code>](../lean/HistogramAIC/LikelihoodBisection.lean)
then uses the original scan to bound the count across any three
consecutive bins by the scheduled single-bin cap.

**Lean, conditional.** [<code>Short.Flanks.winner</code>](../lean/HistogramAIC/LikelihoodBisection.lean)
removes the triple cap assumption in the activation result for
priced menu winners with $W\ge600$ and $8\cdot10^6p\le W^3x$,
$x=2\log n/3$. It retains the scan, regularity, schedule and
isolated high short pair conditions above.
Build with <code>lake build HistogramAIC.LikelihoodBisection</code>.
No human has read this proof.

**Lean.** [<code>Short.MergePrice.upper</code>](../lean/HistogramAIC/LikelihoodMergePrice.lean)
gives an upper price test using a smaller count threshold $H$.
Suppose the absolute reward of each bin with at most $H$ observations
is bounded by $C_H$, and the menu cap is at least $H$. At a price
above $3C_H$ any two adjacent bins with combined count at most $H$
could be merged profitably. Pairing consecutive bins within each
of $b$ blocks gives $H$ times the total winning count at most
$2n+bH$, allowing one unpaired bin per block.

[<code>Short.MergePrice.bracket_event</code>](../lean/HistogramAIC/LikelihoodMergePrice.lean)
takes $V\ge1$, $Vc\ge1$, $W\ge20000V$ and uses the trial and
low-price hypotheses of <code>Pair.bracket_event</code>. With
$H=2\lceil4nV/\mathrm{scale}(n)\rceil$, the merge test bounds
the total count by $\mathrm{scale}(n)/V$ at prices within one
mesh step below $400000V^3x$ or higher.
[<code>Short.MergePrice.trim</code>](../lean/HistogramAIC/LikelihoodMergePrice.lean)
discards prices above that ceiling and preserves the bracket for
every target in the count window, with the same spacing, winner
bound and exceptional event. Every remaining price satisfies the
bisection condition.
Build with <code>lake build HistogramAIC.LikelihoodMergePrice</code>.
No human has read this proof.

**Lean.** [<code>Short.Retain.local_best</code>](../lean/HistogramAIC/LikelihoodRetained.lean)
transfers optimality from the valid global fit to three consecutive
bins of a split path whenever all three occur in the fit. Their
shared endpoints force them to be consecutive there too. A replacement
with the same outer endpoints and bin count is tested in the original
fit, so the trivial cap of $n$ suffices.

**Lean, conditional.** [<code>Short.Retain.paired_damage</code>](../lean/HistogramAIC/LikelihoodRetained.lean)
uses the same good grid and scan hypotheses as <code>paired_scan</code>.
With $m$ joins the split paths have $k+1-m$ bins in total and retain
at least $k+1-5m$ original bins. Each of the at most $4m$ new bins
belongs to at most three overlapping triples. Thus at most $12m$
within-block triples lose the guarantee above.
[<code>Short.Retain.priced_damage</code>](../lean/HistogramAIC/LikelihoodRetained.lean)
keeps this bound on the same paths under the bracket and budget
hypotheses of <code>paired_price</code>.
[<code>Short.Flanks.retained</code>](../lean/HistogramAIC/LikelihoodRetained.lean)
activates the short motion on retained triples under the schedule,
regularity, scan and exception tests for an isolated high tiny bin
with long neighbours. Failure counts are handled separately.
Build with <code>lake build HistogramAIC.LikelihoodRetained</code>.
No human has read this proof.

**Lean, conditional.** [<code>Short.Bisect.extra_bound</code>](../lean/HistogramAIC/LikelihoodFitWidth.lean)
bounds the improvement from adding one bin to a valid global fit
with $j$ cuts. If $2/H\le j$ and every bin of width at most $2H$
has absolute centred reward at most $C$, the extra bin earns at most
$3C$. Indeed, merge a cheap adjacent pair on the competing path
and compare at the original count.
[<code>Short.Bisect.fit_width</code>](../lean/HistogramAIC/LikelihoodFitWidth.lean)
then gives $n(r-l)^3<10^6J$ for every fitted bin under the global
interval scan at level $J\ge\max(1,3C)$, since bisection would
otherwise beat this bound.

[<code>Short.Bisect.window_cap</code>](../lean/HistogramAIC/LikelihoodFitWidth.lean)
uses $H=V/\mathrm{scale}(n)$ with $V\ge1$, $Vc\ge4$ and
$W\ge20000V$. For $j+1\ge c\,\mathrm{scale}(n)\ge2$ this ensures
$2/H\le j$. Under <code>Sizes</code>, the geometry at $V$,
<code>Pair.Ready</code> at $W$ and validity, every fitted bin
has count at most $\lceil4nW/\mathrm{scale}(n)\rceil$.
This is the <code>Good.small</code> hypothesis for splitting.
Build with <code>lake build HistogramAIC.LikelihoodFitWidth</code>.
No human has read this proof.

**Lean.** [<code>Short.Blocks.event</code>](../lean/HistogramAIC/LikelihoodGoodBlocks.lean)
combines the price bracket and all the <code>Good</code> hypotheses
for the actual fitted paths. Use the constants of
<code>Short.MergePrice.bracket_event</code> with $Vc\ge4$.
For all sufficiently large $n$, outside one measurable set of iid
probability $O((\log n)^{-4})$, both conclusions hold simultaneously
for $c\,\mathrm{scale}(n)\le k+1\le M\,\mathrm{scale}(n)$.
Here $k$ counts cuts. The exceptional set is the one from the bracket.

[<code>Short.Blocks.good</code>](../lean/HistogramAIC/LikelihoodGoodBlocks.lean)
uses the interval scan at level $J$ to find an observation in every
interval of width $4J/n$. Thus we can split until the requested count
is reached, since $16kJ/n<1$ uniformly. This proves feasibility.
The same scan gives more than $6K$ observations per block, where
$K=\lceil4nW/\mathrm{scale}(n)\rceil$, and controls the rewards
needed for splitting and joining.
[<code>Short.Blocks.cost_rate</code>](../lean/HistogramAIC/LikelihoodGoodBlocks.lean)
bounds the resulting per-bin cost by $O(\log n)$.
Build with <code>lake build HistogramAIC.LikelihoodGoodBlocks</code>.
No human has read this proof.

**Lean.** [<code>Short.Slack.overlap</code>](../lean/HistogramAIC/LikelihoodLocalSlack.lean)
bounds the total gain from testing overlapping triples. For a fixed
block with right endpoint $B$, let $V(l)$ be the best priced score
on $(l,B]$ with the menu cap, and set $V(B)=0$. Give each path bin
$(l,r]$ the charge
$$
 V(l)-V(r)-(\mathrm{gain}(l,r)-p).
$$
It is nonnegative by appending an optimal suffix, and the charges
telescope to the loss against the priced optimum. Any admissible
replacement of three consecutive bins, even with a different bin
count, gains at most the sum of their charges. Each bin belongs
to at most three triples.

[<code>Short.Slack.count</code>](../lean/HistogramAIC/LikelihoodLocalSlack.lean)
therefore bounds the number of within-block triples admitting a
priced improvement of at least $\delta>0$ by $3\varepsilon/\delta$
when the paths together are within $\varepsilon$ of the menu value.
This applies to the near-optimal paths in <code>Retain.priced_damage</code>.
[<code>Short.Slack.merge</code>](../lean/HistogramAIC/LikelihoodLocalSlack.lean)
and [<code>Short.Slack.trial</code>](../lean/HistogramAIC/LikelihoodLocalSlack.lean)
give the tests for merging to one bin and moving both cuts, respectively.
[<code>Short.Slack.winner</code>](../lean/HistogramAIC/LikelihoodLocalSlack.lean)
gives zero upper bound for an exact priced winner. It remains to show
that the short runs and low-reward isolated bins supply enough
profitable replacements.
Build with <code>lake build HistogramAIC.LikelihoodLocalSlack</code>.
No human has read this proof.

**Lean.** [<code>Short.Strip.rate</code>](../lean/HistogramAIC/LikelihoodStripCost.lean)
bounds the likelihood cost of changing a trial height on a short
interval. Write $m$ for its count, $z$ for its width and $g,h$
for two population average heights. The log tangent inequality
bounds the gain from replacing $h$ by $g$ by
$2|g-h|\,|m-nzh|$, since $h\ge1/2$. If the heights come from
intervals in a triple of width $D$, the scan bounds the last
factor by the count fluctuation plus $nzD$. For
$D=O(1/\mathrm{scale}(n))$ and strip width at most a fixed
multiple of <code>longWidth</code>, the resulting cost is
$O((\log n)^{-3})$.
[<code>Short.Strip.small</code>](../lean/HistogramAIC/LikelihoodStripCost.lean)
makes this at most $1/6$ eventually for the width bound from the
menu count cap.

**Lean, conditional.** Assume the global interval scan, the menu
cap on the whole triple, and the strip width restriction above.
Write $A_1,A_2,A_3$ for the three empirical deviances.
[<code>Short.Strip.Small.move</code>](../lean/HistogramAIC/LikelihoodStripCost.lean)
tests a legal pair of replacement cuts. If the interval covering
both the old and new middle bins is such a strip, a new middle
deviance of at least $A_1+A_2+A_3+1+\delta$ certifies a gain of
at least $\delta$. The proof uses the old neighbours' population
averages as trial heights on the new neighbours.
[<code>Short.Strip.Small.absorb</code>](../lean/HistogramAIC/LikelihoodStripCost.lean)
certifies the same priced gain by merging the triple if its last
two bins form such a strip and $A_1+A_2+A_3+1+\delta\le 2p$.
These are sufficient tests.
Build with <code>lake build HistogramAIC.LikelihoodStripCost</code>.
No human has read this proof.

**Lean.** [<code>Short.Witness.event</code>](../lean/HistogramAIC/LikelihoodSpacingWitness.lean)
supplies simultaneous spacing trials for the short-bin comparison.
Write $L=\log n$, $x=2L/3$ and $w_0=$ <code>longWidth</code>.
Outside a measurable set of iid probability at most $n^{-4}$,
regularity and the global interval scan imply that every interval
of width at least $w_0/4$ in $[0,1]$ contains two observations
strictly inside it forming a legal one-observation bin of deviance
at least $x-14\log L$. The scan supplies enough observations for
a rank window of length $m=\lfloor nw_0/64\rfloor$. At threshold
$t=x-12\log L$, we have $m e^{-t}\ge8L$, so the simultaneous
rank-window bound applies. The singleton loses at most $\log t+5$
in passing from spacing to deviance.
[<code>Short.Witness.scheduled</code>](../lean/HistogramAIC/LikelihoodSpacingWitness.lean)
checks the size conditions eventually.

**Lean, conditional.** [<code>Short.Witness.move</code>](../lean/HistogramAIC/LikelihoodSpacingWitness.lean)
uses this trial immediately to the right of the middle bin's left
endpoint. Assume the scan, spacing and size conditions above and
the strip budget for $4w_0$. For a triple within the menu count
cap, suppose the middle and right bins have expected counts
at most and at least $2nw_0$, respectively. The left bin can
extend and the right bin keeps enough length for occupancy.
[<code>Short.Witness.total</code>](../lean/HistogramAIC/LikelihoodSpacingWitness.lean)
bounds the sum of
$(x-14\log L-1-A_1-A_2-A_3)_+$ over all such overlapping triples
by $3\varepsilon$ for paths within $\varepsilon$ of the priced
optimum. [<code>Short.Witness.winner</code>](../lean/HistogramAIC/LikelihoodSpacingWitness.lean)
gives zero for a priced winner. The next results control the neighbouring
deviances.
Build with <code>lake build HistogramAIC.LikelihoodSpacingWitness</code>.
No human has read this proof.

**Lean.** [<code>Short.LongGrid.tail</code>](../lean/HistogramAIC/LikelihoodLongGrid.lean)
bounds the probability of positive count and deviance at least $s$
by $2e^{-s}$ on a fixed interval of positive mass. On each side of
the mean, take the qualifying count closest to the mean and use
its likelihood ratio for the entire tail.
[<code>Short.LongGrid.event</code>](../lean/HistogramAIC/LikelihoodLongGrid.lean)
uses a physical mesh $w_0/L^6$, where $w_0=$ <code>longWidth</code>
and $L=\log n$. For fixed $W\ge1$, index intervals by start and
length up to the span bound for the menu cap. There are
$O(\mathrm{scale}(n)L^{28})$ tests. At level $48\log L$,
Markov's inequality gives at most $\mathrm{scale}(n)/L^{10}$
hits outside a measurable set of iid probability at most $L^{-4}$
for all sufficiently large $n$.

[<code>Short.LongGrid.inward</code>](../lean/HistogramAIC/LikelihoodLongGrid.lean)
rounds a bin of width between two mesh steps and the span bound
inwards, losing at most one step at either end.
[<code>Short.LongGrid.path</code>](../lean/HistogramAIC/LikelihoodLongGrid.lean)
and [<code>Short.LongGrid.across</code>](../lean/HistogramAIC/LikelihoodLongGrid.lean)
charge each hit by its right endpoint at most once across the
partition and blocks.
Build with <code>lake build HistogramAIC.LikelihoodLongGrid</code>.
No human has read this proof.

**Lean.** [<code>Short.LongGrid.uniform</code>](../lean/HistogramAIC/LikelihoodLongTransfer.lean)
transfers the grid bound to data-dependent long bins. For each
fixed $W\ge1$ and all sufficiently large $n$, outside a measurable
set of iid probability at most $L^{-4}$, the global interval scan
implies the following simultaneously for all families of paths
on the equal blocks with the menu cap. At most
$\mathrm{scale}(n)/L^{10}$ bins with expected count $Y\ge2nw_0$
have deviance above $2304\cdot48\log L$.

[<code>Short.LongGrid.transfer</code>](../lean/HistogramAIC/LikelihoodLongTransfer.lean)
uses $T=48\log L$. If the inner grid bin has deviance at most
$T$, its absolute centred count is at most $16\sqrt{TY}$.
The same bound holds on each removed strip by the global scan,
since each strip lies in an interval one mesh step wide.
Adding and using $A\le(k-Y)^2/Y$ for positive count $k$ gives
$A\le48^2T$ for the original bin. This deliberately loose constant
suffices for the long-neighbour test.
Build with <code>lake build HistogramAIC.LikelihoodLongTransfer</code>.
No human has read this proof.

**Lean.** [<code>Short.Isolated.event</code>](../lean/HistogramAIC/LikelihoodIsolated.lean)
combines the spacing and long-bin events. For fixed $W\ge1$ and
all sufficiently large $n$, the extra exceptional probability on
top of <code>Pair.Ready</code> is at most $2/L^4$.
[<code>Short.Isolated.lower</code>](../lean/HistogramAIC/LikelihoodIsolated.lean)
uses the two cuts from
[<code>Short.Witness.candidate</code>](../lean/HistogramAIC/LikelihoodSpacingWitness.lean)
at unchanged bin count. On a locally optimal triple with a short
middle bin and a long right neighbour this forces
$A_1+A_2+A_3+1\ge x-14\log L$. The strip error uses the span
bound at $4W$, which covers any three consecutive capped bins.
The replacement itself must satisfy the original optimisation cap.

**Lean, conditional.** Count within-block triples with expected
middle count at most $2nw_0$, both neighbouring expected counts
at least $2nw_0$, and middle deviance below $x-C\log L$.
Take $C\ge221200$ to cover the two loose long-bin bounds.
On the combined event,
[<code>Short.Isolated.Control.priced</code>](../lean/HistogramAIC/LikelihoodIsolated.lean)
bounds this count by $3\,\mathrm{scale}(n)/L^{10}$ for priced
winners satisfying the bisection price restriction.
[<code>Short.Isolated.Control.fitted</code>](../lean/HistogramAIC/LikelihoodIsolated.lean)
gives the same bound plus $12j$ on the split paths of a valid fit
with the retention guarantee for $j$ joins. Retained triples use
global optimality, so the split path needs no extra price comparison
for this test. Runs of adjacent shorts remain open.
Build with <code>lake build HistogramAIC.LikelihoodIsolated</code>.
No human has read this proof.

**Lean.** [<code>Short.Sharp.uniform</code>](../lean/HistogramAIC/LikelihoodSharpGrid.lean)
controls high-reward bins above the tiny cutoff. For fixed natural
$C,D$ with $D\ge C+29$ and all sufficiently large $n$, outside a
measurable set of iid probability at most $L^{-4}$, the global
interval scan implies the following simultaneously for every cap
and every collection of paths on the equal blocks. At most
$\mathrm{scale}(n)/L^{10}$ bins have both expected count at least
$L^D$ and deviance at least $x-C\log L$, where $L=\log n$ and
$x=2L/3$.

[<code>Short.Sharp.transfer</code>](../lean/HistogramAIC/LikelihoodSharpRounding.lean)
bounds the deviance lost by inward rounding by one. Evaluate the
original likelihood ratio at the original count-to-mass ratio on
all three pieces. On each removed strip, its log likelihood gain
is at most the absolute centred count times the absolute log ratio.
The scan bounds this product by $1/2$. The retained interval may
optimise its ratio again.
[<code>Short.Sharp.rounded</code>](../lean/HistogramAIC/LikelihoodSharpRounding.lean)
takes $i=\lfloor\log(n(r-l))\rfloor$ and mesh $e^i/(nL^6)$.
[<code>Short.Sharp.event</code>](../lean/HistogramAIC/LikelihoodSharpGrid.lean)
uses $O(nL^{13-D})$ grid tests at level $x-C\log L-1$.
Counting hits by right endpoint charges each at most once, even
when the tested paths depend on the sample.
Build with <code>lake build HistogramAIC.LikelihoodSharpGrid</code>.
No human has read this proof.

**Lean.** [<code>Short.Adjacent.uniform</code>](../lean/HistogramAIC/LikelihoodAdjacent.lean)
and [<code>Short.Adjacent.pair</code>](../lean/HistogramAIC/LikelihoodAdjacent.lean)
give a simultaneous charge for overlapping pairs. For all sufficiently
large $n$, outside a measurable event of iid probability at most
$n^{-4}$, the total charge on any paths through $j+1$ equal blocks
is at most $\mathrm{scale}(n)/L+2(j+1)$. At each cut count the
maximum number of disjoint exceptional observed pairs still possible
to its right. The drop across a bin, plus one for each unobserved
endpoint, is its nonnegative charge. A pair with combined charge
below one has combined deviance below twice the pair scan price
$P=\mathrm{Pair.price}(n)$, where $2P=x+O(\log L)$.
No human has read this proof.

**Lean, conditional.** [<code>Short.Adjacent.starts</code>](../lean/HistogramAIC/LikelihoodAdjacent.lean)
counts long–short–short triples assuming the pair bound, interval
scan, strip estimate at multiplier eight, and price margin
$2p\ge 2304\cdot48\log L+2P+1+\delta$. Supply a nonnegative
loss on triples such that below one the triple fits the cap and no
replacement saves $\delta$ or more. Then the number of starts is at
most the summed loss plus three times the sum of pair charges and
long-bin flags. Indeed, absorb just the first two shorts into their
left neighbour. This handles both parities. It leaves the length
of the run and runs at block boundaries to control.
Build with <code>lake build HistogramAIC.LikelihoodAdjacent</code>.
No human has read this proof.

**Lean.** [<code>Short.Run.schedule</code>](../lean/HistogramAIC/LikelihoodRunMerge.lean)
chooses a fixed even length $m=2q$ for $M,\gamma>0$ and $W\ge1$.
Eventually every price on the trimmed mesh satisfies both the
preceding start margin with $\delta=1$ and
$mP+m/6+1\le(m-1)p$. Indeed $p\ge P+\eta x$ with
$\eta=\gamma/(768M^3)$, so take $q>3/\eta$. The strip estimates
at multipliers $8$ and $4m$ and the count cap bound for merging
$m$ shorts hold on the same schedule.
No human has read this proof.

**Lean, conditional.** [<code>Short.Run.pay</code>](../lean/HistogramAIC/LikelihoodRunMerge.lean)
applies under the pair and interval scans to a consecutive stretch
of $m$ shorts with a feasible suffix, using the scheduled cap,
strip and price bounds. Either the stretch carries at least one
unit of pair charge or its summed suffix optimality gaps are at
least one. In the second case
[<code>Short.Run.merge</code>](../lean/HistogramAIC/LikelihoodRunMerge.lean)
uses the first alternative's failure to bound the sum of deviances
by $mP$ via disjoint pairs. Evaluating all bins at the population
average on their union costs at most $m/6$ beyond this sum.
The merged bin can optimise its height and saves $(m-1)p$ in
penalties. No flanking long bin is required, so this comparison
also works at block ends.
Build with <code>lake build HistogramAIC.LikelihoodRunMerge</code>.
No human has read this proof.

**Lean.** [<code>Short.Run.uniform</code>](../lean/HistogramAIC/LikelihoodRunCount.lean)
sums the run bounds. Fix $V\ge1$, $W\ge20000V$ and $M,\gamma>0$.
There is a fixed $m>0$ such that eventually, outside a measurable
set of iid probability at most $3/L^4$, the following holds on
<code>Pair.Ready</code>. For every trimmed mesh price and every
collection of capped paths on $j+1$ equal blocks whose total priced
score is within $\varepsilon$ of the block optimum, the number of
adjacent short pairs within blocks is at most
$$
 m\left(3d/L^{10}+4d/L+9(j+1)+4\varepsilon\right),
 \qquad d=\mathrm{scale}(n).
$$
Here short means expected count strictly below
$2n\cdot\mathrm{longWidth}(n)$. Overlapping pairs count separately.

[<code>Short.Run.count</code>](../lean/HistogramAIC/LikelihoodRunCount.lean)
works backwards, keeping an unfinished prefix of fewer than $m$
shorts. Each full stretch pays from its own bins. A shorter remainder
uses a long–short–short start or the one boundary allowance per block.
[<code>Short.Run.cap_of_flag</code>](../lean/HistogramAIC/LikelihoodRunCount.lean)
shows why approximate optimality suffices. If the triple has no
replacement saving one unit, bisection at price $p+1$ bounds all
three widths and hence their combined count. Otherwise the replacement
is already charged to the suffix gaps.
[<code>Short.Run.reduce</code>](../lean/HistogramAIC/LikelihoodRunCount.lean)
bounds any short-bin charge in $[0,1]$ by its isolated triple bounds
plus twice the pair count and two endpoints per block.
Build with <code>lake build HistogramAIC.LikelihoodRunCount</code>.
No human has read this proof.

**Lean.** [<code>Short.Activation.uniform</code>](../lean/HistogramAIC/LikelihoodActivation.lean)
and [<code>Short.Activation.rate</code>](../lean/HistogramAIC/LikelihoodActivation.lean)
combine the preceding tests. Keep the mesh hypotheses of
<code>Run.uniform</code> and take natural
$C\ge221200$, $D\ge C+29$, $E\ge C+5D+21$ and
$P\ge C+2E+8D+25$ (here $P$ is the switch exponent).
There is a fixed $m>0$ such that eventually, outside a measurable
set of iid probability at most $693766/L^4$, on <code>Pair.Ready</code>
at most $(50+40m)d/L$ short bins lack the following certificate.
The bin has expected count at most $L^D$, deviance at least
$x-C\log L$ and observed endpoints satisfying <code>Rule.Initial</code>
in a cell of its own block.

The bound holds simultaneously at all trimmed prices for the
scheduled equal blocks and capped paths of either kind below.

* [<code>Short.Activation.Ready.priced</code>](../lean/HistogramAIC/LikelihoodActivation.lean)
  uses the menu winners at that price.
* [<code>Short.Activation.Ready.fitted</code>](../lean/HistogramAIC/LikelihoodActivation.lean)
  uses paths within $d/L$ of the priced block optimum with at most
  $12j$ damaged triples relative to a valid fitted histogram, where
  $j$ counts block joins.

Count excluded pairs by their right endpoints, so the charge
telescopes across the blocks even for data-dependent paths.
The bound covers the initial motion certificate. Controlling
derivatives on bins without a certificate is a separate step.
Build with <code>lake build HistogramAIC.LikelihoodActivation</code>.
No human has read this proof.

**Lean.** [<code>Short.Pulse.regular</code>](../lean/HistogramAIC/LikelihoodTaperBound.lean)
gives a single spatial Lipschitz constant $C\ge1$ for the taper
at every legal gap width by rescaling a compactly supported function.
[<code>Short.Pulse.energy</code>](../lean/HistogramAIC/LikelihoodTaperBound.lean)
shows $y\log^2(y/k)\le32B^2J$ for positive mass $y$ and count $k$
if $A\le J$ and $|\log(y/k)|\le B$, $B\ge2$. For $y\le4k$
use the pilot log-square inequality. For $y>4k$ the deviance
already controls $y$.
No human has read this proof.

**Lean, conditional.** [<code>Short.Pulse.field</code>](../lean/HistogramAIC/LikelihoodTaperBound.lean)
uses the interval scan at level $J$, cell layout and displacement
budget <code>Short.Budget</code>. Take $B\ge2$ at least the log of
twice the rule's cap. For both signs of time up to the scheduled
duration, let $w$ be the moved distance between two points and
$V$ the absolute difference of their short velocities in the original
unit-interval coordinates. Then
$$
 V\le2CBw,\qquad nV^2\le512CB^2(J+1)w.
$$
The scan transfers to every moving winner at level $J+1$.
Multiply the taper's increment bound by its amplitude bound and
sum over at most two endpoint cells.
[<code>Short.Pulse.leading</code>](../lean/HistogramAIC/LikelihoodTaperBound.lean)
then gives $|k-y|V/w\le400CBJ$ for every initial legal bin at
$J\ge1$, using the initial count and mass. This is the leading
$O(L\log L)$ term at the scheduled cap and scan level. The
next estimate includes density variation and the observed sum.
Build with <code>lake build HistogramAIC.LikelihoodTaperBound</code>.
No human has read this proof.

**Lean.** [<code>Short.Pulse.uniform</code>](../lean/HistogramAIC/LikelihoodPulseSlope.lean)
bounds the full short-motion derivative. Fix $W\ge1$ and the three
exponents $D,E,P$. There is a constant $A>0$ such that for every
$\varepsilon>0$, eventually on any scheduled cell grid and any
block satisfying the interval scan, uniformly in the score threshold
index, capped legal bin and $|t|\le\tau$,

* the absolute derivative is at most $A L\log L$,
* on long bins it is at most $\varepsilon$,
* on bins with the activation certificate it differs from the
  initial <code>binGap</code> by at most $\varepsilon$.

[<code>Short.Pulse.estimate</code>](../lean/HistogramAIC/LikelihoodPulseSlope.lean)
uses the exact linear-density identity. With $w$ the moved width,
$V$ the absolute velocity increment and $y$ the initial expected
count, the absolute derivative is at most
$$
 (|k-y|+1)V/w + 2\,\mathrm{span}\,Q+2KQ/n,
$$
where $K$ caps the count, $\mathrm{span}$ bounds the initial
width and $Q/n$ bounds absolute velocity. The unit allowance
covers the change of expected count. For long bins use
$V\le2Q/n$ and $w\ge\mathrm{longWidth}(n)/2$.
[<code>Short.Pulse.limits</code>](../lean/HistogramAIC/LikelihoodPulseSlope.lean)
shows that the last two terms vanish on all capped bins and that
the full long-bin bound vanishes at every fixed log-power cap.
Build with <code>lake build HistogramAIC.LikelihoodPulseSlope</code>.
No human has read this proof.

**Lean, conditional.** [<code>Short.LocalData.fitted</code>](../lean/HistogramAIC/LikelihoodDecodedMotion.lean)
combines the two actual motions on decoded blocks. Keep the mesh
and exponent assumptions of <code>Activation.uniform</code>. For
each $\varepsilon>0$ and all sufficiently large $n$, outside a
measurable set of iid probability at most $693770/L^4$, on
<code>Pair.Ready</code> the following holds simultaneously. Take a
valid fit with $k+1\le Md$ bins and capped split paths with the
count identity, damage bound and gap comparison of
[<code>Retain.priced_damage</code>](../lean/HistogramAIC/LikelihoodRetained.lean).
Suppose their total priced score is within $d/L$ of the block
optimum at some trimmed price. Then
$$
 \left|\mathrm{Combined}(s,t)-\mathrm{gap}(k,X)\right|
 \le \varepsilon n^{1/3},\qquad |s|,|t|\le\tau .
$$
Here <code>Combined</code> sums fixed-path reward derivatives for
the broad motion at $s$ and the short motion at $t$. The gap is
for the original unsplit fit. The block test below supplies the score and split assumptions
under two deterministic budget inequalities.

[<code>Short.LocalData.initial</code>](../lean/HistogramAIC/LikelihoodDecodedMotion.lean)
transfers the initial certificate through the sorting permutation.
Although the edge test uses a closed cell, the decoded observations
are strictly above the block start, including the padding at two.
[<code>Short.LocalData.uniform</code>](../lean/HistogramAIC/LikelihoodDecodedMotion.lean)
also covers the exact menu winners. Before the split comparison
its error against the sum of bin gaps is at most
$2\varepsilon\sum_i q_i+\varepsilon n^{1/3}$ for block counts
$q_i$. The exceptional bins cost $O(d\log L)$ by
[<code>Short.LocalData.gap_rate</code>](../lean/HistogramAIC/LikelihoodDecodedMotion.lean)
and the two velocity bounds. This is $o(n^{1/3})$ since
$d=n^{1/3}/(2L/3)^{1/3}$.
Build with <code>lake build HistogramAIC.LikelihoodDecodedMotion</code>.
No human has read this proof.

**Lean.** [<code>Short.ScorePair.scores</code>](../lean/HistogramAIC/LikelihoodScorePair.lean)
constructs measurable scores from the two motions of the decoded
block record. The controls for the short motion, the nonempty mesh,
the positive time step and the nonnegative clipping height are parameters.
[<code>Short.ScorePair.stable</code>](../lean/HistogramAIC/LikelihoodScorePair.lean)
transfers width preservation back to every pair of allowed original cuts.
[<code>Short.ScorePair.sum_eq</code>](../lean/HistogramAIC/LikelihoodScorePair.lean)
identifies the derivative sum with the preceding comparison at equal
times, using uniqueness of the derivative for the short field.

**Lean, conditional.** [<code>Short.ScorePair.test</code>](../lean/HistogramAIC/LikelihoodScorePair.lean)
gives the fixed-path motion test given the block chains, the upper
clipping bound for each moved chain and the combined derivative error.
[<code>Short.ScorePair.clip</code>](../lean/HistogramAIC/LikelihoodScorePair.lean)
supplies that upper bound from the original block test and a decoded
speed bound $U$ with zero fixed charge, when the price is at least
$p$, the step times $U$ is at most $p-b$ and the clipping height is
at least $(p-b)B$. Here $b$ is the per-bin allowance and $B$ is the
count budget in the block test. The transfer preserves the chain's
actual edges, so the very same path is tested after decoding.
Build with <code>lake build HistogramAIC.LikelihoodScorePair</code>.
No human has read this proof.

**Lean.** [<code>Short.ScorePair.event</code>](../lean/HistogramAIC/LikelihoodScoreBudget.lean)
sets the clipping height to $|B|\,|C_0+P|$, with $B$ the scheduled
winner count bound, $C_0$ the reward bound at the path cap and $P$
the untrimmed top price. Under the mesh conditions in the declaration,
outside a measurable set of iid probability at most $2/n^4$,
<code>Pair.Ready</code> implies the following simultaneous guarantees.
At every mesh price the unperturbed score is exact whenever the menu
has the stated bracket. Every capped chain in every block stays below
the upper clipping height for either motion at all times in
$[-\tau,\tau]$. This includes the split fitted chain even if it does
not win at that price.

**Lean, conditional.** [<code>Short.ScorePair.local_event</code>](../lean/HistogramAIC/LikelihoodScoreBudget.lean)
gives <code>BlocksAt.Local</code> for these scores simultaneously over
$cd\le k+1\le Md$, with error $e=\varepsilon n^{1/3}$ and exceptional
iid probability $O(L^{-4})$. Keep the parameters of
<code>Blocks.event</code> and the exponents of <code>LocalData.fitted</code>.
The two remaining hypotheses for this local comparison are
$$
 3jC+3C(B+j)+9jC+Pj+\delta(j+1)B\le\tau e,
 \qquad Pj\le\tau e,
$$
where $j$ counts joins, $C$ is <code>Blocks.cost</code> and
$\delta=n^{-2}$. The theorem uses the retained split paths and
[<code>Short.ScorePair.slack</code>](../lean/HistogramAIC/LikelihoodScoreBudget.lean)
to put their price deficit within $d/L$. Concentration and the change of law enter separately.
Build with <code>lake build HistogramAIC.LikelihoodScoreBudget</code>.
No human has read this proof.

**Lean.** [<code>Short.ScorePair.fitted</code>](../lean/HistogramAIC/LikelihoodScoreRates.lean)
discharges both overhead inequalities. For fixed admissible window,
mesh and motion parameters and each $\varepsilon>0$, the scheduled
scores satisfy <code>BlocksAt.Local</code> with $e=\varepsilon n^{1/3}$
simultaneously for $cd\le k+1\le Md$ outside a measurable iid event
of probability $O(L^{-4})$.

The price premium is $\gamma L/(1152M^3)$. The pair allowance plus two
is eventually bounded by the block width times $d$, by the pair
fraction estimate at $W=1$. This gives $B=O(n^{2/25})$ in
[<code>Short.ScorePair.count_rate</code>](../lean/HistogramAIC/LikelihoodScoreRates.lean)
and clipping height $O(n^{2/25}L)$ in
[<code>Short.ScorePair.height_rate</code>](../lean/HistogramAIC/LikelihoodScoreRates.lean).
By [<code>Short.ScorePair.overhead_rate</code>](../lean/HistogramAIC/LikelihoodScoreRates.lean)
both left sides are $O(n^{1/3-2/25}L^{2/3})$. Dividing by
$\tau n^{1/3}$ leaves $O(n^{-1/50}L^{2/3})=o(1)$.
This proves the fitted local comparison. The mesh concentration and
population secant comparisons are separate steps.
Build with <code>lake build HistogramAIC.LikelihoodScoreRates</code>.
No human has read this proof.

**Lean.** [<code>Short.ScorePair.concentration</code>](../lean/HistogramAIC/LikelihoodScoreTail.lean)
applies the independent Poisson block bound to these scores. For
$e=\varepsilon n^{1/3}$, fixed $\varepsilon>0$ and all large $n$,
outside a measurable iid event of probability at most $n^{-4}$,
simultaneously at every trimmed price, the base score differs from its
Poisson mean by at most $\tau e$ and each signed score is at most
its Poisson mean plus $\tau e$.

Indeed the denominator in the exponential tail is
$O(n^{1/3+2/25}L^{5/3})$ by the block count and clipping height bounds.
Its product with $10L$ is eventually at most $(\tau e)^2$.
[<code>Short.ScorePair.tail</code>](../lean/HistogramAIC/LikelihoodScoreTail.lean)
absorbs the $O(n^2 L)$ prices and the $O(\sqrt n)$ cost of conditioning
on exactly $n$ observations into the resulting $n^{-10}$ bound.
[<code>Short.ScorePair.joint</code>](../lean/HistogramAIC/LikelihoodScoreTail.lean)
combines this with <code>ScorePair.fitted</code> on one iid event with
failure probability $O(L^{-4})$. The population secants and the mean
contribution from exceptional samples are treated separately.
Build with <code>lake build HistogramAIC.LikelihoodScoreTail</code>.
No human has read this proof.

**Lean.** [<code>Short.ScorePair.ordinary</code>](../lean/HistogramAIC/LikelihoodScoreExceptions.lean)
bounds the absolute optimism gap by $U=K n^{1/3}L^2$ simultaneously
over the window outside a measurable set $A$ of probability at most
$n^{-4}$. The fitted width argument
[<code>Short.Bisect.scan_window_cap</code>](../lean/HistogramAIC/LikelihoodFitWidth.lean)
and validity argument
[<code>Short.Blocks.basic_valid</code>](../lean/HistogramAIC/LikelihoodGoodBlocks.lean)
use just regularity and the ordinary scan for the random sample.
Thus $U$ still applies when the pair or bias scans fail outside $A$.
[<code>Short.ScorePair.budget</code>](../lean/HistogramAIC/LikelihoodScoreExceptions.lean)
charges the global bound on $A$ and $U$ on the $O(L^{-4})$ exceptional
set of <code>ScorePair.joint</code> outside $A$. Together these
contributions are $o(n^{1/3})$.
[<code>Short.ScorePair.Tuning.choose</code>](../lean/HistogramAIC/LikelihoodScoreExceptions.lean)
gives admissible fixed parameters for every $0<c\le M$.

**Lean, conditional.** [<code>Short.ScorePair.Tuning.consistency</code>](../lean/HistogramAIC/LikelihoodScoreExceptions.lean)
gives convergence to zero of the expected maximum absolute relative
error of the one-sample correction on this window, assuming
[<code>Short.ScorePair.Tuning.Population</code>](../lean/HistogramAIC/LikelihoodScoreExceptions.lean).
This is the remaining population secant condition for the scheduled
scores. For every fixed $\varepsilon>0$, eventually at every mesh
price, the three Poisson means must satisfy <code>SmoothAt</code>
with step $\tau$ and error $\varepsilon n^{1/3}$.
[<code>Short.ScorePair.Tuning.prices</code>](../lean/HistogramAIC/LikelihoodScoreExceptions.lean)
combines that condition with the two exceptional sets to obtain
<code>PriceEvents</code>.
Build with <code>lake build HistogramAIC.LikelihoodScoreExceptions</code>.
No human has read this proof.

**Lean.** [<code>Short.ScorePair.inverse</code>](../lean/HistogramAIC/LikelihoodScoreSecants.lean)
and [<code>Short.ScorePair.after</code>](../lean/HistogramAIC/LikelihoodScoreSecants.lean)
identify the inverse and the changed clipped score on every batch for
both scheduled motions. [<code>Short.ScorePair.secant_budget</code>](../lean/HistogramAIC/LikelihoodScoreSecants.lean)
uses increment limit $I=n^{3/100}$, variation limit $\delta=n^{-3/200}$
and exceptional probability $\eta=n^{-1/8}$. With $B_*$ the clipping
height, $2(j+1)(I\delta+8B_*\eta)=o(\tau n^{1/3})$.
The first term divided by $\tau n^{1/3}$ has power $-1/200$ in $n$.

**Lean, conditional.** [<code>Short.ScorePair.Tuning.population</code>](../lean/HistogramAIC/LikelihoodScoreSecants.lean)
proves <code>Tuning.Population</code> under the following two bounds,
eventually for each block and motion under the Poisson law.

* <code>Tuning.Changes</code> bounds the change in expectation of every
  measurable test of absolute value at most one by $\delta$ under
  the backward motion.
* <code>Tuning.Rare</code> bounds by $\eta$, for each mesh price,
  the probability that either signed clipped increment exceeds $I$
  in absolute value. The event is measurable in the block record alone.

Build with <code>lake build HistogramAIC.LikelihoodScoreSecants</code>.
No human has read this proof.

**Lean.** [<code>Short.ScorePair.test_event</code>](../lean/HistogramAIC/LikelihoodScoreTests.lean)
gives the decoded block tests and scan windows simultaneously outside
an iid event of probability at most $2/n^4$. The local pair bound
supplies the reserve for every competing path. This step needs no
aggregate bias estimate. [<code>Short.ScorePair.iid_jumps</code>](../lean/HistogramAIC/LikelihoodScoreTests.lean)
adds the broad speed event and uses the ordinary scan for the short
motion. Outside a common iid event of probability at most $4/n^4$,
both signed increments are bounded by $n^{3/100}$ for every block,
motion and mesh price. The step times either speed charge times the
larger of the winner and coarse count budgets is
$O(n^{1/50}L^q)$ for a fixed $q$.

**Lean, conditional.** [<code>Short.ScorePair.Tuning.rare</code>](../lean/HistogramAIC/LikelihoodScoreTests.lean)
reduces the Poisson increment estimate to <code>RecordTransfer</code>.
This asks that a measurable event of a single block record with iid
probability at most $4/n^4$ have Poisson probability at most $n^{-1/8}$.
[<code>Short.ScorePair.Tuning.of_transfer</code>](../lean/HistogramAIC/LikelihoodScoreTests.lean)
gives consistency in mean assuming this comparison and
<code>Tuning.Changes</code>.
Build with <code>lake build HistogramAIC.LikelihoodScoreTests</code>.
No human has read this proof.

**Lean.** [<code>Short.ScorePair.record_transfer</code>](../lean/HistogramAIC/LikelihoodRecordTransfer.lean)
proves <code>RecordTransfer</code>. Let $b$ be one block's width and
$\lambda$ its expected count. Under the Poisson law the count has
variance $\lambda$, so the probability of a deviation greater than
$\sqrt n$ is at most $\lambda/n\le 2b$. For each remaining count $k$,
the outside count is independent of the whole block record and has
mean $r=n-\lambda$. For large $n$, $b\le1/4$, $k<n$ and
$(n-k-r)^2\le n\le 2r$. By
[<code>Short.ScorePair.Transfer.near_atom</code>](../lean/HistogramAIC/LikelihoodRecordTransfer.lean)
the outside probability of $n-k$ is at least $e^{-2}$ times the
central Poisson atom at $n-k$, hence at least a constant times
$n^{-1/2}$. Intersecting with total count $n$ therefore bounds
each such slice by $O(\sqrt n)$ times the iid event probability.
Summing at most $n$ slices gives $2b+O(n^{-5/2})\le n^{-1/8}$
when the iid probability is at most $4/n^4$.
[<code>Short.ScorePair.Tuning.poisson_increments</code>](../lean/HistogramAIC/LikelihoodRecordTransfer.lean)
applies this to the signed score increments. The estimate is per
block, motion and price, as required for the expectation comparison.

**Lean, conditional.** [<code>Short.ScorePair.Tuning.of_changes</code>](../lean/HistogramAIC/LikelihoodRecordTransfer.lean)
gives uniform consistency in mean for $0<c\le M$ assuming only
<code>Tuning.Changes</code> for the fixed admissible tuning. The
next steps bound the change of law for both backward transports.
Build with <code>lake build HistogramAIC.LikelihoodRecordTransfer</code>.
No human has read this proof.

**Lean.** [<code>Short.ScorePair.MotionTest.change</code>](../lean/HistogramAIC/LikelihoodMotionTests.lean)
reduces the change of law to a bound on derivatives of smooth test
expectations. Fix the total Poisson count $m$ and keep the original
sample labels. Write $F_t$ for the flow of either scheduled motion
on one block. The group law holds even when $m$ differs from the
decoder length $n$. For $C^1$ tests $|g|\le 2$,
[<code>interchange</code>](../lean/HistogramAIC/LikelihoodMotionTests.lean)
differentiates $E_m g(F_t X)$ under the integral. If the absolute
derivative is at most $B_m$ throughout $[-\tau,0]$, the mean value
bound costs $\tau B_m$ at this count.
[<code>smooth_test</code>](../lean/HistogramAIC/LikelihoodMotionTests.lean)
extends the comparison to measurable tests bounded by one by
approximation under the sum of the two laws. Averaging gives cost
$\tau\sum_m P(N=m)B_m$.

**Lean, conditional.** [<code>Short.ScorePair.Tuning.of_flux</code>](../lean/HistogramAIC/LikelihoodMotionTests.lean)
gives uniform consistency in mean assuming <code>Tuning.FluxBudget</code>.
The required Poisson average of $B_m$ is at most $n^{9/200}$ for
each block and motion, since $\tau=n^{-3/50}$ gives cost at most
$n^{-3/200}$. The trace bounds below supply the required estimate.
Build with <code>lake build HistogramAIC.LikelihoodMotionTests</code>.
No human has read this proof.

**Lean.** [<code>iid_density</code>](../lean/HistogramAIC/LikelihoodProductDensity.lean)
identifies the labelled sample law with density $\prod_j(1/2+x_j)$
on $(0,1]^m$. Freeze a transport and a choice of raw indices or
padding for the decoder. Write $F_t^*$ for the resulting motion.
[<code>BoundedField.locally</code>](../lean/HistogramAIC/LikelihoodFlow.lean)
gives local Lipschitz dependence on initial conditions. Rademacher's
theorem and the flow identity then give
[<code>Transport.spatial</code>](../lean/HistogramAIC/LikelihoodFixedBranch.lean).
For fixed $t,g$, one null set suffices for every transport code
and index choice. Thus
[<code>Short.ScorePair.MotionTest.spatial</code>](../lean/HistogramAIC/LikelihoodSpatial.lean)
identifies the time derivative of $g(F_t X)$ with
$D(g\circ F_t^*)(X)v(X)$ almost everywhere for either scheduled
motion, taking the choices at $X$. The derivative on the right
keeps these choices fixed.

**Lean.** [<code>compact_derivative</code>](../lean/HistogramAIC/LikelihoodCompactDerivative.lean)
shows that a compactly supported Lipschitz function has integrable
directional derivative with integral zero. Differentiate the
translation-invariant integral using the Lipschitz constant on an
enlarged ball for domination.
Build with <code>lake build HistogramAIC.LikelihoodSpatial HistogramAIC.LikelihoodCompactDerivative</code>.
No human has read this proof.

**Lean.** [<code>DistanceCutoff.cancel</code>](../lean/HistogramAIC/LikelihoodDistanceCutoff.lean)
proves $\int_U\mathrm{div}\,v=0$ for a locally Lipschitz field on
the ambient sample space when $U$ is bounded and open with nonempty
complement $S$ and every $y\in S$ admits a two-sided path in $S$
with initial velocity $v(y)$. Use $r_k(x)=\min(1,k\,d(x,S))$.
For a nearest $y\in S$, translating $x$ by the displacement of
that path cannot increase $r_k(x)$. Hence $Dr_k(x)v(y)=0$ at
differentiability points. In the transition region,
$$
 |Dr_k(x)v(x)|\le k\|v(x)-v(y)\|\le K k\,d(x,S)\le K
$$
for one Lipschitz constant on an enlarged ball. This term tends
to zero pointwise almost everywhere. Dominated convergence applied
to $\mathrm{div}(r_k v)$ proves the claim, including at corners.

[<code>DistanceCutoff.branch_parts</code>](../lean/HistogramAIC/LikelihoodDistanceCutoff.lean)
applies the identity to $\rho(g\circ F_t^*)v$ with the labelled
product density. If the fixed branch fixes the padding value and
preserves $U$ for both signs of time, its inverse ensures the
required paths stay in $S$. This proves the first integration by
parts on such a region. Build with <code>lake build HistogramAIC.LikelihoodDistanceCutoff</code>.
No human has read this proof.

**Lean.** [<code>Short.ScorePair.MotionTest.Choices.cover</code>](../lean/HistogramAIC/LikelihoodLocalChoices.lean)
gives the open regions for both scheduled motions. Take the
interior of each set of distinct samples in $(0,1)^m$ having
specified decoder indices and transport. Sorting, counts, cell
membership and the width test use finitely many affine comparisons.
Each equality either holds identically or lies on a null affine
subspace. Thus the interiors cover almost every sample, including
cases where the decoder repeats its padding value. Distinct labels
give disjoint regions. Separability makes the nonempty family
countable. [<code>invariant</code>](../lean/HistogramAIC/LikelihoodLocalChoices.lean)
uses restart and the continuous inverse of each fixed branch to
show that the interior is preserved at every signed time.

[<code>Choices.identity</code>](../lean/HistogramAIC/LikelihoodLocalChoices.lean)
sums the integration-by-parts identity over these regions. For the
actual labelled velocity $v$, put $W=\mathrm{div}(\rho v)/\rho$.
Assuming $W$ integrable at fixed $m$, for $|t|\le 1$ and $C^1$
tests bounded by two the result is
$$
 \frac{d}{dt} E_m g(F_t X)=-E_m[g(F_t X)W(X)].
$$
At $m=0$ both sides vanish directly.
[<code>Choices.flux</code>](../lean/HistogramAIC/LikelihoodLocalChoices.lean)
therefore allows $B_m=2 E_m|W|$. The quantitative bound follows after
Poisson averaging below. Build with
<code>lake build HistogramAIC.LikelihoodLocalChoices</code>.
No human has read this proof.

**Lean.** [<code>Choices.finite_index</code>](../lean/HistogramAIC/LikelihoodDivergenceMoment.lean)
strengthens countability to finiteness for fixed $n,m$. The code
can store every decoded count in $\{0,\ldots,n\}$. On each region
the weighted field $\rho v$ has a Lipschitz bound on the ball of
radius two, and $\rho\ge 2^{-m}$ on the sample cube.
[<code>Choices.integrable</code>](../lean/HistogramAIC/LikelihoodDivergenceMoment.lean)
and [<code>Choices.square</code>](../lean/HistogramAIC/LikelihoodDivergenceMoment.lean)
give integrability of $W$ and $W^2$ at every count, discharging
the integrability assumption above. These bounds depend on $m$.

**Lean, conditional.** [<code>Short.ScorePair.Tuning.of_moment</code>](../lean/HistogramAIC/LikelihoodDivergenceMoment.lean)
proves uniform consistency in mean for $0<c\le M$ assuming
<code>Tuning.MomentBudget</code>. For each block and both motions
the remaining condition is eventual convergence of the series with
the bound
$$
 4\sum_{m\ge0} P(N=m) E_m W^2 \le n^{9/100},\qquad N\sim\mathrm{Poisson}(n).
$$
Indeed with $L=n^{9/200}$, the inequality
$2|W|\le L/2+2W^2/L$ supplies the required average of the
smooth test derivative bounds. The determinant argument below gives the reduction to Jacobians.
Build with <code>lake build HistogramAIC.LikelihoodDivergenceMoment</code>.
No human has read this proof.

**Lean.** [<code>Choices.Euler.mass_bound</code>](../lean/HistogramAIC/LikelihoodEulerStep.lean)
provides another route to the upper bound in (34). On a fixed
open region $U$ write $v$ for the corresponding branch velocity
and $H_t(x)=x+t v(x)$. For all sufficiently small signed $t$,
$$
 \int_U \left|\det(I+tDv(x))\frac{\rho(H_t(x))}{\rho(x)}\right|
 \,dP_m(x)\le P_m(U).
$$
The permitted neighbourhood of zero can depend on the region
and on both sample sizes. Local Lipschitz continuity on a compact
ball gives injectivity. The scalar step preserves order and fixes
the block endpoints. For the short rule it also fixes cell endpoints.
If an allowed gap is within $\delta$ of $1/n$, the guard freezes
both cuts. Otherwise displacements bounded by $\delta/2$ preserve
the width comparison. Thus the step keeps the decoder indices and
transport choice. The image may be bounded in mass by the whole set
with these choices, which differs from $U$ by a null set. The
change of variables is applied on the differentiability set of $v$.
Build with <code>lake build HistogramAIC.LikelihoodEulerStep</code>.
No human has read this proof.

**Lean.** [<code>Choices.Determinant.square_compare</code>](../lean/HistogramAIC/LikelihoodDeterminant.lean)
extracts the needed inequality from the mass bound. For a matrix
$A$, put $p(t)=\det(I+tA)$ and $q(t)=(p(t)-1)/t$ for $t\ne0$.
Since $p(t)p(-t)=\det(I-t^2 A^2)$,
$$
 \frac{p(t)+p(-t)-2}{t^2}
 =q(t)q(-t)-\frac{\det(I-t^2 A^2)-1}{-t^2}
 \longrightarrow (\mathrm{tr}\, A)^2-\mathrm{tr}(A^2).
$$
The first divided differences are uniformly bounded for $A$ in a
compact set and $0<|t|\le1$ by local Lipschitz continuity of the
determinant. Dominated convergence gives a nonpositive integral
of the limit whenever the integrals of $|p(\pm t)|$ are bounded
by the mass of the region for small $t$.

**Lean.** [<code>Choices.Trace.moment_le</code>](../lean/HistogramAIC/LikelihoodTrace.lean)
takes the block diagonal matrix with blocks $Dv$ and
$\mathrm{diag}(v_j/(1/2+x_j))$. Its determinant polynomial is
the signed Jacobian times the density ratio above, and its trace
equals $W$ almost everywhere. On each region the matrices are
bounded since the branch is locally Lipschitz on the ambient
space and $1/2+x_j\ge1/2$. Summing over regions gives, for both
scheduled velocities and every fixed count,
$$
 E_m W^2 \le E_m\left[\mathrm{tr}((Dv)^2)
   +\sum_j \left(\frac{v_j}{1/2+X_j}\right)^2\right].
$$
This proves the upper bound needed from the second integration
by parts in (34). It uses only first derivatives. The equality
in the paper argument is stronger.

**Lean, conditional.** [<code>Short.ScorePair.Tuning.of_trace</code>](../lean/HistogramAIC/LikelihoodTrace.lean)
gives uniform consistency in mean under <code>Tuning.TraceBudget</code>.
The remaining estimate bounds every finite Poisson-weighted sum
of the right-hand expectations by $n^{9/100}/4$, eventually for each
scheduled motion and block uniformly. Build with
<code>lake build HistogramAIC.LikelihoodTrace</code>.
No human has read this proof.

**Lean.** [<code>Choices.Sparse.scheduled</code>](../lean/HistogramAIC/LikelihoodSparse.lean)
shows that almost surely every zero velocity coordinate has a zero
Jacobian row. On a fixed branch both the coordinate and its absolute
value are differentiable almost everywhere. At a zero the absolute
value and its difference with the coordinate both attain a minimum.
Consequently [<code>Choices.Sparse.energy_le</code>](../lean/HistogramAIC/LikelihoodSparse.lean)
bounds the integrand on the right above by the number of moving
observations times $K^2+4B^2$ when the derivative has operator norm
at most $K$ in the sup norm and each speed is at most $B$.

**Lean.** [<code>Choices.Sparse.count</code>](../lean/HistogramAIC/LikelihoodSparse.lean)
recovers all within-block interval counts from the length-$n$ decoder
when the block contains at most $n$ points, even for a total draw
of size $m\ne n$. Under this same count condition
[<code>Choices.Sparse.support</code>](../lean/HistogramAIC/LikelihoodSparse.lean)
bounds the number moving under the short motion by the cell count
limit times the number of ordered observed pairs passing the width
and rank restrictions with score at least the rule threshold minus
one. The mass in this score uses $n$. A nonzero pulse supplies such
a pair, and its left endpoint identifies a unique cell.

**Lean.** [<code>Rate.Insert.fixed_shift</code>](../lean/HistogramAIC/LikelihoodInsertion.lean)
allows the score to use nominal mass $y=np$ while drawing $m$
points. At tilt $k/y$ the change of the compensator is
$(y-k)(n-m)/n$. Thus for $1\le k\le M$, $1/2\le y\le M$ the cost
is at most $M|n-m|/n$ in the exponent, in addition to the cost of
holding the labels fixed. Write $H$ for the rule's width cap,
$R$ for its rank cap, $L$ for its cell count limit, $t$ for its
threshold and $p_B$ for the block probability. When
$2H|n-m|\le n$,
[<code>Choices.Sparse.pairs_mean</code>](../lean/HistogramAIC/LikelihoodSparse.lean)
bounds the expected number of qualifying ordered pairs by $m^2 b$,
where $b=p_B(2H/n)R(4H)^2\exp(2-t)$. One unit in the exponent
comes from the smooth score switch and one from changing the mass.
For $p_B\le1/8$ these draws have $mp_B\le n/4$, so
[<code>Choices.Sparse.overflow_bound</code>](../lean/HistogramAIC/LikelihoodSparse.lean)
bounds the probability of decoder overflow by $\exp(-n/4)$.

**Lean, conditional.** [<code>Choices.Sparse.weighted_energy</code>](../lean/HistogramAIC/LikelihoodSparse.lean)
assumes $p_B\le1/8$ and a common almost sure derivative bound $K$
for the short velocity at every draw size. With speed cap $B$ from
the transport, every finite Poisson sum in the short part of
<code>TraceBudget</code> is at most
$$
 (L(2n)^2 b+8+8H^2)(K^2+4B^2).
$$
For the remaining draws $2H|n-m|>n$, charge all $m$ observations
and use $mn\le8H^2(m-n)^2$ and the Poisson variance.
Build with <code>lake build HistogramAIC.LikelihoodSparse</code>.
No human has read this proof.

**Lean.** [<code>Choices.Sparse.eventual</code>](../lean/HistogramAIC/LikelihoodSparseRate.lean)
proves the block probability condition eventually, uniformly in the
block, and compares the bound with $n^{9/100}/4$. Indeed, $p_B$
is at most twice the block length. The first factor above is
$O(n^{17/200})$ since the pair term costs $n^{2/25}$ times powers
of $\log n$. For any $K=O((\log n)^q)$ with fixed real $q$, the
second factor is $O(n^{1/400})$. The sum of these exponents is
$7/80<9/100$.

**Lean, conditional.** [<code>Tuning.of_split</code>](../lean/HistogramAIC/LikelihoodSparseRate.lean)
gives uniform consistency in mean under
<code>Tuning.ShortDerivative</code> and <code>Tuning.BroadTrace</code>.
The former requires a common polylogarithmic operator norm bound
almost surely at each draw size, uniformly over blocks for all
large $n$. The latter is the broad part of the trace budget.
Build with <code>lake build HistogramAIC.LikelihoodSparseRate</code>.
No human has read this proof.

**Lean.** [<code>Rule.Change.tent_change</code>](../lean/HistogramAIC/LikelihoodTentBound.lean)
bounds the change of the short tent by $(4+16S)d$ when both endpoints
and the evaluation point move by at most $d$. Here $S$ is a global
Lipschitz constant of the smooth transition. For the switch with
variable denominator $a=\max(1/n,\text{width})$, clip each argument
to $[0,1]$ before comparing. Multiplying the switch difference by
$a$ cancels the inverse width, and the tent height is at most $a$.

**Lean.** [<code>Rule.Change.Close.value_diff</code>](../lean/HistogramAIC/LikelihoodTentBound.lean)
bounds the fixed-label score change by $(12H+6)nd$ for an eligible
pair and samples in $[0,2]^n$, including padding.
[<code>Rule.Change.Gate.prod</code>](../lean/HistogramAIC/LikelihoodTentBound.lean)
adds the change bounds for factors of absolute value at most one.
[<code>Rule.Change.Close.gated</code>](../lean/HistogramAIC/LikelihoodTentBound.lean)
handles the product of the tent, the fixed-rank log ratio and a gate
changing by at most $knd$. For a cell of length $w/n$ the resulting
change is at most
$$
 [kJw+12w+J(4+16S)]d,\qquad J=\log(3n)+H.
$$
Build with <code>lake build HistogramAIC.LikelihoodTentBound</code>.
No human has read this proof.

**Lean.** [<code>Rule.Change.Close.strength_diff</code>](../lean/HistogramAIC/LikelihoodGateBound.lean)
and [<code>Rule.Change.Close.guard</code>](../lean/HistogramAIC/LikelihoodGateBound.lean)
bound the selector and guard when the displacement $d\le\delta$.
At most $L^2$ pairs compete in a cell with count limit $L$, and
at most $L^2$ ordered cut pairs can affect its guard. The edge
product uses the closed cell. If any observation equals its left
endpoint, the corresponding factor stays zero. Otherwise the
half-open count bounds the number of factors.

**Lean.** [<code>Rule.Change.Close.velocity</code>](../lean/HistogramAIC/LikelihoodGateBound.lean)
bounds the change of the clipped velocity by
$L^2[kJw+12w+J(4+16S)]d$ for a common cell length $w/n$,
where <code>gateCost</code> gives $k$ as a polynomial in
$L,H,S,(n\delta)^{-1}$. The labels stay fixed and the evaluation
point can also move by $d$. Each pulse vanishes within $1/n+\delta$
of the boundary, so only the cell containing the initial evaluation
point can contribute to either value. The estimate is independent of
the number of cells.
Build with <code>lake build HistogramAIC.LikelihoodGateBound</code>.
No human has read this proof.

**Lean.** [<code>Tuning.LocalBound.derivative</code>](../lean/HistogramAIC/LikelihoodShortDerivative.lean)
transfers the fixed-label estimate to the scheduled velocity. Almost
every draw has a neighbourhood where the decoder selects the same
coordinates, with constant padding, and the transport is unchanged.
The selection is nonexpansive in the sup norm. The local difference
quotient bound therefore controls the operator norm of the derivative
for every draw size, even when the decoder truncates a block.
[<code>Tuning.short_derivative</code>](../lean/HistogramAIC/LikelihoodShortDerivative.lean)
proves <code>ShortDerivative</code> since $L,H,w,(n\delta)^{-1}$
are bounded by fixed powers of the logarithm. This closes the
short-motion part of (34).

**Lean, conditional.** [<code>Tuning.of_broad_trace</code>](../lean/HistogramAIC/LikelihoodShortDerivative.lean)
gives uniform consistency in mean with only <code>Tuning.BroadTrace</code>
left to prove for the scheduled perturbations. This hypothesis bounds
the finite Poisson sums of the broad Jacobian and density terms by
$n^{9/100}/4$ uniformly in the block for all large $n$.
Build with <code>lake build HistogramAIC.LikelihoodShortDerivative</code>.
No human has read this proof.

**Lean.** [<code>Choices.Spacing.square_trace</code>](../lean/HistogramAIC/LikelihoodSpacingTrace.lean)
takes an injection from $N$ ranks to the raw observation labels.
Write $U$ for the matrix whose column $j$ shifts ranks $j$ and
higher by one, and $F$ for successive differences from a fixed
left endpoint. When the velocity is supported on these labels
and zero coordinates have zero derivative rows, telescoping gives
$Dv=UF Dv$. Cyclicity then gives
$\operatorname{tr}((Dv)^2)=\operatorname{tr}((F Dv U)^2)$.
The rectangular matrices leave out the last spacing and all
observations outside the block.
[<code>Choices.Spacing.entry_bound</code>](../lean/HistogramAIC/LikelihoodSpacingTrace.lean)
bounds an entry of $F Dv U$ by a local difference bound along
one such shift.

**Lean.** [<code>Choices.Spacing.energy_bound</code>](../lean/HistogramAIC/LikelihoodSpacingTrace.lean)
is a deterministic estimate for the project's rank groups. Suppose
$N$ is within the count cutoff and $1\le b\le N+1$ is the group
size parameter. If $F Dv U$ vanishes above the diagonal groups, its
diagonal entries have absolute value at most $D$ and the other
entries within each diagonal group at most $B$, the energy for
nonnegative observations and speed bound $V$ is at most
$$
 N(D^2+2b B^2+4V^2).
$$
Only products in the same group survive, and each group has at
most $2b$ spacings. Build with <code>lake build HistogramAIC.LikelihoodSpacingTrace</code>.
No human has read this proof.

**Lean.** [<code>Choices.Spacing.Moves.earlier_jump</code>](../lean/HistogramAIC/LikelihoodSpacingShift.lean)
shows that, with the activation factor unchanged, a shift in a later
group leaves earlier velocity differences unchanged. A shift of size
$t$ adds $t$ to one spacing and subtracts $t$ from the omitted last
spacing. Hence at most two weights change, each by at most $Sn|t|$.
For floor $d>0$ and initial bridge increment bound $D$,
[<code>Choices.Spacing.Moves.ordinary</code>](../lean/HistogramAIC/LikelihoodSpacingShift.lean)
uses <code>Broad.Initial</code> and unchanged activation to bound
the change of velocity difference $i$ under shift $j$ by
$$
 \frac{|t|}{d}\left[18+D\left(Sn\mathbf 1_{i=j}+2Sn/d\right)\right].
$$
This includes the last group through the denominator term.
[<code>Choices.Spacing.Moves.rough</code>](../lean/HistogramAIC/LikelihoodSpacingShift.lean)
also covers varying activation. It uses the deterministic bounds
$8$ for the bridge increment and $4S^2n/d$ for the change of
activation per unit displacement. Both estimates compare ordered
node arrays with the same rank plan. Build with <code>lake build HistogramAIC.LikelihoodSpacingShift</code>.
No human has read this proof.

**Lean.** [<code>Choices.Spacing.label_ae</code>](../lean/HistogramAIC/LikelihoodSpacingLabels.lean)
identifies the decoded ranks with distinct raw labels on a
neighbourhood of almost every draw when the decoded count $N<n$.
The labels exhaust the observations in the block. Shifting a suffix
of those labels therefore implements exactly the spacing perturbation.
[<code>Choices.Spacing.Moves.active</code>](../lean/HistogramAIC/LikelihoodSpacingLabels.lean)
keeps activation equal to one for $|t|\le 1/n$ under the witness
condition, since spacings of width at least $4/n$ stay at least $3/n$.

**Lean.** [<code>Choices.Spacing.scheduled_energy</code>](../lean/HistogramAIC/LikelihoodSpacingLabels.lean)
gives two almost sure bounds at every draw size for the actual broad
velocity when the count cutoff is below $n$. The bound
<code>ordinaryCost</code> uses the initial bridge and witness conditions.
The bound <code>roughCost</code> treats all ranks as a single group,
uses the unrestricted shift estimate, and needs neither condition.
If the count exceeds the cutoff or there are too few spacings,
the field vanishes and so does its energy almost surely. This
includes decoder overflow.
Build with <code>lake build HistogramAIC.LikelihoodSpacingLabels</code>.
No human has read this proof.

**Lean.** [<code>Choices.Spacing.strong_transfer</code>](../lean/HistogramAIC/LikelihoodSpacingTail.lean)
strengthens the block transfer for a record event of iid probability
at most $4/n^4$. Let $w$ be the block length and $r$ the mean
Poisson count. Apply
[<code>poisson_square_tail</code>](../lean/PseudoRegular/PoissonSquare.lean)
with $v=2nw\ge r$ and $x=4\log n$. Eventually $x\le v$ and
$4vx\le n$, so the probability of a count more than $\sqrt n$
from its mean is at most $2/n^4$. Summing the existing central
count bounds gives total probability at most
$2/n^4+n C\sqrt n\exp(2)(4/n^4)$ for a fixed $C$.
[<code>Choices.Spacing.exception</code>](../lean/HistogramAIC/LikelihoodSpacingTail.lean)
applies this to failure of the bridge or witness conditions.
[<code>Choices.Spacing.poisson_energy</code>](../lean/HistogramAIC/LikelihoodSpacingTail.lean)
bounds each finite sum by <code>ordinaryCost</code> plus this
probability bound times <code>roughCost</code>.
Build with <code>lake build HistogramAIC.LikelihoodSpacingTail</code>.

**Lean.** [<code>Mean.broad_trace</code>](../lean/HistogramAIC/LikelihoodCICConsistency.lean)
closes the broad motion estimate for every admissible tuning.
The ordinary cost is $O(n^{17/200})$. On exceptional draws the
rough cost is $O(n^{11/5})$, multiplied by a probability bound
$O(n^{-5/2})$. Thus the exceptional contribution is $O(n^{-3/10})$.
Since $17/200<9/100$, the sum is eventually at most $n^{9/100}/4$.
Together with [<code>Tuning.short_derivative</code>](../lean/HistogramAIC/LikelihoodShortDerivative.lean)
this proves the two estimates used by <code>Tuning.of_split</code>.
[<code>Mean.cic_consistency</code>](../lean/HistogramAIC/LikelihoodCICConsistency.lean)
chooses the tuning and concludes the one-sample limit.
No human has read this proof.
No human has read this proof.

**Lean.** [<code>Rule.restart</code>](../lean/HistogramAIC/LikelihoodCellInverse.lean)
shows that for the same cell layout the entire velocity function
is unchanged if the initial data are recomputed at any time along
the short motion. For repeated observations, strict monotonicity
preserves the set of labels representing each cut, hence also the
chosen representative. The product over distinct cuts reindexes
by the increasing motion.
[<code>Rule.move_inverse</code>](../lean/HistogramAIC/LikelihoodCellInverse.lean)
therefore inverts the sample-dependent shift at time $t$ by the
shift at $-t$ for every finite batch, using the first $n>0$ decoded
slots of the specified grid block, with padding when necessary.
Build with <code>lake build HistogramAIC.LikelihoodCellInverse</code>.
No human has read this proof.

**Lean.** [<code>Rule.path_meas</code> and <code>Rule.move_meas</code>](../lean/HistogramAIC/LikelihoodCellMeasurable.lean)
give measurability at every fixed time for the moved sample and
the shifted batch, respectively, for the preceding layouts. For
each cell, record its count, the counts and eligibility of labelled
pairs, membership of points in the closed and open cell, and the
order comparisons. These data take countably many values. The
order determines which labels coincide. Taking one representative
of each distinct interior point recovers the product of width
switches, since every factor involving a cut outside the open
cell is one. Thus each part of this measurable partition uses
one fixed transport. Build with
<code>lake build HistogramAIC.LikelihoodCellMeasurable</code>.
No human has read this proof.

**Lean, conditional.** [<code>Rule.comparison</code>](../lean/HistogramAIC/LikelihoodCellMeasurable.lean)
supplies the short part of <code>Moves.Comparison</code> when the
motion is the constructed path on the decoded block. It assumes
the expectation change bound for the backward shift, and the
block tests and count scan off a measurable event of probability
at most $\eta$. For $J\ge0$, $0<\tau\le1$, use the preceding
price and cost bounds with $U=\mathrm{charge}(J,\mathrm{radius}(P))$
and $V=0$. The scheduled comparison above supplies the needed bound.
No human has read this proof.

**Lean, conditional.** [<code>Moves.smooth</code>](../lean/HistogramAIC/LikelihoodSecant.lean)
applies this comparison to the actual clipped score definitions.
For each mesh price require the preceding hypotheses for each motion
and each of $b$ blocks, with $2b(L\delta+8B\eta)\le\tau e$.
The resulting absolute second difference bound gives
<code>SmoothAt</code> by using the two constant secant slopes on the
two half intervals, centred at their midpoint. In particular the
exceptional-set cost is charged at the full clipping scale. The scheduled proof above handles the
field regularity, increments, change of law and numerical budget.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodSecant</code>.

**Lean, conditional.** In [the mesh file](../lean/HistogramAIC/LikelihoodMesh.lean)
<code>Mean.random_of_independent</code> gives the
[one-sample limit](#consistency-of-the-random-correction)
under <code>IndependentEvents</code>. This replaces the concentration
part of [the price hypotheses](#pricing-finite-block-paths-in-lean)
by the representation above and includes the displayed tail cost
in the probability budget. Its hypotheses include the histogram-specific
representation, numerical budgets, scan, local comparison and
smoothing estimates. Build with
<code>lake build HistogramAIC.LikelihoodMesh</code>.
No human has read this proof.

#### Pricing finite block paths in Lean

**Lean.** [The finite price comparison](../lean/HistogramAIC/LikelihoodPrice.lean)
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Menu.Bracket.compare</code>
works directly on the price mesh in (32). Each of $b$ blocks
offers a nonempty finite set of pairs (count, reward). Let
$W(p)$ be the sum of their maximal rewards after subtracting
$p$ times count. Choose one winner per block at each price.
Assume their counts lie in $[0,B]$, the total counts bracket
$k$ on the mesh and consecutive prices differ by at most $h$.

For a global reward $T$ and a split reward $F$ of count $k'$,
suppose at every mesh price $p$ that

* any mixture of block winners of total count in $[k,k+B]$
  has priced reward at most $T-pk+J$,
* $T-pk\le F-pk'+S$.

Then some mesh price satisfies
$$
 W(p)\le F-pk'+J+S+hbB.
$$
Indeed take the last price with winning count at least $k$.
If necessary move to its successor one block at a time. Each
count decreases weakly, so one can stop within $B$ above $k$.
At the old price the total shortfall of the mixture is at most
$h$ times the old count. This avoids differentiating the maximum
and needs no genericity of the prices. No human has read this proof.

**Lean, conditional.** In the same file
<code>Mean.random_of_prices</code> gives the
[one-sample limit](#consistency-of-the-random-correction)
from <code>PriceEvents</code>. Build with
<code>lake build HistogramAIC.LikelihoodPrice</code>.
The proof of <code>blocks_of_prices</code> discharges
<code>BlockBounds</code> from the following inputs.

* <code>BlocksAt.Local</code> uses the finite comparison with
  $T$ equal to actual training gain. It requires block winners
  bracketing $k$, bounds on joining and splitting, and the
  derivative estimate for the summed reward along the two motions.
  <code>moved</code> obtains both signed tests by the mean value
  theorem applied to this fixed path.
* For the mean block values, <code>SmoothAt.second</code> derives
  the second difference from an integral representation whose
  slopes stay within half the error budget of one common value.
  The scheduled proof above uses the two secant slopes
  to give such a representation.
* The hypothesis also requires simultaneous concentration on the
  mesh and the stated probability budgets. On the larger failure
  set the ordinary scan bounds the gap. On the rarer failure
  set Lean proves the deterministic $2nH$ bound. A single good
  sample bounds the deterministic centres for all counts.

No human has read this proof.

#### Histogram block paths in Lean

**Lean.** The [histogram comparison](../lean/HistogramAIC/LikelihoodBoundary.lean)
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Good.pricing</code>
gives the finite version of (32). On the unit interval take $n>0$,
$f(x)=1/2+x$, minimum width $1/n$ and a valid maximum likelihood
fit with $j+1$ bins. Divide $[0,1]$ into $m+1$ contiguous blocks
of positive length (<code>equal_blocks</code> supplies the equal grid).
Suppose each fitted bin has at most $K$ observations and each
block has more than $6K$. Here $h,H$ are auxiliary lengths in
**unit interval coordinates**. Require

* $1/n\le h/4$, $jh<1$, and an observation in every $(a,a+h/4]$
  inside the domain,
* $H>0$, $2/H\le j$, and $|F_I|\le C$ with $C\ge0$ on occupied
  bins of admissible width with count at most $4K$ **or** length
  at most $2H$.

Use [paths](../lean/HistogramAIC/LikelihoodSegment.lean) with
fixed block ends and interior observation cuts. The
[menu](../lean/HistogramAIC/LikelihoodMenu.lean) offers every
such path with occupied bins of width at least $1/n$ and count
at most $2K$. It records the number of bins and the sum of $F_I$.
<code>mem_choices</code> proves exact enumeration. Each bin consumes
at least one observation, so the block count bounds recursion depth.
An empty menu gets a zero option, unused here. In <code>fitted</code>
the cumulative offset $n(t+t^2)/2-\sum_{X_i\le t}\log f(X_i)$
telescopes, giving exactly the training gain $T$.

* [Splitting](../lean/HistogramAIC/LikelihoodCutBlock.lean)
  (<code>split_blocks</code>) replaces the crossing bin and its two
  neighbours by two bins, absorbing each fragment into its neighbour.
  The mass assumption leaves room for the next edit. The same rule
  works at an exact cut. The split has $k'=j+1-m$ bins and reward
  $F\ge T-5mC$.
* [Joining](../lean/HistogramAIC/LikelihoodJoinBlock.lean)
  (<code>join_blocks</code>) merges the two bins touching each
  boundary. It loses $m$ bins and at most $3mC$ in reward.
  No bin then contains more than $4K$ observations.
* [Count repair](../lean/HistogramAIC/LikelihoodRestore.lean)
  (<code>Trade.restore</code>) splits long bins without loss or
  merges short adjacent pairs for at most $3C$ each. The density
  of observations gives an admissible cut in any bin of length
  at least $h$. The two length thresholds guarantee a suitable
  edit at every step. Thus any selection with total count in
  $[j+1,j+1+B]$ has reward at most $T+J$, where
  $J=3mC+3C(B+m)$.

Assume the [mesh hypotheses](#pricing-finite-block-paths-in-lean)
with count target $j+1$, count bound $B$, spacing bound $\delta$,
prices in $[0,P]$ and base values equal to these menu maxima.
If $J+5mC+Pm+\delta(m+1)B\le\tau e$ and $Pm\le\tau e$, some
mesh price satisfies
$$
 0\le W(p)-(F-pk')\le\tau e .
$$
The lower bound is <code>below_max</code>. Build with
<code>lake build HistogramAIC.LikelihoodBoundary</code>.
No human has read this proof.

**Lean, conditional.** For that same split, <code>Good.pricing</code>
also gives <code>BlocksAt.Local</code> assuming <code>Motion</code>.
This requires a differentiable summed reward starting at $2F$,
dominated after pricing by the two perturbed maxima at signed times
$\pm\tau$, with derivative within $e$ of the fitted gap throughout.
For sufficient conditions on the bracket see the
[endpoint tests](#bracketing-histogram-prices-in-lean). The path existence proof alone gives no probability estimate.
No human has read this proof.

**Lean.** For any valid fitted path,
[<code>Variation.gap_sum</code>](../lean/HistogramAIC/LikelihoodGapSum.lean)
identifies $Z_{j+1}$ exactly with the sum of the bin gaps used in
the dilation estimate. Each observed log ratio is counted once
and the population integral splits over the same right-closed bins.

[<code>Variation.paired_split</code>](../lean/HistogramAIC/LikelihoodGapSum.lean)
uses the hypotheses of <code>Good</code> above and a bound $D$ on
absolute bin gaps for legal bins with count at most $2K$. It gives
one split with $j+1-m$ bins, training gain at least $T-9mC$ and
summed bin gap within $9mD$ of $Z_{j+1}$. To see why the same split
works for both scores, run the splitting lemma with reward one on
original bins and zero elsewhere. At least $j+1-5m$ original bins
survive and at most $4m$ new bins occur. For any bin score $f$ with
$|f|\le C$, the proof accounts for each retained bin by summing
$C-f$ over original right endpoints up to each cut. These cumulative
sums telescope across blocks. Applying the bound to both signs of
the gap gives the stated absolute error.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodGapSum</code>.

**Lean.** The scheduled event already supplies the gap bound.
[<code>Variation.paired_scan</code>](../lean/HistogramAIC/LikelihoodGapScan.lean)
gives the same split for $n>0$ under <code>Good</code> and
<code>Pair.Ready</code> at any $W$, with $J$ the scheduled scan level
and $D$ given by the following estimate at cap $2K$.

For a regular sample satisfying <code>Scan</code> at cap $K$ and
level $J\ge1$, [<code>Variation.scan_gap</code>](../lean/HistogramAIC/LikelihoodGapScan.lean)
bounds the absolute gap of every legal bin in $[0,1]$ with count at
most $K$ by $20J(1+\log(100J))+3ES$, where $E$ and $S$ are the
prefix error and width bounds <code>Rate.err</code> and
<code>Rate.spanBound</code>. For count $k$ and expected count $y$,
[<code>Variation.gap_prefix</code>](../lean/HistogramAIC/LikelihoodGapScan.lean)
writes the gap as the count error times the fitted log ratio at the
right endpoint, plus the integral of the prefix count error divided
by the true density. The integral costs at most $2ES$. Replacing
the endpoint log ratio by $\log(k/y)$ costs at most $ES$.
For $k\le36J$ the width floor gives $y\ge1/2$ and the scan gives
$|k-y|\le13J$. For larger counts $y\ge k/2$, so the remaining
product is bounded by $2(k-y)^2/k\le18J$.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodGapScan</code>.

**Lean.** [<code>Good.price_paths</code>](../lean/HistogramAIC/LikelihoodBoundary.lean)
gives the price comparison above for any legal capped block paths
with the same count and training loss at most $S$, replacing $5mC$
by $S$ in the budget. In particular, under the hypotheses of
<code>paired_scan</code> and the mesh and budget hypotheses with
$S=9mC$, [<code>Variation.paired_price</code>](../lean/HistogramAIC/LikelihoodGapScan.lean)
gives the comparison and the gap bound on a single set of paths.
No human has read this proof.

**Lean.** For fixed $W\ge1$ and every $\epsilon>0$,
[<code>Variation.split_small</code>](../lean/HistogramAIC/LikelihoodGapScan.lean)
gives $9mD\le\epsilon D_n$ for all sufficiently large $n$ at
$m=$ <code>joins</code> and $K=$ <code>trialCap</code> for cell
width $W/D_n$, where $D_n=$ <code>scale</code>. The bound is
independent of the target count. The scheduled bin cost controls
the prefix term, so $D=O_W((\log n)^2)$ suffices because
$m\le D_n/n^{2/25}$. No human has read this proof.

**Lean, conditional.** For equal blocks and a
[<code>Moves</code> family](../lean/HistogramAIC/LikelihoodMotionScores.lean),
[<code>Moves.paired_local</code>](../lean/HistogramAIC/LikelihoodGapScan.lean)
gives <code>BlocksAt.Local</code> under the hypotheses of <code>paired_price</code> when
the clipping level is at least $B(C+|p|)$ at each mesh price $p$
and the chosen paths pass the motion test.
The test uses the map, width and upper clipping conditions of
<code>Moves.test</code>. Its derivative condition is now that the
summed slope differs from the sum of the split bin gaps by at most
$e-9mD$ throughout. This leaves the two motion estimates to prove
on those paths. Build with <code>lake build HistogramAIC.LikelihoodGapScan</code>.
No human has read this proof.

#### Bracketing histogram prices in Lean

**Lean.** In [the endpoint tests](../lean/HistogramAIC/LikelihoodBracket.lean),
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.dense_event</code>
gives a simultaneous spacing guarantee for $n>0$ independent observations
with density $1/2+x$. Outside one measurable event of probability at
most $n^{-3}$, every interval $(x,x+w]\subseteq[0,1]$ with
$$
 w\ge (8(2+\log n)+1)/n
$$
contains an observation. Test the $n$ windows of length $8(2+\log n)/n$
starting at $i/n$, $1\le i\le n$, shifting any overrun back to end at
one. Each misses with probability at most $n^{-4}$. Take the first
grid point strictly after $x$. This supplies both the count repair and
coarse trial spacing conditions when their quarter lengths meet the bound.
No human has read this proof.

**Lean, conditional.** In the same file <code>Tests.mesh</code> proves
the bracket required by <code>Good.pricing</code> from two disjoint pair
scans and one global trial. Here $T$ denotes the target **count**.
For prices $0\le p\le P$, take $\min(P,p+i\delta)$ for $0\le i\le M$,
with $\delta>0$ and $p+M\delta\ge P$. There are at most $M+1$ prices.
The total winning count is at least $T$ at $p$ and at most $T$ at $P$.
Every winning block count is at most $B$ throughout this mesh.

The precise tests are as follows. Use the preceding contiguous grid,
block mass $>6K$, and $|F_I|\le C$ with $C\ge0$ for occupied bins
of width at least $1/n$ and count at most $2K$. Choose $d>0$ with
$d/4\ge1/n$, every interval of length $d/4$ occupied and every interval
of length at most $2d$ containing at most $2K$ points. For every block
of length $s$ require $s\ge d/2$ and $s/d+1\le N$.

* **High price.** Require $P>C$ and $(m+1)(C+P)N\le(P-C)T$.
  The lemma <code>coarse</code> cuts at observations between $d$ and
  $5d/4$ from the current end until at most $2d$ remains. The final
  bin has width at least $d/2$. This gives at most $N$ bins in each
  block and priced reward at least $-(C+P)N$. Each winning bin costs
  at least $P-C$ net, proving the upper count bound.
* **Block count.** For any disjoint collection of touching pairs
  $I,J$ in one block, put
  $$
    D(a,b)=\sum [F_I+F_J-2a+b(|I|+|J|)]_+ .
  $$
  Use admissible occupied bins capped at $2K$ with an observation at
  the common cut. The two outer endpoints must be observations or fixed
  block ends. Require $A<p$ and
  $D(A,0)+C+|A|+(C+p)N\le(p-A)B$ for every such collection.
  Pair successive winning bins and charge any last bin separately
  (<code>Seg.paired</code>). Comparing with the coarse trial at $p$
  gives the cap there. Monotonicity gives it at higher prices.
* **Low price.** For $a\ge p$ and $E\ge0$ require $D(a,b)\le D_i$
  in block $i$, with $\sum_i D_i\le(m+1)E$, and $F_I\le a-b|I|+E$ for any admissible capped
  final bin starting at an observation or the block start. At total count at most $T$ the priced sum is at most
  $(a-p)T-b+2(m+1)E$, since the block lengths sum to one.
  Require a global observation-cut path capped at $K$ with $k$ bins
  and reward $v$ satisfying
  $$
    v-pk-5mC>(a-p)T-b+2(m+1)E .
  $$
  Splitting this path contradicts the upper bound at the low price.

The spacing estimate alone does not establish the scans or supply the
low-price trial. Build with <code>lake build HistogramAIC.LikelihoodBracket</code>.
No human has read this proof.

#### Disjoint pair scans in Lean

**Lean.** [The factorial bound](../lean/HistogramAIC/LikelihoodScan.lean)
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Witness.factorial</code>
allows the endpoints of a scan to depend on the sample. Take independent
measurable real coordinates on a probability space and $N$ possible
anchors. At each anchor list finitely many possible witnesses. Each
specifies a fixed set of coordinate indices and a measurable test of
just those coordinates. Suppose the sum of the test probabilities at
each anchor is at most $q\ge0$. The probability that $r$ distinct
anchors have successful witnesses with pairwise disjoint supports is
at most
$$
 \frac{(Nq)^r}{r!}.
$$
For a fixed anchor subset and a fixed choice of witnesses, discard
overlapping supports and use independence on the remaining choices.
Sum the products, now dropping the disjointness restriction on this
numerical sum. This costs at most $q^r$ per subset. The factorial
comes from counting subsets instead of ordered tuples.

**Lean.** In the same file <code>Side.tail</code> bounds the probability
of any event implying a crossing of $e^s$ by one of $R$ nonnegative
submartingales by a fixed finite horizon. If each terminal expectation
is at most one, Doob's inequality and a union bound give $R e^{-s}$.
For each of $d$ level splits, use $R$ processes on the left and $S$
on the right with log thresholds summing to at least $x$. Assume the
stopping outcomes on each side are mutually exclusive, their union
implies the corresponding crossing, and each left support is disjoint
from each right support at that anchor and split. Then
<code>Witness.level_budget</code> and <code>side_product</code> give
$q=dRS e^{-x}$. There is no multiplier for the number of stopping ranks.
No human has read these proofs.

**Lean, conditional.** <code>stopped_scan</code> applies these bounds to
[the pair excess](#bracketing-histogram-prices-in-lean) under
<code>Covers</code>. Fix the witness family. Assign each anchor and
coordinate a location. For each eligible pair $(u,y],(y,v]$, its
positive excess must be at most $U(v)-U(u)$ for a nondecreasing
function $U$, or at most that increment plus $C\ge0$ with a successful
witness centred at $y$ reading only coordinates located in $(u,v]$.
Then, except on a measurable event of probability at most
$$
 \frac{(NdRS e^{-x})^{m+1}}{(m+1)!},
$$
every covered packing on $(l,r]$ satisfies
$D(a,b)\le U(r)-U(l)+Cm$. The lemma <code>Pack.extract</code>
uses the half-open convention so adjacent pairs sharing an endpoint
still give disjoint coordinate sets. The exceptional event is fixed
before the packing is selected.

Build with <code>lake build HistogramAIC.LikelihoodScan</code>.
No human has read this proof.

#### Rate meshes in Lean

**Lean.** For independent rate-one exponential spacings let $Y_k$
be the sum of the first $k$ and put $A(k,y)=k\log(k/y)+y-k$.
The [one-sided scan](../lean/HistogramAIC/LikelihoodRates.lean)
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.scan</code>
bounds the probability that some $1\le k\le H$ with $k\le n$ and
$1/2\le Y_k\le n$ has $A(k,Y_k)\ge s$ by
$$
 2(M+1)e^{-(1-\delta)s},
 \qquad s\ge1,\quad 0<\delta\le1,\quad M\delta\ge\log(2n^2).
$$
Here $n\ge1$ is the mass scale, $H$ a finite rank horizon and $M$
a nonnegative integer. The bound is uniform in the horizon.

For fixed log rate $\theta$, <code>martingale</code> proves that
$\exp\{k\theta+(1-e^\theta)Y_k\}$ is a mean-one martingale in
the filtration of the first $k$ spacings. Multiplying the rate-one
density by one likelihood increment gives the density of rate
$e^\theta$. Independence of the next gap gives the martingale identity.

The grid in <code>detect</code> is geometric in absolute log rate.
At deviance at least one, $\theta_*=\log(k/y)$ satisfies
$1/n\le|\theta_*|\le2n$ by $\log u\le u-1$. Round its magnitude
down to $e^{j\delta}/n$ for some $0\le j\le M$, preserving sign.
The result is $u\theta_*$ with $1-\delta\le e^{-\delta}\le u\le1$.
The log likelihood ratio is concave in log rate and zero at zero,
so rounding retains at least $(1-\delta)A(k,y)$. Apply the
[one-sided maximal bound](#disjoint-pair-scans-in-lean) on both
signs. This proves the general scan with a larger grid than the
special short-length estimate in the [paper argument](#a-scan-on-observation-endpoints).
No human has read this proof.

**Lean.** The [two-sided scan](../lean/HistogramAIC/LikelihoodStops.lean)
<code>Rate.disjoint_pairs</code> allows $N$ anchors. Each specifies
two injective sequences of gap indices whose first $H$ indices are
disjoint across the two sides. Different anchors may use overlapping
sequences. Use the same bounds on ranks and masses as above. For
integer $p\ge0$, the probability of selecting $m$ distinct anchors
with combined left and right deviance at least $p+1$ at each and
mutually disjoint selected gap sets is at most
$$
 \frac{(Nq)^m}{m!},\qquad
 q=(p+1)[2(M+1)]^2\exp\{2-(1-\delta)p\}.
$$
One may choose $\delta=1/(p+1)$ and
$M=\lceil(p+1)\log(2n^2)\rceil$. The mesh then loses at most
one additional log unit in this exponent.

The lemma <code>localize</code> splits the required level into
$i,p-i$ by rounding down the left deviance and capping at $p$.
Each side stops at the first qualifying rank, which only shrinks
its support. The tests are measurable in those gaps and mutually
exclusive across stopping ranks. Below level one, time zero suffices
for the relaxed log threshold $(1-\delta)s-1$. This explains the
two units in the exponent. The factorial bound now applies even
when ranks and anchors are selected from the sample.
No human has read this proof.

**Lean, conditional.** In the same file <code>Rate.anchors</code>
provides the [packing bound](#disjoint-pair-scans-in-lean) for these
specific tests under <code>Covers</code>. For consecutive gaps
<code>Rate.conditional_pairs</code> bounds the iid probability of a
measurable event $E$ by $(Nq)^m/(m!\alpha)$ if an auxiliary sample
$X$ and event $D$ satisfy
$\Pr(D,X\in B)=\alpha P_{\rm iid}(B)$ for every measurable $B$,
$\alpha>0$, and $D\cap\{X\in E\}$ almost surely supplies the
$m$ disjoint pairs above. The two scans read consecutive gaps
backwards and forwards from each anchor, with room for $H$ gaps
before the first anchor. Independence is used only before conditioning.

The [fixed sample argument](#fixed-sample-spacings-in-lean) below
bypasses this representation for the pair scan. Build with
<code>lake build HistogramAIC.LikelihoodStops</code>.
No human has read this proof.

#### Fixed sample spacings in Lean

**Lean.** For $n\ge1$ iid observations from $f(x)=1/2+x$, write
$F(x)=(x+x^2)/2$, $Y_i=F(X_{(i)})$ in increasing order,
$Y_0=0$ and $G_i=n(Y_i-Y_{i-1})$, $1\le i\le n$. For every
measurable set $B$ of gap vectors, [the comparison](../lean/HistogramAIC/LikelihoodArrival.lean)
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.iid_transfer</code>
and <code>cost_bound</code> give
$$
 \Pr(G\in B)\le \frac{n!}{e^{-n}n^n}\Pr(Z\in B)
 \le e\sqrt n\,\Pr(Z\in B)
$$
for independent rate-one exponentials $Z_i$. The gap from the last
observation to one is excluded.

The CDF sends the sample to the uniform cube. Take a union over the
$n!$ permutations that could put it in increasing order. On the
ordered region the map from gaps to positions is lower triangular
with diagonal $1/n$. The gaps are nonnegative with sum at most $n$,
so the independent exponential density is at least $e^{-n}$ there.
The upper bound on the multiplier follows from monotonicity of
Stirling's sequence. No human has read this proof.

**Lean.** Use the [rate mesh](#rate-meshes-in-lean) with
$0<\delta\le1$, $M\delta\ge\log(2n^2)$ and integer $p\ge0$. Write
$q=(p+1)[2(M+1)]^2\exp\{2-(1-\delta)p\}$. For a bin $I=(u,v]$ put
$y_I=n(F(v)-F(u))$, let $k_I$ be its count, and set
$A_I=k_I\log(k_I/y_I)+y_I-k_I$. Consider pairs of touching
occupied bins, each of width at least $1/n$, with all three endpoints
observations. Call a pair large if $A_I+A_J\ge p+1$.
The [observation scan](../lean/HistogramAIC/LikelihoodPile.lean)
<code>Rate.iid_observed</code> and <code>Rate.iid_blocks</code> give
the following bounds for $m$ disjoint large pairs.

| Where the pairs must fit | Probability at most |
|---|---|
| Anywhere in the sample | $e\sqrt n\,(nq)^m/m!$ |
| In some block $(l,r]$ with $l\ge0$ and at most $N$ observations | $(n+1)e\sqrt n\,(Nq)^m/m!$ |

The [rank scan](../lean/HistogramAIC/LikelihoodIIDScan.lean)
<code>Rate.iid_pairs</code> first fixes a window of $N$ possible
middle ranks. The two runs of spacings extend backwards and forwards
from that rank. The sums telescope to the exact bin masses. Right-closed
counts make the two runs disjoint even at a shared cut. The block
bound takes a union over the $n+1$ possible starting ranks. Thus the
choice of block and of pairs may depend on the data.
No human has read this proof.

**Lean, conditional.** In the same [observation scan file](../lean/HistogramAIC/LikelihoodPile.lean),
<code>Rate.iid_block_pack</code> bounds the [price test](#bracketing-histogram-prices-in-lean)
$D(a,b)$ simultaneously for those blocks. Outside a measurable set
of probability at most the second row with $m+1$ in place of $m$,
$$
 D(a,b)\le U(r)-U(l)+2C(m+2).
$$
Here $U$ is nondecreasing, $C\ge0$, and every admissible bin in the
block under the chosen count cap must satisfy
$F_I+b|I|-a\le C$, where $F_I$ is the centred likelihood reward.
For bins with both ends observed additionally require
$$
 F_I-A_I+b|I|\le a-(p+1)/2+U(v)-U(u).
$$
Adding this bound across a pair shows that any excess above the
increment of $U$ requires a large pair. Charge the two possible
pairs at artificial block ends separately.

**Lean.** <code>Rate.residual_eq</code> in the same file gives, for
any occupied bin of admissible width in $[0,1]$,
$$
 F_I-A_I=\sum_{X_i\in I}\big[\log f((u+v)/2)-\log f(X_i)\big].
$$
No human has read this proof.

#### Residual bounds in Lean

**Lean.** For $n$ iid draws from $f(x)=1/2+x$ on $[0,1]$, write $G$
for its CDF. Let $h=1/k$ for an integer $k\ge4$, with $2nh\ge1$.
For each positive integer $q$ there is a constant $M_q$ and a random
nondecreasing function $U$ with integrable $q$th power of the total increment and
$$
 E[(U(1)-U(0))^q]\le M_q(\sqrt{2nh})^q.
$$
Almost surely, simultaneously for occupied bins $I=(u,v]$ with both
ends observed, $v-u\ge1/n$ and $G(v)-G(u)\le h$,
$$
 F_I-A_I\le U(v)-U(u)-n(v-u)^3/96.
$$
See [<code>Rate.mesh_residual</code>](../lean/HistogramAIC/LikelihoodEnvelope.lean).
Thus disjoint fitted bins share the same total error budget.

The [deterministic bound](../lean/HistogramAIC/LikelihoodResidual.lean)
<code>Rate.residual_upper</code> first gives the cubic term plus
$4D(v-u)$ for any such bin in $[0,1]$, where $D\ge0$ bounds
$|\#\{i:u<X_i<t\}-n(G(t)-G(u))|$ for all $u<t\le v$.
The cubic comes from integrating the loss of replacing the density by
its bin average. Integrating the count error against the derivative
of $\log f$ controls the random remainder.
<code>Rate.window_residual</code> applies the fixed-sample maximal
inequality in a CDF window of length $2h$, allowing one observation
at the left cut. Overlap windows at step $h$ and integrate each
window's error bound against twice the CDF increment inside it.
The sum gives $U$ since $f\ge1/2$. Its total increment is four
times the average of the window bounds. Apply Jensen to that average
and use [<code>OracleCount.fixed_sample_all</code>](../lean/Count/WindowMoment.lean)
for the $q$th moment in each window. No independence between the
overlapping windows is needed.

**Lean.** Under the same sampling and mesh assumptions, for $T>0$,
[<code>Rate.price_residual</code>](../lean/HistogramAIC/LikelihoodEnvelope.lean)
gives a measurable exceptional set of probability at most
$M_q(\sqrt{2nh}/T)^q$. Outside it one nondecreasing $U$ with
$U(1)-U(0)\le T$ satisfies the observed-end residual inequality in
<code>Rate.iid_block_pack</code> for the bins above, simultaneously for
every integer $p\ge0$ and real $a,b$ admitting $\rho\ge0$ with
$$
 b\le n\rho^2/96,\qquad \max(0,b\rho)\le a-(p+1)/2.
$$
For lengths above $\rho$ the cubic absorbs the slope. For shorter
bins the price slack suffices. No human has read these proofs.
Build with <code>lake build HistogramAIC.LikelihoodEnvelope</code>.

**Lean.** For the same iid law and $n\ge1$,
[<code>Rate.cap_mass_event</code>](../lean/HistogramAIC/LikelihoodEnvelope.lean)
converts an observed count cap into a mass cap. Outside one measurable
set of probability at most $n^{-3}$, simultaneously for all integers
$K\ge0$ and $0\le u\le v\le1$,
$$
 N((u,v])\le K \quad\Longrightarrow\quad
 G(v)-G(u)\le \frac32(K+1)\frac{8(2+\log n)+1}{n}.
$$
By the spacing bound, every interval of length $[8(2+\log n)+1]/n$
contains a point. A bin under the cap cannot contain $K+1$ disjoint
such intervals. Multiply the width bound by $\sup f=3/2$.
No human has read this proof.

**Lean.** The [grid bound](../lean/HistogramAIC/LikelihoodBudget.lean)
<code>Rate.grid_cap</code> removes the logarithmic loss for large caps.
For $n\ge1$, $h=1/k$ with $k$ a positive integer and $0\le K\le nh/12$
an integer, outside a measurable set of probability at most $72/(nh^2)$,
simultaneously for every $(u,v]\subseteq[0,1]$ with count at most $K$,
$$
 v-u\le 2h/3,\qquad G(v)-G(u)\le h.
$$
Every longer interval contains a whole cell of the regular $3k$-cell
grid. Its mean count $\mu$ is at least $nh/6$, so Chebyshev bounds
the probability of a count at most $K$ by $4/\mu$. Sum over cells.
No human has read this proof.

**Lean, conditional.** The [two price tests](../lean/HistogramAIC/LikelihoodBudget.lean)
use the same iid law and the [block scan](#fixed-sample-spacings-in-lean).
Use its $p,m,N,M,\delta$ with $0<\delta\le1$,
$M\delta\ge\log(2n^2)$ and denote its second probability bound for
$m+1$ pairs by $Q$. Each block lies in $[0,1]$ and contains at most $N$
points. Use occupied bins of width at least $1/n$ and count at most $K$.
Here $K$ denotes the actual cap, twice the splitting cap in the bracket.

* <code>Rate.local_event</code> excludes a measurable set of probability
  at most $Q$. In any such block $(l,r]$, take $A\ge(p+1)/2$ and
  $C,D\ge0$. Assume $F_I\le C$ and the open count error from
  <code>Rate.residual_upper</code> is at most $D$ on each eligible bin.
  Then $D(A,0)\le4D(r-l)+2C(m+2)$. Use the linear function $U(t)=4Dt$.
* <code>Rate.bias_event</code> uses the grid bound and the mesh and
  slope hypotheses of <code>Rate.price_residual</code> with budget
  $T>0$. Outside a measurable set of probability at most
  $Q+72/(nh^2)+D_q(\sqrt{2nh}/T)^q$ for a constant $D_q$ depending only on the positive integer $q$, take any
  contiguous grid of $J$ such blocks covering $[0,1]$. Assume
  $F_I+b|I|-a\le C$ on all eligible bins, $0\le C\le E$ and
  $T+2JC(m+2)\le JE$. Then the aggregate low-price test
  <code>BiasScan</code> holds. Each block pays its own increment of
  $U$, so the total charge for these increments is at most $T$.

The exceptional sets do not depend on the chosen blocks. The next one-bin comparison reduces the reward and local count
error hypotheses to a deviance scan. No human has read these proofs. Build with
<code>lake build HistogramAIC.LikelihoodBudget</code>.

**Lean.** The [aggregate bound](../lean/HistogramAIC/LikelihoodBudget.lean)
<code>Rate.aggregate_tail</code> handles both terms in addition to $Q$.
For all sufficiently large $n$, uniformly for $h>0$ with $nh^3\ge\log n$
and $D\ge0$, put $L=\log n$ and $T=nh^2/L^{1/4}$. Then
$$
 \frac{72}{nh^2}+D\left(\frac{\sqrt{2nh}}{T}\right)^{16}
 \le \frac{72+256D}{L^4}.
$$
Indeed $L^{10}\le n$ eventually, so $(nh^2)^3=n(nh^3)^2\ge L^{12}$.
The sixteenth power equals $256L^4/(nh^3)^8$.
See the [explicit budgets](#explicit-pair-budgets-in-lean) for the separate term $Q$.
No human has read this proof.

**Lean.** The [one-bin comparison](../lean/HistogramAIC/LikelihoodReward.lean)
reduces both reward and local count bounds to one deviance scan. Take a
sample of $n\ge1$ distinct points in $(0,1)$, an integer $K\ge0$ and
$J\ge0$. Assume <code>Rate.Scan</code>, meaning $A_I\le J$ on every
interval in $[0,1]$ of width at least $1/n$ and count at most $K$,
including empty intervals with $A_I=nP(I)$. Put
$$
 D=2\sqrt{JK}+J+2,\qquad w_*=2(K+D)/n,\qquad
 C=J+4Dw_*+nw_*^3/2 .
$$
For every occupied such interval $I=(u,v]$,
<code>Rate.Scan.prefix</code> gives the open count bound with this
$D$ simultaneously for $u<t\le v$, and <code>Rate.Scan.reward</code>
gives $|F_I|\le C$.

Indeed <code>Rate.dev_error</code> uses
$(\sqrt{N_I}-\sqrt{nP(I)})^2\le A_I$ to control the count error.
For prefixes shorter than $1/n$ extend to $1/n$, adding at most
$3/2$ in expected count. At a longer prefix the open right endpoint
can remove at most one observation. Also $n|I|/2\le nP(I)\le K+D$.
For the lower bound, integrate prefix counts to bound
$\sum_{X_i\in I}(v-X_i)$ from below and apply the tangent inequality
for the logarithm at the bin midpoint density.
<code>Rate.residual_lower</code> gives
$F_I-A_I\ge-n|I|^3/2-3D|I|$. Combine with the upper bound above.
No human has read these proofs. Build with
<code>lake build HistogramAIC.LikelihoodReward</code>.

**Lean.** For $n\ge1$ iid observations from $f(x)=1/2+x$ on $[0,1]$,
[<code>Rate.uniform_scan</code>](../lean/HistogramAIC/LikelihoodUniform.lean)
gives, for any real $s$, a measurable exceptional set of probability at most
$$
 (12n^2+1)^2(2n^2+1)e^{-s}.
$$
Off this set $A_I\le s+2$ simultaneously on **all** intervals of
width at least $1/n$ in $[0,1]$. In particular, in the same file
<code>Rate.reward_event</code> supplies the preceding one-bin bounds
with $J=2+\log(507n^{10})$ outside one set of probability at most
$n^{-4}$. The count cap may be chosen after seeing the sample.

For a fixed interval of mass $y/n$ and rate $v>0$, the exponential
of $N_I\log v+(1-v)y$ has expectation at most one by independence
and $1+x\le e^x$. Round $N_I/y$ strictly upwards to the next
multiple of $1/n$, including when the count is zero. Since
$1/2\le y\le n$, this costs at most one unit and uses at most
$2n^2+1$ rates. On the regular grid of step $1/(12n^2)$ round
both ends outwards if $v\ge1$, inwards otherwise. The count term
can only increase. The change in expected count is at most $1/(3n)$
and $|1-v|\le3n$, costing at most one more unit. Sum the fixed
test probabilities. No human has read these proofs. Build with
<code>lake build HistogramAIC.LikelihoodUniform</code>.

#### Explicit pair budgets in Lean

**Lean.** For $n\ge1$, write $L=2+\log n$, $x=2\log n/3$ and take
$$
 p=\lceil x+7\log L+26\rceil,\quad A=(p+1)/2,\quad
 \delta=1/(p+1),\quad M=\lceil 3L(p+1)\rceil,\quad
 m=\lceil 8L+N e^{-x}/L^2\rceil .
$$
For every integer $N\ge0$ the [fixed-sample block bound](#fixed-sample-spacings-in-lean)
$Q$ for $m+1$ pairs is at most $n^{-4}$.
See [<code>Pair.pair_tail</code>](../lean/HistogramAIC/LikelihoodPairs.lean).
The mesh covers the required log rates. In the formula for $q$ use
$p+1\le24L$, $M+1\le73L^2$ and $\delta p\le1$ to get
$e^2q\le e^{-x}/L^2$. For $z=Nq$ and $r=m+1$ the exponential
series gives $e^{2r} z^r/r!\le\exp(e^2z)\le e^r$.
The remaining $e^{-r}$ absorbs both the conditioning cost and the
union over starting ranks. No human has read this proof.

**Lean.** In the same file <code>Pair.control_event</code> combines
both price scans and the one-bin bounds. For all sufficiently large
$n$ take any $h=1/k$ with $k\ge4$, $2nh\ge1$, $nh^3\ge\log n$,
an integer count cap $K\le nh/12$ and an integer block count limit $N$.
For the iid linear density, outside one measurable set of probability
at most $C_0/(\log n)^4$ for an absolute $C_0$, the sample is regular
and satisfies the [uniform scan](#residual-bounds-in-lean) with the
stated $J=2+\log(507n^{10})$. Use its $C,D,w_*$ for cap $K$.
Then $|F_I|\le C$ on eligible bins and the following hold simultaneously.

* Every block of length $s$ with at most $N$ observations has
  $D(A,0)\le4Ds+2C(m+2)$.
* On every contiguous grid of $j+1$ such blocks covering $[0,1]$, take
  any $\rho\ge0$, $b=n\rho^2/96$ and $a=A+b\rho$.
  The aggregate low-price test holds with
  $$
  E=\frac{nh^2}{(j+1)(\log n)^{1/4}}+2(C+bw_*)(m+2).
  $$
  Indeed $F_I+b|I|-a\le C+bw_*$. Apply the sixteenth-moment bound,
  paying for both pair scans and the one-bin event only once.

Also <code>Pair.Control.counts</code> gives, on this event, for
any interval in $[0,1]$ of length $s\ge1/n$,
$ns/4-J\le N_I\le3ns+6J$. This follows by absorbing the square-root
error in <code>Rate.dev_error</code> into the count.
No human has read these proofs.

**Lean.** <code>Pair.Control.tests</code> in the
[same file](../lean/HistogramAIC/LikelihoodPairs.lean) supplies
<code>Tests</code> for the [bracket](#bracketing-histogram-prices-in-lean)
under deterministic grid and budget conditions. Here use $2K$ as
the block cap in the preceding result and $K$ as the trial cap.
Take $0<d\le1/2$, $1/n\le d/4$, $J<nd/16$, $6nd+6J\le2K$.
On a contiguous grid covering $[0,1]$ require, for each block length $s$,
$$
 s\ge d/2,\qquad 6K<ns/4-J,\qquad 3ns+6J\le N,\qquad s/d+1\le S.
$$
With $A,a,b,E$ as above choose prices $A<p_0\le a$, $P>C$,
target count $T$ and block winner cap $B$ satisfying
$$
 4Ds+2C(m+2)+C+|A|+(C+p_0)S\le(p_0-A)B,\qquad
 (j+1)(C+P)S\le(P-C)T.
$$
For the spacing condition the count lower bound forces every interval
of length $d/4$ to contain a point. For the short-bin cap extend to
length $2d$ within the unit interval and use the count upper bound.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodPairs</code>.

#### A common grid across counts in Lean

**Lean.** In the same iid experiment take a fixed $W\ge1$. Write
$D_n=(n/(\tfrac23\log n))^{1/3}$ for the count scale. Use
$$
 d=W/D_n,\quad j=\lfloor D_n/n^{2/25}\rfloor,\quad s=1/(j+1),
 \quad K=\lceil4nd\rceil,\quad N=\lceil4ns\rceil,\quad
 h=1/\lfloor1/(128d)\rfloor .
$$
Take $j+1$ equal blocks of width $s$. For all sufficiently large $n$,
[<code>Pair.scheduled_event</code>](../lean/HistogramAIC/LikelihoodSchedule.lean)
gives the preceding simultaneous control with block cap $2K$, block
count limit $N$ and scan window parameter $h$, outside a measurable
set of probability at most $C_0/(\log n)^4$.
In fact $d\le1/1024$, $128d\le s$, $128d\le h\le256d$ and
$4nd\le K\le5nd$. The identity $nd^3=W^3(2\log n/3)$ ensures
the grid and density conditions in <code>Pair.Geometry</code>.
No human has read this proof.

**Lean, conditional.** On this event let $0<c\le M$, $Wc\ge4$ and
$0<\gamma\le1$. In the [explicit pair budgets](#explicit-pair-budgets-in-lean)
use the actual block cap $2K$ to compute $C,D,E$. Put
$$
 \rho=1/(2MD_n),\quad b=n\rho^2/96,\quad
 p_0=A+\gamma b\rho,\quad P=3C+2p_0,\quad S=s/d+1.
$$
Choose $B$ by equality in the preceding block winner inequality. Use
the mesh $\min(P,p_0+i/n^2)$ for $0\le i\le\lceil Pn^2\rceil$.
[<code>Pair.Ready.common_bracket</code>](../lean/HistogramAIC/LikelihoodSchedule.lean)
proves the [price bracket](#bracketing-histogram-prices-in-lean)
simultaneously for every target $cD_n\le T\le MD_n$, provided there
is **one** global observation-cut path with occupied bins of width at
least $1/n$, counts at most $K$, bin number $k$ and reward $v$ such that
$$
 v-p_0 k > 5jC+2(j+1)E-b/2.
$$
Indeed $T\ge4/d$ and $(j+1)S\le2/d$ give the high-price test.
The low-price test uses $(a-p_0)T\le b\rho T\le b/2$.
The same trial and the same price mesh serve every count.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodSchedule</code>.

**Lean.** For fixed $W\ge1$ and the schedule above,
[<code>Pair.overhead_small</code>](../lean/HistogramAIC/LikelihoodOverhead.lean)
gives, uniformly in $0\le\rho\le d$,
$$
 5jC+2(j+1)E=o(nd^2).
$$
In detail, <code>Pair.Geometry.bin_costs</code> bounds both $C$ and
$C+bw_*$ by $10^5nd^3$ eventually. Multiply the count error by $d$
before applying $2d\sqrt{2KJ}\le J+2Kd^2$ to keep the cubic rate.
With $L=2+\log n$, <code>Pair.Geometry.pair_fraction</code> gives
$$
 (j+1)d(m+2)\le
 10W\left(\frac{L}{n^{2/25}}+\frac{L^2}{n^{1/3}}\right)+\frac{5W}{L}.
$$
Here $(j+1)N\le5n$ and $ne^{-x}=n^{1/3}$ for $x=\tfrac23\log n$.
The remaining aggregate charge divided by $nd^2$ is at most
$131072/(\log n)^{1/4}$ since $h\le256d$.
No human has read this proof.

**Lean, conditional.** The simpler trial target in
[<code>Pair.reference_bracket</code>](../lean/HistogramAIC/LikelihoodOverhead.lean)
uses the reference price $x/2$. Keep the same $c,M,W,\gamma$ as above
and fix $R>0$ with $4\gamma R\le M$. For all sufficiently large $n$
on the scheduled event, the common bracket follows from a single
admissible global path as above satisfying
$$
 k\le R D_n,\qquad v-\tfrac{x}{2}k\ge -\frac{D_n x}{6144M^2}.
$$
Indeed $b=D_n x/(384M^2)$. The displayed loss and the extra charge
$(A-x/2)k$ each cost at most $b/16$ eventually, since
$A-x/2=o(x)$. The tilt $\gamma b\rho k$ costs at most $b/8$,
and splitting and scanning cost at most $b/8$ eventually.
Their sum is strictly below $b/2$.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodOverhead</code>.

**Lean.** A short bin can exploit an empty interval. Write $F$ for
the true cdf. Suppose the observations are distinct and interior,
$(u,v]$ contains no $F(X_i)$, and $F(X_a)\le u\le v<F(X_b)$.
If $2\le t\le n(v-u)$,
[<code>Rate.empty_trial</code>](../lean/HistogramAIC/LikelihoodGapTrial.lean)
finds consecutive observations $X_a\le l<r\le X_b$ giving a legal
bin $(l,r]$ with gain at least $t-\log t-3$. The observation at $r$
makes the bin occupied. Its expected count $y$ is at least $t$,
so its width exceeds $1/n$ by the density upper bound. Its deviance
$y-1-\log y$ is increasing here and the centring residual is at
least $-2$, by the density ratio bound. Thus taking $t=(1-\delta)x$
for fixed $0<\delta<1$ leaves at most $\delta x+\log t+3$ to pay
against the reference price of two bins, before counting the gain
of the adjoining long bin. The true cdf is used only to exhibit
a competitor in the proof.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodGapTrial</code>.

**Lean.** There are enough large gaps in rank order. Fix $\alpha>0$
and $0<\delta<1$, and put $t=(1-\delta)x$. For sufficiently large
$n$ and any integer $m\ge\alpha n/D_n$,
[<code>Pair.windows_event</code>](../lean/HistogramAIC/LikelihoodGapWindows.lean)
gives failure probability at most $n^{-4}$ for the following simultaneous
statement. Between any two observations whose ranks differ by at least
$m$, some consecutive pair has cdf spacing greater than $t/n$.
On the regular event of probability one,
[<code>Windows.trial</code>](../lean/HistogramAIC/LikelihoodGapWindows.lean)
gives a legal singleton bin between those ranks with gain at least
$t-\log t-3$.

For $m$ independent unit exponentials the miss probability is
$(1-e^{-t})^m\le\exp(-m e^{-t})$. The fixed-sample comparison and a
union bound over rank endpoints give at most
$n^2 e\sqrt n\exp(-m e^{-t})$. Since $ne^{-x}=n^{1/3}\ge D_n$
eventually, $m e^{-t}\ge\alpha n^{2\delta/3}\ge 8\log n$ eventually.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodGapWindows</code>.

**Lean.** On the control and rank-window events, put
$J=\operatorname{scanLevel}(n)$ and take $3+6J<m\le n$, $t\ge2$.
[<code>Control.gap_path</code>](../lean/HistogramAIC/LikelihoodGapPath.lean)
constructs an observation-cut path with cap $4m$ or larger, $2q+1$
bins, $(q+1)m\le n$ and gain
$$
 v\ge q(t-\log t-3)-L,\qquad
 L=\frac n2(20m/n)^2+3(2\sqrt J\sqrt{4m}+J+2).
$$
After rank $i$, stop with one long bin if at most $4m$ observations
remain. Otherwise find the next singleton between ranks $i+m+1$
and $i+2m+1$. This leaves at least $m$ observations for the tail.
Each long bin has between $m$ and $4m$ observations. The count scan
forces its width into $[1/n,20m/n]$, since even an interval extended
to width $1/n$ contains at most $3+6J$ observations. The lower
residual bound charges at most $L$ times its width, and the widths
sum to at most one. No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodGapPath</code>.

**Lean.** The common bracket now follows on the fixed sample.
[<code>Pair.bracket_event</code>](../lean/HistogramAIC/LikelihoodGapBudget.lean)
takes $0<c\le M$, $W\ge1$, $Wc\ge4$. Choose $0<a\le1/2$ with
$1200a\le1/(6144M^2)$, then $0<\gamma\le1$ with
$8\gamma/a^2\le M$. For all sufficiently large $n$, outside one
measurable exceptional set of probability $O((\log n)^{-4})$, the
scheduled control and the bracket above hold for **every**
$T\in[cD_n,MD_n]$.

Take $m=\lceil(aD_n)^2x\rceil$, $t=(1-a^3)x$. Since $D_n^3x=n$,
the rank-window result applies with $\alpha=a^2$ and the cap $4m$
fits the trial cap. Eventually $J\le100x$ and $m\le2(aD_n)^2x$,
giving $L\le1100aD_nx$. Also $q+1\le D_n/a^2$ and
$\log x+3\le a^3x$. Thus each singleton falls short of the price
of two bins by at most $2a^3x$. Including the final bin gives
$$
 k\le (2/a^2)D_n,\qquad v-(x/2)k\ge-1200aD_nx.
$$
This supplies the trial in the reference-price theorem with $R=2/a^2$.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodGapBudget</code>.

Applying the [independent record bound](#concentration-on-the-price-mesh-in-lean)
uses the estimates above for the two concrete motions.

#### Training comparison in Lean

**Lean, conditional.** The [one-sample limit](#consistency-of-the-random-correction)
follows from <code>BlockBounds</code> alone. See
[the formal proof](../lean/HistogramAIC/LikelihoodTrial.lean)
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.random_of_blocks</code>.
No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodTrial</code>.
The [block hypothesis](#uniform-transfer-in-lean) still includes
the two perturbations and the comparison with block maxima.
This route bypasses the separate loss scan in the pilot step.

**Lean.** The unconditional training estimate is
<code>Mean.training_small</code>. Write $H=2+\log n$ and
$U_k=\ell(\hat f_k)-\ell(f)$ for the training gain. Uniformly
over the same window, $(-U_k)_+/H$ has a common nonnegative
integrable majorant of expectation $o(n^{1/3})$.
No human has read this proof.

Indeed, on the optimal population grid the single-observation
log ratio has absolute value at most $6/k$ by the width bound.
Thus the trial training gain has variance at most $V_k=36n/k^2$
by independence (<code>Grid.variance_trial</code>). Its mean is
at least $-2n/k^2$. For its centred fluctuation $Y_k$ use
$-Y_k\le V_k+Y_k^2/V_k$. Snapping the grid costs at most $8H$
on the good event. On failure use $-U_k\le nH$ with failure
probability at most $4/n^3$. Together these give
$$
 -U_k\le 8H+38n/k^2+B_k,\qquad B_k\ge0,\qquad E B_k\le13
$$
almost surely (<code>Grid.deficit</code>). Since $n/k^2\le Hk/c^3$
in the window, divide by $H$ and sum only the random remainders
over at most $Md$ counts. The resulting envelope has expectation
$O_{c,M}(d)$.

To see why one side suffices, let $P$ bound the part of the pilot
error outside $D_k/H$ and let $G$ bound $|Z_k-C_n(k)|$. Since
$D_k=Z_k-U_k$, <code>Mean.relative_budget</code> gives
$$
 |\widehat C_k-C_n(k)|
 \le P+2G+(-U_k)_+/H+C_n(k)/H .
$$
After division the last term is exactly $1/H$. The first three
terms use the uniform lower bound on perfect optimism. This
explains why controlling the upper tail of the fitted loss
separately is unnecessary here.

#### Uniform transfer in Lean

**Lean, conditional.** [The formal transfer](../lean/HistogramAIC/LikelihoodRandom.lean)
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.random_consistency</code>
gives the [one-sample limit](#consistency-of-the-random-correction)
under two hypotheses. The [training comparison](#training-comparison-in-lean)
removes the second. No human has read this proof. Build with
<code>lake build HistogramAIC.LikelihoodRandom</code>.
Here $n=m+1$, $k=j+1$, and <code>worst</code> takes the maximum
of the absolute relative errors over $1\le k\le n$ in the window,
padding with zeros. The upper endpoint is eventually below $n$
by <code>sublinear</code>.

Both hypotheses use a single nonnegative integrable bound for
all counts, with expectation $o(n^{1/3})$ in the sense that for
each $\epsilon>0$ one can eventually take expectation at most
$\epsilon n^{1/3}$.

* <code>BlockBounds</code> requires the priced comparisons and
  secant estimates in <code>BlocksAt.tests</code>. The block
  values are abstract functions. With time step $t$ and random
  bound $B$, each comparison costs at most $tB$. On exceptional
  samples one can instead pay for $|Z_k|$ plus the absolute
  deterministic forward secant directly out of $B$. To discharge
  this hypothesis, construct the block maxima, prove (32), and
  control their perturbations, smoothing and concentration.
* <code>LossScan</code> bounds $D_k/(2+\log n)$ simultaneously.
  The [scan proof](#rmg-and-perfect-optimism) on paper gives
  $D_k=O(T\log L)$ outside an event of probability $O(n^{-10})$.
  [The event reduction](#loss-event-in-lean) specifies the
  remaining scan estimate.

Lean proves the deterministic change of price and two-sided
secant comparison, including the cost of counting the baseline
twice. The pointwise secant error is at most $13B$. Replacing
the deterministic centre by the true expectation costs at most
another $13 E B$ uniformly, by <code>centered_gap</code>.
Separately, <code>pilot_budget</code> handles the pilot terms
and all unavailable counts on a common block event. The proof
then uses the unconditional <code>window_lower</code> and
integrates the maximum itself.

#### Loss event in Lean

**Lean.** [The implication](../lean/HistogramAIC/LikelihoodRandom.lean)
<code>OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.scan_of_event</code>
takes <code>LossEvent</code> to <code>LossScan</code>. Write
$H=2+\log n$ and $a=(2\log n/3)^{1/3}$. The input asks for
a fixed $K>0$ and, eventually, one measurable exceptional set
per sample size of probability at most $K/n$, outside which
$D_k\le K H d\log a$ almost surely throughout the window.
This is the $O(T\log L)$ rate above. The proof uses the unconditional
bound $D_k\le nH$ in <code>loss_ceiling</code>. The expected
envelope for $D_k/H$ is at most $K d\log a+K=o(n^{1/3})$.
The event itself remains unformalised and is optional for consistency. No human
has read this proof.

#### A ratio guarantee with reference samples

**Paper.** If the benchmark law is available for simulation, average
the above penalties over $m=\lceil L^4\rceil$ independent reference
samples of size $n$, refitting the entire list on each. Equivalently
multiply RMG at each $k\ge2$ by the average of $\widehat C_k/p(k)$.
For this calibration table $\bar C_k$,
$$
 \sup_{cd\le k\le Md}|\bar C_k/C_n(k)-1|\to0
 \quad\text{in probability}.
$$
Indeed on the good event the centred identity and the pilot bounds
give $|\widehat C_k|\le C T\log L$ uniformly. Truncate to zero on
failure for the proof, with negligible mean cost and probability
of any change $O(m n^{-10})$. At any fixed positive multiple of
$n^{1/3}$ the Hoeffding exponent is at least a constant times
$m/(L^{4/3}\log^2 L)\gg\log n$, sufficient for all counts.
Apply the lower bound and the mean comparison. One could also
average the exact centred gaps when the law is known.
This argument does not justify simulating from a fitted line in
place of the true law. The [one-sample proof](#consistency-of-the-random-correction)
dispenses with the reference samples.
