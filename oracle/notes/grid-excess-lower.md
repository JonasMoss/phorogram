# A lower bound for excess risk when $G\ge n$

**Theorem.** Let $f\in H^1[0,1]$ be a nonuniform probability density. There
are $c_f>0$ and $n_f$ such that for every $n\ge n_f$, every $G\ge n$ and
every deterministic $S\subset[0,1]$ containing $0,1$ with $\#S\le G+1$,
$$
 \mathbb E(L_S-L_*)\ge c_f/G.
$$
Here the sample consists of $n$ independent draws from $f$. For each
partition into bins $(a,b]$ use the histogram with empirical mass divided
by length on each bin. $L_S$ is the minimum integrated squared error with
all knots in $S$, and $L_*$ the infimum over all finite partitions.
This infimum is measurable since approximating each interior knot
from the right by rationals preserves the limiting cost.

**Status.** Paper proof of the lower half of the fine grid question in
[issue 5, item 2](https://github.com/JonasMoss/phorogram/issues/5).
It develops [the small gap argument](grid-research-leads.md#1-excess-risk-beyond-one-grid-cell-per-observation)
and checks [Lemmas 10–12](many-knots-rate.md#5-the-lower-bound) below.
See the [matching upper bound](grid-excess-upper.md) and
[independent AI review](../reviews/grid-excess-ref.md).
The theorem is also proved in **Lean**
([`menu_excess_ranges`](../lean/MenuOrder/Main.lean)): for $n\ge n_f$,
every integer $G\ge n$ and every set $M\subset[0,1]$ of at most $G$ points,
the excess with knots in $M\cup\{0,1\}$ is at least $c_f/G$. The
[Lean proof](many-knots-rate.md#55-the-proof-in-lean) treats all
$G\ge n^{1/3}$ at once and differs from the one below. No human has read either.

The key asymmetry is that one observation on the right of a centre
can lift the path by a whole jump, however short the gap. On the left
we let the compensator lift the path for a time of order one mean waiting time.
The probability price for the short gap is then paid only once.

## 1. Centres and units

Use the absolutely continuous representative of $f$. Since
$f$ is nonconstant and $f'=0$ almost everywhere on $\{f=0\}$, take an
interior $L^2$ Lebesgue point $x_0$ of $f'$ with $\beta=f'(x_0)\ne0$ and
$\varphi=f(x_0)>0$. Set
$$
 \rho=(\varphi/(n\beta^2))^{1/3},\qquad
 j=(n\varphi\rho)^{-1/2},\qquad M=\max f.
$$
At a centre $e$ write $t=(x-e)/\rho$ and put
$$
 \tilde f(t)=\frac{f(e+\rho t)-f(e)}{\beta\rho},\qquad
 w(t)=nj\big[(F_n-F)(e+\rho t)-(F_n-F)(e)\big]
$$
for the empirical and true distribution functions $F_n,F$. The loss
of a bin with coordinates $I=(a,b]$, in units of $\varphi/n$, is
$$
 \tilde b(I)+\frac{(w(b)-w(a))^2}{b-a},\qquad
 \tilde b(I)=\int_I(\tilde f-\overline{\tilde f}_I)^2 .
$$
This follows by separating the error around the mean on the bin and
using $\beta^2\rho^3=\varphi/n$. In particular the sign of $\beta$
does not change the path $w$.

Fix a sufficiently small absolute $\epsilon\in(0,1/10)$. Choose
$J=[x_0-h,x_0+h]\subset(0,1)$ with $|f/\varphi-1|\le\epsilon$ there.
As in Lemma 10, for small enough fixed $h>0$, outside a set of measure
at most $h/4$ in the middle half of $J$, every centre satisfies
$$
 \int_{-s}^s|\tilde f'-1|^2\le 2\epsilon^2 s\quad(0<s\le H=h/(2\rho)),
 \qquad |\tilde f(t)-t|\le 2\epsilon |t|\quad(|t|\le H).
 \tag{1}
$$
Indeed the centred maximal inequality applied to
$|f'-\beta|^2 1_J$ bounds the exceptional measure by
$C\int_J|f'-\beta|^2/(\epsilon^2\beta^2)=o(h)$ as $h\downarrow0$.
Integration and Cauchy–Schwarz give the second estimate.

Enlarge $S$ to $\tilde S$ by adding the equal mesh of
$\lceil 8n\varphi\rceil$ cells. Its maximum gap is at most
$\rho\mu$ where $\mu=j^2/8$. The total number $N_0$ of gaps of
$\tilde S$ is $O_f(G)$ since $G\ge n$. The gaps contained in the
middle half of $J$ have total length at least $h-2\rho\mu$. Discard
gaps whose middle halves miss the good set in (1), losing at most $h/2$
in length. Discard also those shorter than $h/(8N_0)$, losing at most
$h/8$. For large $n$ the remaining lengths $d_i$ sum to at least $h/4$.
Choose one good centre $e_i$ in each remaining middle half, all before
sampling. With $t_-<0<t_+$ the two gap endpoints in that centre's
coordinates, put $r_i=\min(-t_-,t_+)$. Then
$$
 \frac{d_i}{4\rho}\le r_i\le |t_\pm|\le\min(3r_i,j^2/8),
 \qquad \sum_i r_i^2\ge\frac{(\sum_i d_i)^2}{16\rho^2 N_0}
 \gtrsim_f\frac1{G\rho^2}.
 \tag{2}
$$
We impose no positive lower bound on $r_i/j^2$.

## 2. A path on which adding the centre helps

Write $r=r_i$, $D=r/(4j)$ and use the constants of Lemma 11,
$$
 B=100,\quad \varsigma=10^{-3},\quad \theta=1/5,\quad
 \zeta=10^{-6},\quad \Lambda\ge100 .
$$
Fix $\Lambda$ sufficiently large depending on $M/\varphi$ as in
Section 3, and take $n$ large enough that $H>\Lambda$. The event
$A_e$ requires the following throughout the physical domain outside
the open gap $(t_-,t_+)$, expressed in natural coordinates.

* For $|t|\le\varsigma$, $w(t)\ge D+B|t|$. Also $w(t_+)\le2j$.
* For $\varsigma<|t|<1-\varsigma$, $w(t)\ge5$. For
  $1-\varsigma\le|t|\le1$, $w(t)\ge-\theta-\zeta$. Throughout
  $|t|\le1$, $w(t)\le7$.
* For $1\le|t|\le\Lambda$, $|w(t)+\theta|\le\zeta$. For
  $|t|\ge\Lambda$, $|w(t)|\le |t|/10$.

Let $\mathcal A$ be the centres where $A_e$ holds. We prove
$$
 L_{\tilde S}-L_{\tilde S\cup\mathcal A}
 \ge\frac{\varphi}{40nj}\sum_i r_i1_{A_{e_i}}.
 \tag{3}
$$

Two successful centres in different gaps have distance greater than
$\Lambda-1$ in natural units. At distance less than $1-\varsigma$
each must be strictly higher than the other. At distance in
$[1-\varsigma,\Lambda-1]$ the right centre is at least $-\theta-\zeta$
relative to the left, yet half a unit further right the height must
be at least $5$ above the right centre and at most $-\theta+\zeta$
relative to the left. Thus replacements within distance two are disjoint.

Fix a minimizing partition on $\tilde S$ and a successful centre at
coordinate zero. Denote the last knot at or below $-1$ by $A=-1-x$ and
the first at or above $1$ by $A'=1+x'$. These are partition knots,
possibly the domain endpoints. We check the localization and margins
in Lemma 11 since the gain in (3) may be arbitrarily small.

**Long bins.** Suppose $x>40$. The bin $I=(A,z]$ starting at $A$
ends at $z>-1$. If $I\subset[-H,H]$, split at a mesh point within
$\mu$ of $-20$. With $l=|I|>40$, (1) gives a difference between the
two means of at least $l/2-8\epsilon l\ge l/3$, since $|t|\le2l$
on $I$. The two absolute secant slopes of $w$ are at most $0.3$ and
$0.5$, using the bound $0.3$ at the split and
$|w(z)|\le\max(7,|z|/10)$ at the end. Splitting lowers cost since the
bias saved and squared increment cost added are the same positive
factor (product of the new lengths divided by $l$) times the squared
difference of means and squared difference of slopes respectively.

If $A<-H$, split near $-H/2,-3H/8,-H/4$ within $\mu$. If instead
$z>H$, use their reflections. The two middle pieces have length at
least $H/9$ and their means differ by at least $H/16$ by (1). The
bias saved is at least $2(H/9)(H/32)^2$ by comparison with any one
common mean. All four pieces have length at least $H/9$ and endpoint
heights $O_f(H)$ since the domain length is $1/\rho=2H/h$.
Thus the squared increments cost $O_f(H)$ in total, a contradiction
for large $H$. Reflection gives $x,x'\le40$.

**A competing partition.** On $[-41,41]$, (1) gives
$\tilde b(I)=|I|^3/12+O(\epsilon)$ and
$\tilde b(I)\le|I|^3/6+C\epsilon^2|I|$. Use $t_+$ as a knot. On the
left join it directly to $A$ if $x<\varsigma+\mu$. Otherwise join it
to the last mesh point at or below $-1$ and fill the remainder to $A$
by lengths in $[\varsigma,3\varsigma]$. This is possible by taking
the first mesh point at least $\varsigma$ ahead while more than
$3\varsigma$ remains. Use the reflected rule on the right with the
same $t_+$. The two long lengths are in
$[1-\mu,1+\varsigma+2\mu]$ and their height changes at most
$\theta+\zeta+2j$. The remaining length is at most $80$ and each
short bin has height change at most $2\zeta$. The optimal cost
$\Gamma$ between $A,A'$ is therefore at most
$$
 2\left(\frac{(1+\varsigma)^3}{12}+(\theta+\zeta)^2\right)
 +80\left(\frac{9\varsigma^2}6+\frac{4\zeta^2}{\varsigma^2}\right)
 +O(\epsilon+j+\mu)<0.2490 .
 \tag{4}
$$
Only the vanishing ceiling $2j$ was needed here.

**Central knots and their neighbours.** A knot in
$\varsigma<|t|<1-\varsigma$ would give squared increment cost at
least $25/42$ from $A$ to this knot by Cauchy–Schwarz, contradicting
(4). We use distance at most $2+x\le42$ here since the $1+x$
in the original Lemma 11(b) need not cover a positive $t$. In the absence of a
knot in $[-\varsigma,\varsigma]$ one bin covers
$[-1+\varsigma,1-\varsigma]$ and has bias at least
$8(1-\varsigma)^3/12-O(\epsilon)>0.66$.

Let $g,g'$ be the first and last central knots, possibly equal.
Write $u,v$ for the knots just before $g$ and after $g'$.
The cost $\Gamma_-$ from $A$ to $g$ satisfies
$$
 \Gamma_-\ge\frac{x^3+(1-2\varsigma)^3}{12}
 +\frac{(\theta-\zeta)^2}{1+x+\varsigma}-O(\epsilon)
 \ge \frac{x^3+1}{12}+\frac{0.04}{1+x}-0.0007>0.1155 .
 \tag{5}
$$
Indeed $w(g)>0$. If $u\ne A$ the first and last bins here have
lengths at least $x$ and $1-2\varsigma$. Otherwise use
$(x+1-\varsigma)^3\ge x^3+(1-\varsigma)^3$.
By reflection and (4), $\Gamma_-<0.1335$, hence $x\le0.8$ by (5).
If $w(u)>-0.05$ then $u\ne A$, $u\le-1+\varsigma$ and using the
squares only up to $u$ gives
$$
 \Gamma_-\ge \frac{x^3+1}{12}+\frac{0.0224}{x+\varsigma}-0.0007
 >0.1370 .
$$
For both numerical minima, $x^3/12+a/(x+b)$ on $x\ge0$ is minimized
at $x(x+b)=2\sqrt a$. Consequently $1-\varsigma\le |u|,|v|\le1.8$
and $w(u),w(v)\in[-\theta-\zeta,-0.05]$.

**Replacement.** Delete the central knots and insert zero. The bins
between $g,g'$ disappear. On the left the bias increases by at most
$4|g|$, by using the old mean on any added piece and (1). For
$\alpha=g-u\in[1-2\varsigma,1.9]$ the change in squares is bounded by
$$
 \frac{w(u)^2}{\alpha-g}-\frac{(w(g)-w(u))^2}{\alpha}
 \le 0.05|g|-0.052w(g).
$$
The total change on this side is at most
$4.05|g|-0.052(D+100|g|)\le-D/20$. Reflection gives the same
saving on the right. There is no additive approximation error at this
step. Summing $D/10$ in loss units over the disjoint replacements
proves (3).

## 3. The probability of success

We show $\Pr(A_e)\gtrsim_f r$ uniformly in the centres and menus.
First restrict to $|t|\le\Lambda$ and call this event $A'_e$. In the
physical block $\mathbb B=[e-\Lambda\rho,e+\Lambda\rho]$ use a Poisson
process with intensity $nf$, keeping the same centring and units.
For outward time $s\ge0$ the right and left paths are independent
compensated Poisson processes with jumps $+j,-j$ and respective rates
$q_\pm(s)/j^2$, where $q_\pm(s)=f(e\pm\rho s)/\varphi\in[1-\epsilon,1+\epsilon]$.
Use the right-continuous version in outward time for stopping on
the left. Bounds on that version also hold at its left limits by
continuity of the barriers on each piece. Almost surely there are
no jumps at the deterministic breakpoints.

**The first jumps.** Require no point on the left through time
$s_-=j^2$ and exactly one point on the right through $s_+=t_+$.
The joint probability is at least $c r/j^2$, since the left mean
is at most $1+\epsilon$ and the right mean is between
$(1-\epsilon)r/j^2$ and $(1+\epsilon)/8$. On the left, for
$|t_-|\le s\le j^2$,
$$
 (1+\epsilon)s/j\ge w(-s)\ge(1-\epsilon)s/j
 \ge D+Bs
$$
since $r\le s$ and $Bj\to0$. On the right
$j(1-(1+\epsilon)/8)\le w(t_+)\le j$. Thus on each side
$Y(s)=w(\pm s)-D-Bs$ at its starting time $s_\pm$ satisfies
$$
 j/2\le y_0=Y(s_\pm)\le 2j ,
$$
using $D\le j/32$. All required bounds through these times hold.
Crucially $j\le2y_0$ even if $r/j^2$ tends to zero.

**Leaving a strip.** For each side start from this height and let $T$
be the elapsed time to exit $(0,h_0)$ for $Y$. Put
$\tau=\varsigma/8$, $\lambda=5B$, $h_1=h_0+j$. Fix $0<h_0\le\tau$
so that $\lambda h_1\le1$, $Bh_1\le1/4$ and
$h_1^2\le\tau/40$ hold even at $h_1=2h_0$. Take $n$ large enough
that $2j<h_0$ and $j^2\le\tau$.

For $U=T\wedge\tau$ write $Y_U=Y(s_\pm+U)$. The generator on
$\exp(\lambda y)$ divided by this exponential is
$$
 q_\pm j^{-2}(\exp(\pm\lambda j)-1\mp\lambda j)-B\lambda
 \ge0.4\lambda^2-B\lambda>0
$$
for small $j$. Stopping gives $\mathbb E\exp(\lambda Y_U)\ge1+\lambda y_0$
and $-j\le Y_U\le h_1$, so $\Pr(Y_U>0)\ge y_0/(2h_1)$.
On $\psi(y)=y(h_1-y)$ the generator is
$-q_\pm-B(h_1-2y)\le-1/2$ before exit. Since $\psi(Y_U)\ge-2jh_1$,
$$
 \mathbb E U\le2h_1(y_0+2j)\le10h_1 y_0,\qquad
 \Pr(T>\tau)\le y_0/(4h_1).
$$
Hence with conditional probability at least $y_0/(4h_1)\gtrsim j$
we exit at the top by $\tau$, respecting the barriers throughout.
The exit time in outward coordinates is $s^*\le\varsigma/4$ and the
height $w^*=w(\pm s^*)$ lies in $[D+Bs^*+h_0,1]$.

**Completing the block.** From $(s^*,w^*)$ follow the polygonal line
through $(\varsigma,6),(1-\varsigma,6),(1,-\theta),(\Lambda,-\theta)$
within distance $\eta=\min(h_0/2,\zeta)$ vertically. This guarantees
all remaining block constraints, since the initial slope exceeds $B$.
Conditional on the stopping data this has probability bounded below by a
positive constant. Indeed future increments are fresh compensated Poisson
increments by the strong Markov property with deterministic time change.
If uniformity failed along a sequence $n\to\infty$, pass to a subsequence
on which the side, centre and starting data converge. Rescale the remaining
time interval linearly to $[0,1]$ and subtract $w^*$. The target curves
converge uniformly. The brackets converge uniformly to a positive
constant times time by continuity of $f$ and the lower bound on $q_\pm$.
The martingale functional central limit theorem applies since the jumps
vanish. The limiting Brownian motion has positive probability in the
open tube of radius $\eta/2$ around the limiting curve starting at zero.
Convergence to continuous paths gives a positive lower limit for the
original tube probabilities, a contradiction.

Multiplying the initial probability and the two independent continuation
bounds gives $\Pr_{\rm Pois}(A'_e)\gtrsim_f (r/j^2)j^2=r$.

**Fixed sample size.** Write $P=\int_{\mathbb B}f\asymp_f\rho$ and
$N$ for the count there. On $A'_e$,
$j|N-nP|=|w(\Lambda)-w(-\Lambda)|\le2\zeta$.
The density of the fixed-sample block configuration relative to the
Poisson law is
$$
 \frac{\Pr(\operatorname{Pois}(n(1-P))=n-N)}
      {\Pr(\operatorname{Pois}(n)=n)} .
$$
This follows by conditioning a Poisson process on its total. The ratio
is bounded below uniformly by Stirling's formula since $n(1-P)\sim n$
and $|N-nP|=O_f(n^{1/3})$. This multiplicative comparison preserves
arbitrarily small probabilities.

Given such a block, the remaining observations are independent draws
from $f$ conditional on its complement. On either side at $s\ge\Lambda$
let $p_s$ be the original mass from the block edge to that point.
The conditional mean of the outward increment of $w$ from the edge
has absolute value
$$
 j|nP-N|p_s/(1-P)\le 2\zeta M\rho s/(1-P)\le s/40
$$
for large $n$. The centred part is a centred counting process times
$\pm j$. Up to distance $2R$ from the centre, truncated at the domain
boundary, its conditional expected squared supremum is at most
$Cj^2 n M\rho R\le C(M/\varphi)R$ by Lemma 0 of
[many knots](many-knots-rate.md#2-algebra) with moment two.
For $R=2^k\Lambda$, $k\ge0$, the probability of exceeding $R/40$
on $[R,2R]$ is therefore at most $CM/(\varphi R)$. Choose $\Lambda$
large enough that the sum for both sides is at most $1/2$. On the
remaining event $|w(\pm s)|\le\theta+\zeta+s/20\le s/10$.
Thus $\Pr(A_e)\gtrsim_f r$, as claimed.

## 4. Summation

All smallness requirements on $\epsilon$ above are absolute. Then fix
$h,\Lambda,h_0$ and finally take $n$ sufficiently large depending on
$f$, independently of the menu and $G$. By inclusion of knot sets,
(3), the probability bound and (2),
$$
 \mathbb E(L_S-L_*)\ge
 \frac{\varphi}{40nj}\sum_i r_i\Pr(A_{e_i})
 \gtrsim_f\frac1{nj}\sum_i r_i^2
 \gtrsim_f\frac1{nj\rho^2G}=\frac{|\beta|}{G}.
$$
No independence between centres is needed. $\square$
