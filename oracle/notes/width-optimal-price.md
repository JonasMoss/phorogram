# How much to charge when the minimum width is given

[Fast-width penalty stability](../lean/Penalised/FastPrice.lean) proves the conditional factor-three transition and finite-error bounds in Lean.

[Selection in Lean](../lean/Penalised/FastAssembly.lean) proves the realised loss limit for evaluation at the fitting power and the ordinary bin count limit for KL fitting under explicit transformed regularity conditions.
[Cross-power transfer in Lean](../lean/Penalised/FastTransfer.lean) extends these results to every fixed evaluation power and ordinary bin counts for every fitting power.
[Sharp expected squared error](../lean/Penalised/FastExpectation.lean) proves mean absolute convergence of the scaled loss for every fixed fitting power under measurable loss.
[Uniform smoothing](../lean/Penalised/FastSmoothKL.lean) gives finite expected forward KL with the sharp constant at every fixed fitting power.

[Sharp expected power risk](../lean/Penalised/FastPowerMean.lean) covers every fixed positive evaluation power on raw fast-width fits and every fixed nonnegative power after uniform smoothing with weight $1/n$.

For widths comparable to the natural bin scale see [the fixed-width regime](fixed-relative-width.md).

Research draft, unrefereed. This gives an explicit sufficient margin
above the transition, and a first-order optimality argument **within
the weighted family** of [Power penalties](power-penalties.md).
The margin is conservative. There is no claim of second-order or
finite-sample optimality.

## Rule and result

Fix the score power $\alpha\ge0$ and any evaluation power $\gamma\ge0$.
Use the normalisation of [§1](power-penalties.md): $D_0=2\,\mathrm{KL}$,
$D_1=$ integrated squared error, $\phi_\alpha''(t)=2t^{\alpha-1}$.
For iid data from $f$ on $[0,1]$ allow every partition with widths
at least a deterministic $w=w_n$. Use empirical heights
$g_I=N_I/(n|I|)$, and choose a measurable fit within 1 of maximising
$$
 n\int\phi_\alpha(g)-\lambda_n W_\alpha,\qquad
 W_\alpha=\sum_I g_I^\alpha(1-N_I/n).
$$
Take $g_I^0=1$. On the usual total log-likelihood scale the price
is $\lambda_n/2$ times $m-1$. For the usual Basu divergence multiply
the whole criterion by $(1+\alpha)/2$. Divide the penalty by $n$
when using a sample average.

Assume $f$ continuous, positive, and on finitely many pieces either
constant or $C^{1,\eta}$ with $0<c\le |f'|\le C$ for some $\eta>0$.
At least one piece slopes. The Hölder condition gives a rate for the
deterministic approximation below. Suppose
$$
\Lambda=2\log(n^{-1/3}/w)\to\infty,\qquad nw/\log n\to\infty.
$$
Define $h=(\Lambda/n)^{1/3}$, $d=1/h$, $T=d\Lambda=nh^2$,
$s=(f'^2/f)^{1/3}$, $M_j=\int f^j s$, $k=6^{-1/3}$ and $\kappa=k/2$.

**Proposed theorem.** Write
$$
e_n=\sqrt{\log\Lambda/\Lambda}+\sqrt{\log n/(nw)} .
$$
Take $\lambda_n=\Lambda(1+b_n)$ with $b_n\to0$ and $e_n=o(b_n)$,
$b_n>0$. Then, in probability,
$$
\boxed{\quad m/d\to kM_0,\qquad
D_\gamma(f,g)/h^2\to\kappa M_\gamma.\quad}
$$
This holds simultaneously for any finite list of fixed evaluation
powers. No other deterministic sequence of nonnegative multipliers
of this $W_\alpha$ has a smaller leading realised loss: for any
$\epsilon>0$ the probability of beating $\kappa M_\gamma-\epsilon$
in these units tends to zero. The result concerns this search family.
Other penalties that change the partition geometry are outside the
comparison. For the unsmoothed near fits above, [expected forward KL is infinite](../lean/Penalised/FastKL.lean)
for all sufficiently large sample sizes under the Lean selection assumptions.

One explicit choice for large $n$ is
$$
\lambda_n=\Lambda+\sqrt\Lambda\log\Lambda+
              \Lambda(\log n/(nw))^{1/4}.
$$
For $w=K n^{-\beta}$, fixed $K>0$, $1/3<\beta<1$, the last
term can be dropped. Even $L=2(\beta-1/3)\log n$ in place of
$\Lambda=L-2\log K$ works in $L+\sqrt L\log L$.
The leading loss then equals
$$
\kappa[2(\beta-1/3)]^{2/3} M_\gamma(\log n/n)^{2/3}.
$$
Other examples covered are $n^{-1/3}/\log n$ and
$(\log n)^{1+\epsilon}/n$ for fixed $\epsilon>0$. Neither $1/n$
nor a fixed multiple of $n^{-1/3}$ is covered. Plugging a small
$\Lambda$ into a large-sample margin has no calibration guarantee.

**If the price must depend on count alone.** For $\alpha=0$ the rule
already does. For $\alpha>0$ on the polynomial-width family the
companion draft gives the separate optimal constant
$\inf_{p>\max(f^\alpha)/2}G_\gamma(p,y_p)$ for scalar prices
$p\Lambda$ per bin, with boundary values taken by continuity.
It depends on $f$ and the evaluation loss. The weighted optimum
changes which cuts win at fixed count. Adding $W_\alpha$ only after
profiling the unpenalised score by count need not achieve it.

## Proof argument

Here are details of the rates needed when the price approaches the
transition. An iterated limit in the price alone would not justify the
explicit choice. All stochastic estimates below hold simultaneously
over partitions. Constants can depend on the fixed density and powers.

### 1. Noise bounds with a general width

See the [Lean proof for single bins](../lean/Penalised/FastShort.lean) for the dyadic cover and the calibrated excess bound over all disjoint real short bins. The [asymptotic calibration](../lean/Penalised/FastRate.lean) proves the noise inequality in (1) in Lean with $\log\Lambda/\Lambda+\sqrt{\log n/(nw)}$ in the error term. The [Lean proof for touching pairs](../lean/Penalised/FastPair.lean) uses integer allocations of the squared radius and a common fine grid for shared knots.

Put $p_I=P(I)$, $Z_I=(N_I-np_I)/\sqrt{np_I}$ and
$r=\sqrt{\log n/(nw)}$. The uniform Bernstein interval bound in
[Fit then count](fit-then-count.md) gives
$\sup |g_I-\bar f_I|=O_P(r)$ on allowed bins, $\bar f_I=p_I/|I|$.
Call lengths below $l_0=h\Lambda^{-6}$ short. Eventually
$w/l_0\to0$. Let $U,S$ be sums of $\bar f_I^\alpha/d$ over long
and short bins respectively. Write $N=\sum\bar f_I^\alpha Z_I^2/T$.
Then
$$
W_\alpha/d=U+S+O_P(r(U+S)+1/d),\qquad
N\le\min(S,(S+U)/2)+O_P(e_n(1+U+S)).
\tag{1}
$$
The [Lean proof of the penalty approximation](../lean/Penalised/FastPenalty.lean)
gives the first bound simultaneously for all feasible partitions with
failure probability $O(n^{-2})$. It also holds almost surely for all
sufficiently large sample sizes. The constants can depend on the power.

The long-bin contribution alone is $O_P(e_n(1+U))$.

The [Lean proof for long bins](../lean/Penalised/FastLong.lean) splits windows at their probability midpoint and bounds the weighted remainder in expectation.

For the long bound use dyadic length cells as in the companion note.
For a cell of size $l$, the maximum absolute centred count of a
subinterval in a fixed enlargement, divided by $\sqrt{nl}$, has tail
$C\exp[-c\min(t^2,t\sqrt{nl})]$ at $t\ge1$. Condition on the
enlargement count, use Bernstein for that count and the empirical CDF
inequality inside. Equivalently, at tail probability $Ce^{-x}$ the
unscaled bound is $C(\sqrt{nlx}+x)$, by the same conditioning.
The sum of squared maxima exceeding $C_1\log\Lambda$ over
$O(d\Lambda^6)$ long cells is $o_P(d)$ for large $C_1$, by integrating
the tail. Each length cell accounts for at most one disjoint bin.

For shorts, use single bins and disjoint pairs of touching short bins.
For either grouping the sum of positive excesses of the grouped
$\sum Z_I^2$ above
$$
\Lambda+C_2(\log\Lambda+1+\Lambda r)
$$
is $o_P(d)$, with one common bound for all such disjoint collections.
Here is a covering argument to avoid requiring $\Lambda\gg\log\log n$.

* Use dyadic scales $l_i\in[w,l_0]$ for the lengths (last scale
  truncated). Group shared endpoints into cells of length
  $l=\min l_i$, using left endpoints for singles. There are
  $O(\Lambda^2/w)$ cells including scale choices. Disjoint groups
  of the same scales have bounded multiplicity in each cell.
* Round the shared endpoint at resolution $l/\Lambda^4$, and
  outer endpoints at $l_i/\Lambda^4$, retaining endpoints of the
  support. There are polynomially many configurations in $\Lambda$
  per cell. For a fixed configuration the vector of one or two
  standardised counts has covariance at most the identity. A
  $1/\Lambda$ net of unit directions and Bernstein bound the squared
  norm above $x$ by
  $C\Lambda^C\exp[-x/2+C x(\Lambda^{-2}+\sqrt{x/(nw)})]$
  for $\Lambda\le x\le C_3\Lambda$.
* On each rounding subcell the preceding centred interval inequality
  with tail parameter $A\Lambda$ controls the change in a standardised
  count by $C_A(\Lambda^{-3/2}+\Lambda/\sqrt{nw})$, plus
  $O(\Lambda^{-4})$ times the rounded count in standardised units.
  The failure probability per cell is polynomial in $\Lambda$ times
  $e^{-A\Lambda}$. On squared norms up to $C_3\Lambda$ the resulting
  change in the square is $O_A(1+\Lambda r)$ since $\Lambda=O(\log n)$.
* The unrounded and rounded maxima on a cell are dominated by a
  constant times the sum of two enlarged-cell maxima at the respective
  scales. Their fourth moments are bounded. Choose $A,C_3$ sufficiently
  large that exceptional rounding events and larger norms contribute
  $O(e^{-2\Lambda})$ per cell by Cauchy–Schwarz. On the remaining
  range choose $C_2$ large enough to absorb the polynomial net and the
  Bernstein error. The expected excess is at most
  $\Lambda^{-6}e^{-\Lambda/2}$ per cell. Sum using
  $w^{-1}e^{-\Lambda/2}=n^{1/3}=d\Lambda^{1/3}$ and apply Markov.

The [Lean grouping proof](../lean/Penalised/FastGroup.lean) pairs consecutive
bins across the whole partition. Clip short score squares at the common
pair threshold and set the long scores aside. For a mixed pair the
clipped sum is at most one threshold. For two shorts use the joint
excess. The cost of unequal weights in either case is at most half the
threshold times the absolute weight difference. These differences sum
to $O(1)$ by Lipschitz continuity and disjointness. At most one unpaired
bin remains. The single-bin excess pays for clipping and singles alone
give the first bound in the minimum in (1). The Lean convention includes
lengths equal to $l_0$ among the shorts.

### 2. Approximation of the score

The [Lean expansion](../lean/Penalised/FastExpansion.lean) proves (2) under explicit piecewise regularity bounds. For junction bins it uses a single unit-interval prefix bound together with the deterministic variation estimate described there.

Let $B=nD_\alpha(f,\bar f)/T$. With the same common baseline as
in [Power penalties, §2](power-penalties.md), the penalised cost
divided by $T$ at a bounded ratio $\rho=\lambda_n/\Lambda$ is
$$
B-N+\rho(U+S)+O_P(e_n(1+B+U+S)).
\tag{2}
$$
Indeed, Taylor expansion of the noise term costs $O_P(rN)$.
For the centred integral, on sloping pieces integration by parts
bounds a bin by $C\sqrt{n|I|^3}$ times the enlarged-cell maximum.
The long-cell bounds above and Cauchy–Schwarz give after division
by $T$ at most $O_P(\sqrt{B(U+1)\log\Lambda/\Lambda})$.
For short scales there are $O(1/w)$ cells, so the sum of squared
maxima above $C_4\Lambda$ is $o_P(d)$ by the same integrated tail.
Ordinary short terms sum to $O(\sqrt{n l_0\Lambda})=O(T\Lambda^{-3})$.
Exceptional terms cost $o_P(\sqrt{B/\Lambda})$ in scaled units.
Flat interiors contribute zero. For finitely many junction bins the
layer-cake bound of the companion note costs
$O_P((\sqrt{TB}+1)\log n/T)=o_P(e_n)(1+B)$.
No comparison of $\log\log n$ to $\Lambda$ is needed.

### 3. Deterministic bias and matching constructions

The [uniform Lean lower bound](../lean/Penalised/FastProfile.lean) proves (3) under explicit factor regularity and count and bias caps by splitting at deterministic cuts.

For bounded $B,U,S$ the following sharper bound holds:
$$
B\ge \frac{M_\alpha^3}{12U^2}-o(e_n).
\tag{3}
$$
For a long bin within a slope set $s_I=|I|^{-1}\int_I s$ and
$v_I=\bar f_I^\alpha$. Its contribution is
$d^2 v_I(|I|s_I)^3/12$ up to relative error $O(|I|^{\min(1,\eta)})$
by Taylor expansion and the lower slope bound. Each slope intersection
has length $O(h^{2/3})$ by the bias bound, including parts of junction
bins. Omit junction bins and shorts. The excluded $f^\alpha s$ mass
is $O(h^{2/3}+\Lambda^{-6})$. Jensen with weights $v_I/d$ on the
remaining long bins, including flats with $s_I=0$, gives (3).
In particular $U$ stays bounded below. Equality to $o(1)$ forces
$d|I|s_I$ to approach $M_\alpha/U$ in weighted mean square on
these bins, by the gap in the tangent inequality for the cube.
The bias slack also vanishes. Thus for another evaluation exponent
the limiting scaled bias is $M_\gamma(M_\alpha/U)^2/12$:
multiply by the bounded continuous weight $f^{\gamma-\alpha}$
and use the vanishing cubic gap to control large arguments.

The [Lean matching theorem](../lean/Penalised/FastMatch.lean) proves the following construction under explicit transformed Hölder bounds.

For any fixed $c>0$ subdivide each sloping piece into equal increments
of $\int s$, with number rounded from $cd\int s$ on that piece.
Take a single bin per flat piece. Then
$U=cM_\alpha+o(e_n)$, $S=0$, $B=M_\alpha/(12c^2)+o(e_n)$
by the same Taylor bounds. The errors are uniform for $c$ in a
compact positive range. These partitions use knowledge of $f$ only
as comparison objects.

For the lower-price comparison one may also place a short bin at
each interior cut on the slopes with noise at least
$(1-\epsilon)\Lambda$ on all but a vanishing fraction, for each
fixed $\epsilon>0$. In a window of length $h/\Lambda$ test disjoint
width-$w$ intervals. A positive standardised deviation of
$\sqrt{(1-\epsilon)\Lambda}$ has binomial probability at least
$\exp[-(1-\epsilon/2)\Lambda/2]$ for large $n$ by Stirling, summing
over a standardised range $1/\sqrt\Lambda$ and using $nw\gg\Lambda$.
The number of trials is of order $e^{\Lambda/2}\Lambda^{-2/3}$.
Exceedance indicators of disjoint multinomial counts have nonpositive
pairwise covariance (condition on the first count). The second moment
bound thus gives failure probability $o(1)$ per window. Markov controls
the fraction of failures without conditioning on a Poisson total.
Insert a short bin even on failures. Then $U,S\to cM_\alpha$,
$B\to M_\alpha/(12c^2)$ and $N\ge(1-\epsilon)cM_\alpha-o_P(1)$.
The neighbour lengths change by $O(h/\Lambda)$ only.

### 4. Selection and optimality

When $\rho$ remains bounded and separated above $1/2$, (1)–(2)
and a comparison partition give $B+U+S=O_P(1)$. For the proposed
$\rho=1+b_n$ use the singles bound. The cost is at least
$$
\frac{M_\alpha^3}{12U^2}+\rho U+b_n S-O_P(e_n).
$$
Compare to the no-short construction at $c=k\rho^{-1/3}$, which
attains the minimum of the first two terms up to $O_P(e_n)$ since
the noise enters with a minus sign. Hence $S=O_P(e_n/b_n)=o_P(1)$,
$N=o_P(1)$, $U\to kM_\alpha$ and the bias bound is tight.
Section 3 gives the claimed bias for every evaluation power.
The vanished noise remains negligible under bounded changes of weight.
Taylor expansion of $D_\gamma(f,g)$ as in the companion note gives
the sum of bias and noise to $o_P(1)$ in scaled units. Weighting
the long-bin count by $1/v_I$ similarly gives $m/d\to kM_0$.

To compare arbitrary deterministic multipliers pass to subsequences
with limiting ratio $\rho_*\in[0,\infty]$.

* At a finite $\rho_*>1$ the preceding minimisation gives loss
  $\kappa M_\gamma\rho_*^{2/3}$. At $\rho_*=1$ the same lower
  bound with $o_P(1)$ error forces equality of the bias bound at
  $U=kM_\alpha$ even if $S$ does not vanish. Noise is nonnegative.
* For $1/2<\rho_*<1$ minimise
  $\rho_*(U+S)-\min(S,(U+S)/2)$ in $S$. Its unique minimiser
  is $S=U$. The construction with shorts attains the bound as
  $\epsilon\downarrow0$. Thus with $t=2\rho_*-1$ we have
  $U,S,N\to kM_\alpha t^{-1/3}$ and equality of the bias bound.
  The single-bin excess estimate and $N-S\to0$ force saturation
  of short noise in aggregate absolute error. Equality of the
  pair bound forces the short and long count measures to agree:
  pair inside each fixed mesh cell separately (boundary bins cost
  $O_P(\log n/T+1/d)$). The sum of the positive parts of the cell
  differences $S_j-U_j$ tends to zero, then use $S-U\to0$.
  Changing evaluation weights therefore gives relative loss
  $t^{2/3}+2t^{-1/3}\ge3$.
* Below half the comparison with shorts for arbitrarily large
  fixed $c$ drives the optimum cost to minus infinity in scaled
  units. A bounded scaled loss would bound $B,N$ by comparison of
  curvatures. The centred term is then $o_P(1)$ independently of
  count: on long lengths up to $h$ sum the ordinary terms using
  $\sum |I|^{3/2}\le\sqrt h$ and on larger lengths use at most $d$
  bins. Exceptional terms use the squared-maxima sum as before.
  Hence nonnegative penalties rule out bounded loss. At half the
  same competitors give limsup cost at most zero. A bounded loss
  would now force bounded $U+S$ by positivity of the price, and
  (1)–(3) give strictly positive cost on every such bounded range.
* If the ratio diverges, compare with the no-short construction
  at any small fixed $c$. Equations (1) and (2) **at zero price**
  bound unpenalised cost below by $B/2-O_P(1+U+S)$.
  Add the exact price and use the uniform approximation of $W_\alpha$
  in (1). After division by the ratio and letting $c\downarrow0$
  one obtains $U+S\to0$. Bounded scaled loss is then impossible
  by (3).

This proves the proposed comparison subject to the estimates above.
An additive constant perturbation of the bare critical price is far
smaller than the error controlled here. The smallest effective margin
and finite-sample calibration remain open.
