# Why four counts? Two characterizations of the pilot

The [scan correction](quarter-budget.md) extends the one-window decision
in Theorem 5 to a collection of windows by accounting for the excess
slope error incurred when selecting false splits.

The [current estimator](quarter-pilot.md) uses local tests to choose
a pilot resolution. There are two distinct ways to arrive at its contrast.
The first derives the existing test from a conditional error criterion.
The second derives an alternative cutoff by comparing derivative risks.
Both use a fixed interval $I=[-H/2,H/2]$ in local coordinates, with
$p=\int_I f>0$, and $n$ iid observations from the full density.
Write $T=N(I)$ and let $N_1,\ldots,N_4$ be counts in consecutive quarters.

## 1. Which two counts best detect a bend?

**Definition 1 (affine balance).** A measurable set $A\subset I$ defines
two groups $A,I\setminus A$. Call the grouping balanced if for every
nonnegative affine function $l$ on $I$,
$$
\int_A l=\tfrac12\int_I l.
$$
Equivalently $|A|=H/2$ and $\int_A u\,du=0$. Test first with the constant
one and then with a positive constant plus $u$. The converse follows by
linearity. Thus the conditional law of $N(A)$ given $T=t$ under any
affine density on the window is $\operatorname{Bin}(t,1/2)$.

**Definition 2 (sensitivity).** With a fixed grouping and $T=t$,
the alternative binomial probability is $\theta_A=\int_A f/p$.
Measure sensitivity by $|\theta_A-1/2|$. Require the decision to be
unchanged by interchanging the two group labels.

**Theorem 1 (optimal binary grouping).** Among all affinely balanced
groupings the central half $C=[-H/4,H/4]$ versus the two outer quarters
simultaneously maximizes sensitivity for every convex or concave $f$ on
$I$. For strictly convex or strictly concave $f$ the optimizer is unique
up to null sets and exchanging labels.

**Proof.** Suppose $f$ is convex. Draw the secant line $l$ through
the graph at the two endpoints of $C$. Convexity implies $f-l\le0$
on $C$ and $f-l\ge0$ outside $C$. For every balanced $A$,
$$
\int_A f-\int_C f
=\int_{A\setminus C}(f-l)-\int_{C\setminus A}(f-l)\ge0 .
$$
The line cancels by balance. Applying the inequality to $I\setminus A$
as well gives
$$
\int_C f\le\int_A f\le p-\int_C f.
$$
These endpoints are complementary, so either gives maximum absolute
departure from half. Strict convexity gives strict signs off the two
endpoints. For concave $f$ reverse the inequalities. $\square$

**Theorem 2 (optimal symmetric test).** Conditional on any fixed
$T=t$, the most powerful symmetric level-$\alpha$ test based on the two
counts rejects for large
$$
|D|=|(N_2+N_3)-(N_1+N_4)|.
$$
With boundary randomization to attain the prescribed level, this choice
of grouping and test maximizes power among all affinely balanced binary
groupings and label-symmetric tests simultaneously for the alternatives
in Theorem 1.

**Proof.** Fix a grouping. A symmetric test has equal power at
$\theta$ and $1-\theta$, so compare the null with their equally weighted
mixture. At count $m$ the likelihood ratio is
$$
 [4\theta(1-\theta)]^{t/2}
 \cosh\left((m-t/2)\log\frac{\theta}{1-\theta}\right).
$$
It is increasing in $|2m-t|$ for every $0<\theta<1$, $\theta\ne1/2$.
Assign the null rejection budget to the largest likelihood ratios first,
randomizing at the last tie if needed. This same rule works at every
alternative. Moreover for larger $|\theta-1/2|$ the ratio of the two
mixture likelihoods increases in $|2m-t|$, since
$a\tanh(az)$ increases with $a\ge0$ for $z\ge0$. Hence the larger
departure places more probability in the upper tail of this statistic
(the mass differences change sign at most once, from minus to plus).
The degenerate endpoints follow by continuity. Apply Theorem 1. $\square$

The implemented nonrandomized upper-tail test is conservative under the
null. It is the largest nested rejection region of this form at the
specified level. The exact randomized optimality statement does not
automatically extend to arbitrary nonrandomized rejection sets.

### From one window to the implemented resolution map

Fix a finite collection of windows with a requested resolution $b_W$
for each. Impose a familywise error budget $\alpha$ for tests of affine
windows and allocate equal shares by the union bound. This gives the
per-window cutoff $\alpha/\#\mathcal W$ without assuming independence.
A rejected window requires at least $b_W$ in every base cell that it
overlaps in positive length.

**Proposition 3 (least refinement).** Among admissible resolution maps,
the unique pointwise least choice on base cell $B$ is
$$
 b(B)=\max\big(\{K\}\cup
 \{b_W: W\ \text{rejected},\ |W\cap B|>0\}\big).
$$
It minimizes any strictly coordinatewise increasing resolution cost.
Indeed each constraint is a lower bound on one coordinate, and the
displayed map attains all lower bounds jointly. If forced to use a single
resolution, the least one is the maximum of this map.

Taking the windows of four consecutive cells at $2K,4K,8K$ gives
[the code](../sim/quarter_hist.R). The window dictionary, the mapping from
a detection to a minimum resolution and the error budget are design
inputs. The theorems do not identify a universally best collection or
force $\alpha=.05$. With sample-dependent standardization the fixed-window
binomial calibration alone supplies no finite-sample error guarantee.
Neither theorem says a single contrast detects all non-affine shapes.

## 2. What if the criterion is squared error instead?

**Definition 3 (two-count slope).** For a window $J$ of length $h$,
estimate the derivative by a constant linear combination of the counts
in its two equal halves. Require the estimate to have correct expectation
for every affine density on $J$.

**Lemma 4.** The only such estimator is
$$
\widehat b_J=\frac{4}{nh^2}\{N(J_R)-N(J_L)\}.
$$
Indeed constants force opposite coefficients, and integrating $u$ on
the two halves fixes their scale. For a quadratic this estimates the
derivative at the midpoint without bias by symmetry. In particular
$$
\widehat b_{I_L}-\widehat b_{I_R}=\frac{16D}{nH^2}.
$$
Thus the optimal binary contrast is exactly the disagreement of the
two estimated slopes.

**Definition 4 (local risk).** Compare reporting $\widehat b_I$
throughout $I$ with reporting $\widehat b_{I_L},\widehat b_{I_R}$ on
their respective halves. Write $R_1,R_2$ for their expected integrated
squared errors against $f'$ on $I$, divided by $H$.

**Theorem 5 (exact local split score).** Suppose $n\ge2$ and
$f(u)=a+bu+cu^2/2$ on $I$ only. Put
$d=\int_C f-\int_{I\setminus C} f=-cH^3/32$. Then
$$
 R_2-R_1=\frac{112p}{nH^4}
          -\left(1+\frac1n\right)\frac{c^2H^2}{16}
 =\frac{1}{H^4}\left(\frac{112p}{n}-64(1+1/n)d^2\right).
$$
An unbiased estimate of this difference is
$$
 \widehat\Delta=
 \frac{64(n+1)}{n^2(n-1)H^4}
 \left[\frac{11n-3}{4(n+1)}T-D^2\right].
$$
Thus minimizing estimated risk among the two fixed slope estimates,
breaking ties toward the coarser one, gives
$$
 \boxed{D^2>\frac{11n-3}{4(n+1)}T.}
$$

**Proof.** On $J$ with mass $p_J$ and midpoint derivative $b_J$,
the single-observation sign has second moment $p_J$. Therefore
$$
\operatorname{Var}(\widehat b_J)=\frac{16p_J}{nh^4}-\frac{b_J^2}n.
$$
The mean squared projection error of the linear derivative on $J$ is
$c^2h^2/12$. Averaging the two child risks uses midpoint slopes
$b\pm cH/4$ and masses summing to $p$, giving
$$
R_1=\frac{c^2H^2}{12}+\frac{16p}{nH^4}-\frac{b^2}n,\qquad
R_2=\frac{c^2H^2}{48}+\frac{128p}{nH^4}
     -\frac{b^2+c^2H^2/16}n.
$$
Subtract. The per-observation signed indicator for $D$ has mean $d$
and second moment $p$, so $\mathbb E T=np$ and
$\mathbb E(D^2-T)=n(n-1)d^2$. Substitute the unbiased estimators
$T/n$ and $(D^2-T)/(n(n-1))$ and simplify. $\square$

This compares two **fixed** candidates in an ordinary derivative loss
under a local quadratic model. The selected minimum is generally biased.
The threshold tends to $11/4$ in units of $D^2/T$, permissive when
scanning many windows. It has no familywise interpretation. The actual
histogram uses stabilized square-root slopes and a different loss.
The risk rule is a separate proposal, not the rule used for the saved
quarter-pilot results.

### Connection with the final histogram

At a smooth point with positive density and nonzero relevant derivative,
use $p_J\simeq h f(x)$ and keep the two leading terms as the local loss.
For the ordinary histogram the corresponding local model is affine.
Minimizing each displayed function over $h>0$ gives

| Quantity estimated | Leading loss per unit length | Optimal width for this loss |
|---|---|---|
| Density via counts | $f'^2h^2/12+f/(nh)$ | $(6f/(nf'^2))^{1/3}$ |
| Derivative via half-counts | $f''^2h^2/12+16f/(nh^3)$ | $(288f/(nf''^2))^{1/5}$ |

This recovers both exponents from one principle. The second width is for
the whole slope window. Its constant is specific to that estimator.
The first width gives the [oracle intensity](optimal-placement.md)
$a=(f'^2/(6f))^{1/3}$. Requiring each final bin to carry an equal share
of a positive estimated intensity with fixed total bin count uniquely
gives its quantiles. The [local pilot extension](quarter-pilot.md)
shows that any measurable choice among the specified finite local
resolutions preserves the leading constant under the earlier hypotheses.

## 3. Optional generalization to higher derivatives

The two-count derivative and the four-count curvature estimate belong
to one recursive sequence. Use $w_0=(1)$, $w_{j+1}=(-w_j,w_j)$,
$C_0=1$, $C_{j+1}=2^{j+2}C_j$. On $2^j$ equal subcells of $J$ put
$$
 \widehat g_j(J)=\frac{C_j}{nh^{j+1}}\sum_k w_{j,k}N_{J,k}.
$$
These are histogram height, slope, and curvature $-32D/(nH^3)$ at
orders zero, one and two. The signs at higher orders are a construction,
without an optimality assertion for those orders.

**Proposition 6.** If $f$ has degree at most $j+1$ on $I$, this estimates
$f^{(j)}$ at the midpoint in expectation. Compare one estimate to two
half-window estimates using mean integrated squared loss against
$f^{(j)}$. For $S_{j+1}=\sum_k w_{j+1,k}N_{I,k}$, the unbiased risk
difference favors a split exactly when
$$
 S_{j+1}^2>
 \left[1+(2-4^{-j})\frac{n-1}{n+1}\right]T.
$$

**Proof.** At order zero integration is exact at the midpoint for linear
functions. The recursion is the difference of the right and left
estimates divided by the distance $H/2$ of their midpoints. This proves
exactness at order $j+1$ for degree at most $j+1$ by induction.
The next centered monomial of degree $j+2$ integrates to zero against
the signs by parity and its target derivative vanishes at the midpoint.
This proves the additional degree at every step.

Put $d_{j+1}=\mathbb E S_{j+1}/n$. The difference of expected child
estimates equals $2^{j+1}C_j d_{j+1}/H^{j+1}$. Its square divided by
four is the reduction of mean squared projection error, since the target
derivative is affine. The negative squared-mean term in the variance
adds $1/n$ times that reduction. The second-moment term changes by
$C_j^2(2^{2j+1}-1)p/(nH^{2j+2})$. Thus the risk difference is
$$
 \frac{C_j^2}{H^{2j+2}}
 \left[(2^{2j+1}-1)p/n-4^j(1+1/n)d_{j+1}^2\right].
$$
Use the same factorial-moment substitution as in Theorem 5. $\square$

[Small multinomial checks](../sim/quarter_theory_check.R) verify the
normalizations and unbiased scores at orders zero through three and
enumerate the full one-versus-two risks at orders zero and one.
Run with Rscript --vanilla sim/quarter_theory_check.R. These are
numerical checks of the calculations. The proofs are written mathematics.
