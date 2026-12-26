# Fixed-offset transition audit

**Verdict.** I found no counterexample or fatal gap in the
[fixed-offset draft](../notes/critical-curve.md) under its stated
hypotheses. This is a self-audit of the paper proof, not independent
refereeing or a formal proof of the stochastic limit. The most sensitive
step is the simultaneous use of a translated path for counting and an
untranslated path for conditioning. The following checks spell out the
separation.

## 1. Test the scan constant and the choice of length units

[Proposition 1, equation (23) of Kabluchko](https://arxiv.org/pdf/1007.0312#page=7)
is a one-sided compact-domain theorem. In dimension one the integral
over starts of length $P$ and durations $1$ to $M$ is
$P\int_1^M u^{-2}du=P(1-1/M)$. The factor in front is
$1/(4\sqrt{2\pi})$. Negative excursions double it because the variance
of the difference of two standardised increments is at most two. For
the double exceedance Borell gives $\exp(-z^2+O(z))$, negligible
against $z^3\exp(-z^2/2)$. The compact theorem cannot be applied
directly to a growing domain. The blocks and discarded gaps in
Section 1 implement the iterated limit with $P,M$ fixed first.

The factor per unit of microscopic time is
$$
 (Lq)^{-1}(B_L+y)^{3/2}\exp(-(B_L+y)/2)
 =(1+o(1))L^{-2/3+3/2-5/6}\exp(-y/2).
$$
The power is zero. In particular there is no spare factor of two or
$\log L$. Keeping only one sign would halve the intensity and translate
the midpoint by $-2\log 2$. The coordinate here is $h=(L/n)^{1/3}$,
not the local preferred width $rh$. The local width enters through
the Brownian coefficient $2ar$.

## 2. Test the passage to growing blocks

All four scales must work simultaneously. With $l=\log L$,
$k=\lceil l^2\rceil$, $p=L^{-9/10}$ and $b=p/(100k)$, the checks are

| Possible failure | Controlling expression | Why it vanishes |
|---|---|---|
| Too many discarded cuts | $k(\sqrt{l/L}+\sqrt{\log n/(nw)})$ | $L=O(\log n)$ and $nw/(\log n)^3\to\infty$ |
| Cut misses its box | $k^2 l^{1/4}L^{-1/4}/L^{-1/5}$ | $L^{-1/20}$ beats the log powers |
| Score changes inside cores | $k Lp L^{-1/5}$ | $k L^{-1/10}\to0$ |
| Conditioned bridge drifts on compact sets | $\sqrt{Lpl}/(Lb)$ | $100k\sqrt l\,L^{-1/20}\to0$ |
| Shift costs too much | $k(\delta\sqrt{l/b}+\delta^2/b)$ | $\delta=l^5/\sqrt L$, giving $O(l^{17/2}L^{-1/20}+l^{14}L^{-1/10})$ |
| Too many endpoint pairs and shifts | $O(k^3L^8)e^{-c k}$ | for every fixed $c>0$ |

The very slow powers in this table rule out treating the proof as a
numerical calibration guarantee. The KMT error at the shortest length
may be multiplied by $O_P(\sqrt L)$ there. Using the largest long-bin
signal $O_P(k\sqrt L)$ at that same length would require more than the
assumptions. Section 3 correctly separates the lengths.

The weighted cubic argument bounds a count for every **fixed** width
tolerance. The constant can diverge when the tolerance shrinks. One
first fixes the desired error and corresponding width tolerance, then
lets $n$ tend to infinity and only then takes the tolerance to zero.
It does not supply a bound uniform in arbitrarily fast shrinking
tolerances.

## 3. Try to break the translated-event count

Fix one rounded exterior pair and one shift. Every candidate uses
exactly one disjoint core per box. Write $c_0=2a\bar r_z$, and bound
all errors in its cross coefficients by $e=C L^{-1/5}$.
For a competitor the gain in units $\delta\sqrt L$ at each shared
coordinate is its own coefficient and at each unshared coordinate is
zero. At least one is unshared. The selected gain minus that of the
competitor is at least $c_0+e-2(k-1)e$. This uniform lower bound
beats the slack in (5) after multiplication by $l^5$.
A shift of an entire core leaves its minimum time unchanged. The
interpolation ramps must be **outside** the core. Otherwise the change
in its minimum would not be exactly $-\delta$.

Use the Gaussian density ratio on the two ramp increments per core.
If the original increments are $x,y$, the negative log ratio is
$$
 \frac{(x-\delta)^2+(y+\delta)^2-x^2-y^2}{2b}
 \le 2C\delta\sqrt{l/b}+\delta^2/b .
$$
For the probability calculation use a deterministic mesh containing
all ramp endpoints. Translation leaves all the independent residual
bridges unchanged and shifts only those two increments per selected
cell. Thus the bound applies to arbitrary measurable subsets with the
ramp cap. Translation is a homeomorphism on path space, so each image
is measurable. Different tuple images require different strict winners.
This reasoning would fail if (5) compared with a family depending on
the realised path. The boxes, shifts and competing cores are fixed
before observing $W$.

## 4. Try to introduce conditioning bias

Let $\mathcal H$ reveal the outside paths, core minima and their times
for **one fixed** pair and shift. Include the endpoint-height bounds in
the eligibility event $A_J\subseteq E_J$. Both are $\mathcal H$-measurable.
Do not add goodness of the coupling, global optimality or the empirical
choice of $J$. For a fixed tuple let $B_J$ be the deviation of either
sum of necessary tests in Section 5, with the thresholds there.
The joint event that a good selected block violates the conclusion is
contained in $\bigcup_J (A_J\cap B_J)$. The key calculation is
$$
 \sum_J\Pr(A_J\cap B_J)
 =\sum_J\mathbb E[1_{A_J}\Pr(B_J\mid\mathcal H)]
 \le 2e^{-ck}\sum_J\Pr(E_J).
$$
The conditional probability here is on the **original** path. No
conditional probability is transferred through a Gaussian translation.
The two indicator families need not be independent of each other.
Within each family, different boxes have independent conditional
bridge shapes and use disjoint $U$ increments. Union bounds over
the shifts and pairs happen outside this calculation.

If a minimum is arbitrarily close to the end of a core, the compact
two-sided Bessel limit need not hold. The empty test must then include
the existence of a low point in the trimmed region, and the mark test
must require a high scan there. Both probabilities vanish by the long
side estimate. Dropping the extra low-point condition could admit
almost every empty cut in these cells.

Finally, a single near maximiser can spend its unit of slack on a
single wrong decision. The proof uses the sum of deficits on the whole
block. Each choice remains feasible when all the others are changed,
since the intervening regular widths are bounded below. The number of
deficits greater than $\eta$ is at most
$(O(1)+o(1)+O(k\epsilon_L))/\eta=o(k)$ for fixed $\eta>0$.
No per-site vanishing optimiser tolerance is needed.

## 5. A transform check independent of the radial ODE solver

Write $A=\int_0^\infty e^{-R_s}ds$ for standard BES(3) started at zero.
Integrating the three-dimensional Brownian heat kernel over time gives
$1/(2\pi|x-y|)$. Averaging over angular directions gives radial
potential density $2y^2/\max(x,y)$ relative to $dy$. Ordered integration
of the $n$ times and the Markov property give
$$
 v_0(x)=x,\quad v_n(x)=x\,\mathbb E_x[A^n]/n!
 =2\int_0^\infty\min(x,y)e^{-y}v_{n-1}(y)dy.
$$
At zero take the right derivative. In particular the first moment is
two and the second is six. The recursion preserves finite sums of
$(a_j+b_jx)e^{-jx}$ and can be evaluated exactly in rational arithmetic.
[The check script](../sim/critical/curve_moments.py) verifies twelve
coefficients of $I_0(\sqrt{8t})\mathbb E[e^{-tA}]=1$. With two sides,
$t=4c_*e^{-x/2}/(2ar)^2=c_*r e^{-x/2}/6$ and the marked probability
starts as $4t-10t^2+O(t^3)$. This checks the transform, not the
empirical convergence.

## 6. Verification boundary

[FastCurveAudit](../lean/Penalised/FastCurveAudit.lean) checks the
gain gap, ramp algebra, probability bound from disjoint translated
events and final union estimate. The Lean lemmas take the required
measure change and deviation bounds as inputs. KMT, scan asymptotics,
bridge disintegration, tail uniformity and the complete application
to the empirical optimiser remain on paper.

Run from the repository root:

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedCurveAuditCheck.lean
python3 oracle/sim/critical/curve_moments.py
~~~
