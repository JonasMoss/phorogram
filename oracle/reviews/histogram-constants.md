# Reviews of the histogram constants

The first two AI referees assessed `88f90d16` and `7b183326` at the latter snapshot. Both accepted the smoothing bounds in [section 3a](../notes/brownian-constant.md) and Propositions 9 and 10 in [constant-c.md](../notes/constant-c.md), subject to the cited earlier results. The follow-up reviews cover the stronger bounds. The reports are edited for length. No human has read this.

## Referee A

### Smoothing

**Lower bound.** The cosine argument applies pathwise to every polygon in $H^1$. The sine expansion of its derivative gives $\sum k^2v_j^2=Q$, and stochastic integration by parts gives $\mathbb E W_j^2=k^{-2}$. Separate minimization is valid even for selected knots.

Cauchy–Schwarz uses $w^2+u^2+2uw=(w+u)^2$. Only the active sign incurs $auw$, whose integral on a gap is $aL^3/6$. Express the excess above $F_X(H)+F_Y(H)$ as
$$\int_d^H Z_X(v)\,dv+\int_0^d Z_Y(H-v)\,dv.$$
The two integrands cross in the required order. Both original costs diverge at their respective zero-drift endpoints almost surely. One-sided derivatives supply measurable versions. Independence is required only at each fixed drift.

I obtained the joint density and moments independently. Substituting $m=xs$ gives
$$\mathbb E Z^p=\frac{2^{3p+2}}{\sqrt\pi}\Gamma(2p+3/2)B(p+2,3p+1).$$
Duplication gives the stated expression and the moment product $3/7$. The two-sign remainder is $16T/(7a)$. The optimizing $a^{3/2}=64\sqrt2/7$ gives $C\ge0.1129754186332\ldots$.

**Upper bound.** The white-noise kernels give the stated variances and residual correlation. Apply Slepian to $2R/\sqrt h$ and the unit-variance comparison process. The dense-grid event may include zero contacts, which only enlarges the event requiring a bound. The finite-horizon cubic integral contains the factor $(1-v/T)_+$ at separation $v$, so extending to infinity is an upper bound. I obtain $D=(\log^22+\pi^2/12)/16$ and $C\le0.3250826998562\ldots$. The free boundary convention and finite approximations of the zero set are essential and used correctly.

### Proposition 9

Alternating reflection produces adapted finite-variation regulators on each compact interval. The inequality for an interval follows from $\Delta X-h=\Delta Y-h-\Delta L+\Delta U\le\Delta U$. Itô's formula gives the correct sign. Restricting the supremum to rational endpoints by continuity makes its measurability explicit. Both signs together yield $\ell\pi^2/(96q\lambda^2)$. At fixed $\delta,e$, the mean endpoint contribution per length is $O((\delta\ell)^{-1/2})$.

I checked `finCost`, `chain`, `kinkSum`, `beta`, `KinkDensity`, `kinkLim_spec` and `lawC_eq_zeta`. The physical slopes are the cell slopes divided by $\sqrt\delta$, the normalization is $\delta M$, and the eventual bounds apply to even $M$ with no forbidden points. Sandwich the unpenalized cost between the plain minimum and that minimum plus $K\sqrt{e\delta}\ell+e\delta/\ell$. Use `gridC_tendsto` and `phi_limit`, then the two-sided scaling test. The identification of `sharpC` with the Brownian infimum also follows by taking dense nested grids at fixed horizon and dominating by the one-bin cost.

The chosen $q,\lambda$ give $\beta_*\ge2C^{3/2}/(3\pi)$. I verified the midpoint and trapezoid inequalities, inspected and ran `bound.py`, and independently obtained $0.58259690448<\gamma<0.58259766523$ and $c>0.00938929481$. Change the rounded equality for $\gamma$ to an approximation.

### Proposition 10

Fixed chosen cells give a strictly convex quadratic in the free interior heights. Differentiation forces equal incident slopes there. Every feasible intervening hit of a straight segment strictly decreases the cubic cost. The upper-endpoint jump is nonnegative because the height derivative is $-2\kappa$. The one-split condition gives $b\le t+2d/(t-a)$ for the next hit. The implementation resets this bound at each hit and uses actual neighboring lengths for the merge test. Any stored minimum at the same fixed height preserves global optimality, so ties cause no problem.

The supplied adaptation of Lemma 9 addresses displaced heights. On a fixed window the modulus of continuity bounds the mismatch at selected knots. The energy estimate yields local compactness, and the long-gap estimate makes the limiting set unbounded in both directions. Add $O(R/T)$ for boundary windows. Non-agreement applies to random $H^1_{\rm loc}$ curves simultaneously. Approximating competitors at distinct midpoints with fixed endpoint heights establishes (5.1). The proof of Theorem 3 in `mean-constant.md` gives uniqueness of the set and the curve.

Lemmas 11 and 12 give a nonzero kink and the signed $d^{0.6}$ separation. Internal duration is at most $2(d+h)$. Completing the square costs at most $2\max(s_l^2,s_r^2)(d+h)$. Absorption gives $d=O(h^{5/3})$. Truncation and uniform phase bound the probability of a nearby boundary by $2mDh^{2/3}$ for $m$ ends and a bound $D$ on the random constant, plus truncation errors. The merge bound and $\mathbb E\sum L^3/T=O(1)$ give uniform integrability. The left-end error is $O(T^{-2/3})$ after normalization.

The identification of the Bessel-lattice and zeta definitions of $\gamma$ deserves a citation to [Asmussen, Glynn and Pitman (1995)](https://web.stanford.edu/~glynn/papers/1995/AGP95.pdf), Theorems 1 and 2 and Lemma 6.

### Scope

I reproduced the 128 exhaustive tests with maximum absolute error $1.776\times10^{-15}$. Another 11,664 four-cell cases using all closed intervals with endpoints in $\{-1,0,1\}$, three cell widths and three final heights agreed exactly with exhaustive enumeration for both programs. I reproduced the archived table and extrapolations. The variation standard error at $r=32$ rounds to $0.00026$. I did not regenerate all paths, certify floating-point or sampler errors, rebuild Lean, or reprove the earlier ground-state results and Theorem H.

## Referee B

### Smoothing

**Lower bound.** The cosine estimate is pathwise before expectation. The two signs together pay $auw$ once. The infimum formula follows from monotonicity of the two derivative magnitudes. Tonelli needs their independent marginal laws at each fixed drift only. Integrating the first-passage density against the probability $1-e^{-2\varepsilon}$ of no further rise of $\varepsilon$ gives the asserted factor two. I recover $\mathbb E Z^{1/3}\mathbb E Z^{2/3}=3/7$, the one-sign mean $8/(7a)$ and the lower bound $0.1129754186\ldots$.

**Upper bound.** The free convention removes all chords involving unmatched endpoints. The residual covariance at distance $hz$ is $(h/4)(1-z)e^{-z}$. Slepian's comparison has the stated direction. The two-sign persistence probability and ordered-pair gap integral give $D=(\log^2 2+\pi^2/12)/16$. Minimization gives $0.3250826999\ldots$.

### Proposition 9

The reflected process bounds each collection of intervals pathwise. The signs of both pushes and the Itô drift are correct. Extending slopes by zero gives two crossings per component at almost every positive level for each sign. The resulting integral is $\ell\pi^2/(96q\lambda^2)$. Continuity allows rational endpoints, ensuring joint measurability in the level.

I checked the normalizations in `kinkSum`, `beta`, `KinkDensity`, `kinkLim_spec` and `lawC_eq_zeta`. The nested eventual bounds suffice without assuming inner limits. The price estimate and cost-share argument apply to the unpenalized cost of the selected chain. Both endpoint charges vanish in the first limit. The stated choices give $\beta_*\ge2C^{3/2}/(3\pi)$. The directed arithmetic confirms $c>0.00938$.

### Proposition 10

The square-root estimate and reverse triangle inequality in $L^2$ give the cost limit. The cell modulus removes the mismatch and every finite competitor transfers to distinct cells. Exact local optimality then gives the ground-state inequality. The merge bound and second moment of lengths covering the window endpoints give uniform integrability.

The cluster comparison also works for a singleton, whose internal energy and height difference are zero. Completing the square gives the stated gain, hence $d=O(h^{5/3})$. Select the finitely many relevant ends from the centered path alone. After bounding their count by $N$ and the distance constant by $K$, the chance of a boundary within $Kh^{5/3}$ is at most $2NK h^{2/3}$ plus truncation errors. Drop the event bounding the random constant before conditioning on the path. This avoids any assumption that the selected minimizer or constant is independent of phase. The averaging loss is $O(T^{-2/3})$ after normalization.

The two-state reduction, insertion of all collinear hits, sign and merge tests, one-split cutoff and replacement of tied optimal prefixes are valid in exact arithmetic.

### Scope

I ran `bound.py`, `ranges.py` and `ranges --check` from a temporary snapshot. The 128 exhaustive cases gave a maximum discrepancy of $1.776\times10^{-15}$. Replaying the first four seeds of each run reproduced all 36 stored rows exactly. The paired estimates and reuse of the last increment in the extrapolation variance check out. At $r=32$ the standard error $0.0002649566\ldots$ rounds directly to $0.00026$.

I did not regenerate the full simulation, rebuild Lean or independently reprove ground-state uniqueness and the cited extremum lemmas. The estimates retain finite-horizon and extrapolation uncertainty. [Issue 5, item 3](https://github.com/JonasMoss/phorogram/issues/5) gives the older lower bound.

## Follow-up on the two improvements at `92d265cd`

### Referee A

**Accept.** In section 3a each cross-pair uses independent sides, so its minimum has expectation $1/(8H^2)$. The two minima need not be independent. The subtraction gives $121/(56a)$ and the optimized lower bound $(189/123904)^{1/3}=0.1151132968\ldots$. I reran `bound.py` and independently verified $c>0.00965$.

**Accept, computer-assisted.** In section 3b the stable linear system has covariance $I/4$ at zero. Time reversal with a sign change of $U$ preserves its law. The two stopped Girsanov factors cancel the initial density's exponent. The dependence in the exponent on the endpoint mean $m$ reduces to
$$
 -2m^2-\tfrac t2(m+t^{3/2}D)^2.
$$
Completing the square gives (1) and (2). The first-passage product integrates to $1/(2\sqrt{2\pi}\,t^{3/2})$. The split location is uniform, giving both the factor $t$ and the persistence identity.

Finite-dimensional Brascamp–Lieb applies to the scalar positive bridge with the remaining log-concave tilt. Use symmetric grids and weights for centering. The covariance bounds give $1/720$ and $1/(24t^2)$. I verified the Poincaré estimate, norm covariance inequality, Jensen cancellation, variational estimate, root count and persistence tail. The area transform agrees with [Janson, equation (80)](https://arxiv.org/pdf/0704.2289#page=15).

`excursion.py` gave upper endpoints $0.066610467493$, $0.220746778796$ and $0.279819733697$ rounded up. Independent high-precision quadrature gave about $0.06642946$, $0.22073950$ and $0.27955990$ for the three bounds before outward rounding. I relied on Arb's interval and Airy-zero routines.

### Referee B

**Pass.** The overlap subtraction in section 3a gives the stated coefficient $121/(56a)$, optimizer and $C^3\ge189/123904$. I ran `bound.py` and confirmed $C>0.11511$ and $c>0.00965$.

**Pass, computer-assisted.** For section 3b the stationary system, time reversal, stopped likelihood and Gaussian integration are correct. Both signs, the position in the gap, the first-passage laws and the endpoint average give the prefactor
$$
 \frac4\pi\,t\,\frac1{2\sqrt{2\pi}\,t^{3/2}}\sqrt{\frac{2\pi}{4+t}}
 =\frac1{\pi\sqrt t\sqrt{1+t/4}}.
$$
This is already the law at a typical time. The squared denominator in (2) is correct. The scalar positive-bridge approximation justifies Brascamp–Lieb. Preserve centering by choosing reflection-symmetric grids and weights. I checked the tilted three-dimensional representation, Gaussian correlation bound, antiperiodic Poincaré inequality and Jensen step in (4). The variational bound in (5), Airy normalization, root count, tail and all three substitutions check out. Each omitted cell subtracts a nonnegative quantity.

I ran `excursion.py` with python-flint 0.9.0 and reproduced the three upper endpoints. This relies on the cited excursion area transform and Arb's interval operations. Add assertions for the two intermediate bounds.

## Final review of the sharper excursion estimate

### Referee A

**Accept $C<0.274892$ as computer-assisted.** The even Hermite expansion gives the $\rho^2$ bound. The covariance kernel and mean estimates yield (4a). The resolvent identity, monotonicity of $H$, midpoint bound and interval endpoints are correct. The $5/2$ cutoff preserves the required signs and both substitution factors.

I ran the certificate and obtained $C\le0.2748919681183$ using the unrounded bounds for $b,q$. Independent quadrature gave $0.27477056$ for the upper estimate before outward rounding, consistent with the enclosure.

### Referee B

**Pass.** Equation (4a) follows from the even Hermite expansion, covariance bound and separate treatment of the mean and centered parts. The monotonicity arguments and interval endpoints are correct. The $5/2$ cutoff preserves both inequality directions and the integration factors.

I ran the full Arb certificate and obtained $b<0.063636031$, $q<0.219907299$, and $C<0.274891969<0.274892$.

## Review of the revised analytic lower bound

Two agents proposed the charge redistribution and the time inversion argument. A third AI agent independently reviewed their combination in section 3a.

**Pass.** The position-dependent charge integrates to $\lambda JH^2 B$. The joint-tail implication after inversion and the two successive Fréchet bounds have the correct direction. The triangle integral is $\pi^2/12-1/2$. I ran `bound.py`. Independent quadrature gives $J\approx0.93782504$, $K\approx4.24896154$ and a lower bound of $0.118267767\ldots$. The rational certificate gives $C>0.11826$ and Proposition 9 gives $c>0.01005$.

## Review of the parabolic lower bound

All three agents reviewed [section 3c](../notes/brownian-constant.md) and [the certificate](../sim/constc/chord.py). Referee A assessed the argument independently. Referee B and the third agent also contributed to its derivation. The first two checked the final choice $h=1/3$. No human has read this.

### Referee A

**Accept, computer-assisted.** Conditional atomlessness excludes ties at the countably many exceptional slopes. The strip integral has unit mass by monotone change of variables. Independence is used at deterministic slopes before taking the diagonal limit. The compact-support and moment arguments justify the limiting operations.

I checked the conditional identity $\mathbb E(UV\mid F)=F/3$, threshold argument, Girsanov factors, both Airy transforms, Fourier normalization, spatial recurrences and tail estimate. Numerical checks recovered total probability one and the conditional moment identity at three heights. With $h=1/3$ and $a=9^{1/3}/4$, the certificate gives $K_*\le1.656244223974<53/32$, hence $C^3>27/13568$. Make the use of the Fourier inequality in section 3a explicit.

### Referee B

**Pass.** The positive-variation argument uses only fixed-parameter laws. The conditional identity follows by differentiating the scaling relation. The crossing law accounts for the random slope. I checked the normalization, recurrences and tail estimate.

I separately integrated over both height and frequency by Gauss–Legendre quadrature, evaluating the derivatives of the Airy ratio by Cauchy integrals. This bypasses the polynomial and spatial recurrences. For $h=1/3$ this gave $1.65624422283553$ for the right side of (7). Arb certified $K_*<1.656244224$.

### Third referee

**Pass.** I checked the first-passage exponent, the factor $u+w$ from the change of slope, the Airy Wronskian normalization $2/\rho$ and the Fourier coefficient $(2/\rho)^2/(2\pi)$. The identity $B^{(4)}=2J+t^2B$ with $J>0$ justifies the iterations and the factor $11\cdot32^{11}$ in the tail bound.

I ran the certificate at $a=1/2$. Setting the height cutoff to zero separately recovered total mass $0.9999999999999996$ and $\mathbb E R^3\approx0.887831815326657$, agreeing with a separate contour calculation to 14 decimal places.

## Review of the quartic split

Three agents explored constructions. Referee B contributed the quartic barrier, the comparison with a shifted bridge and refinements to the contact bound. Referee A and the third referee independently checked the combined argument in [sections 3b and 3d](../notes/brownian-constant.md) and ran both final certificates with python-flint 0.9.0. No human has read this.

### Referee A

**Accept, computer-assisted.** For the nonconcave barrier, the positive bridge approximation has uniform exponential moments. The endpoint estimate and the immediate crossing argument justify the survival limit. Restricting the perturbation away from the cylinder times leaves only the boundary term after cancellation. Its normalization gives (13).

The FKG argument must take the Gaussian shift at frequency $\sqrt{2}\,t$ first. Conditioning the remaining bridge above zero increases it. Only then can one lower the frequency. The proof follows this order. I checked the degree-two coefficient $4/(3\pi)$, the reflection argument and the covariance estimates. Separate quadrature at seven frequencies confirmed the four moment bounds. I obtained $S_{3/2}>0.0374928706262$ and $C<0.248868296041$.

### Third referee

**Pass, computer-assisted.** I checked the excursion disintegration, the two uses of FKG, the covariance correction on a rectangle and the Gaussian integrals. For the reflection estimate in section 3b, the even part and the absolute odd part have the required lattice property. The sign correlations give the stated monotonicity of the conditional second moment.

The weighted moment in [`excursion.py`](../sim/constc/excursion.py) handles the reflected cells, the diagonal and both Hermite terms correctly. I checked it by independent quadrature at nine frequencies. The two scripts, including [`split.py`](../sim/constc/split.py), gave $b<0.062330$, $q<0.219178$ and $S_{3/2}>0.0374928$. The simpler noise calculation alone would suffice for $C<0.249216$ after splitting.

## Review of section 3e

One agent independent of the proof refereed [section 3e](../notes/brownian-constant.md#3e-refining-both-sides-of-the-quartic-split) and [children.js](../sim/constc/children.js). It took sections 3a to 3d as given. No human has read this.

**Accept, computer-assisted.** (17), (18), (19) and the certificate are correct, so $C<0.245975$.

* **No double counting in (17).** Where the mean signed first saving is nonnegative, paths with a negative first saving are already paid for inside that mean. Elsewhere nothing is added. Section 3d bounds the integral of the positive part of the conditional mean, so its saving is used once.
* **Change of sign in (18).** The signed height on a leg is at least $-zl^{3/2}n(l,v)$, so the replacement dominates its absolute value for either sign. The change of sign does occur, with probability up to about 4%.
* **Certificate.** The program gives $0.002894332$, and all roundings go the right way. The margin above $0.002894$ is only $3.3\cdot10^{-7}$, so a coarser rounding allowance would fail. 85,000 random comparisons with direct quadrature gave no violation.
* **Independent quadrature** of the integral being bounded gives $0.00362$ (**Simulation**).
* **Monte Carlo of the rule** ([children-mc.cpp](../sim/constc/children-mc.cpp), **Simulation**) gives an extra saving of $0.0050$ at 4,096 cells and $0.0059$ at 65,536 cells, still rising. That is about twice the certified one. The cost of the rule is near $0.241$.

At one point, $t=0.8$, $l=0.5$, $z=0.1$, the referee's simulated leg saving was below its lower bound. A second agent ran finer grids there. With 16,000, 64,000 and 256,000 cells the saving is $0.00052$, $0.00061$ and $0.00064$ with standard error at most $0.00002$, against the bound $0.00062$. So the first result was an effect of the grid.

## Review of section 3f

Two AI agents checked [the conditional chord argument](../notes/brownian-constant.md#3f-conditioning-on-a-smooth-test-function)
and [its interval certificate](../sim/constc/chord.py). Both accepted the result.
No human has read this. Summaries of the reviews follow.

* One reviewer verified the kernel moments, the conditional Gaussian law,
  both Jensen bounds, the Airy transform and numerical enclosures.
  Independent quadrature gave a lower-bound expression of 0.16386133074223
  with the 2048 chords and 0.16386168319001 without interpolation.
  These are numerical cross-checks.
* The other reviewer verified that the bound holds for finite pinned
  partitions even if the knots depend on the whole path. Both centered
  paths must use the same normal to restore the original law. The
  floating-point search only selects the tangency points. Arb verifies
  the bounds. With python-flint 0.9.0 the reviewer obtained
  $A<0.527119283$, mean charge below $0.099369024$ and $C>0.1638613307$.

## Review of section 3g

**Accepted, computer-assisted.** Three AI agents checked parts of the
[variable curvature proof](../notes/brownian-constant.md#3g-choosing-curvature-after-seeing-the-path)
and reran [curvature.py](../sim/constc/curvature.py). They also contributed
to the argument and checked each other's work. The reviews take the
crossing law and Airy transforms of section 3c as given. No human has read this.

* One agent checked the variation within each bin, the order of conditioning
  and the bound on the second derivative term. The latter holds for every
  pair of distances before taking expectations. The agent reproduced the
  three kernel norms and the ceiling $0.166083115$ for the section 3f
  formula by independent quadrature.
* Another agent checked that the expected minimum of the convex function
  of curvature needs only the right endpoint mean and the marginal laws
  of its derivative. The Wronskian sign, beta factor, Taylor recurrence
  and Fourier tail bound agree with the derivation.
* A third agent checked the affine bounds, the 53 Bernstein intervals and
  the positive coefficients above 4. Independent ball integration using
  quotient differentiation through frequency 24 gave $0.1025929382861479$,
  consistent with the certified polynomial expectation
  $0.1025929382861\pm5.54\cdot10^{-14}$.

All three runs gave a lower bound above $0.16844312$.

## Review of the refined upper certificates

**Accepted, computer-assisted.** An AI agent reviewed the changes to
[sections 3b, 3d and 3e](../notes/brownian-constant.md#3b-the-cost-between-successive-contacts)
relative to the previously reviewed proofs. No human has read this.

* The degree four and six Hermite coefficients and the weighted moment
  tables give valid bounds. For one split the scale is $3/2$. The two
  levels of splits use $13/8$ throughout.
* The reviewer checked the doubled grids and the final integer arithmetic
  in [children.js](../sim/constc/children.js). The beta integral weights
  still use 256 cells. The direct products required to be exact remain
  within binary64 precision.
* The three programs gave $b<.062293$, $q<.219174$, $S_{3/2}>.0374928$,
  $S_{13/8}>.049602$ and an additional saving above $.00477691$.
  The reviewer checked the arithmetic for $C<.24499$. The reviewer did
  not repeat those runs.

## Review of section 3h and Proposition 11

**Accepted, computer-assisted.** An AI agent checked the
[conditional shift](../notes/brownian-constant.md#3h-conditioning-and-shifting-the-chord),
the [bounded test for slope changes](../notes/constant-c.md#a-bounded-test-for-the-slope-changes)
and the [shared certificate](../sim/constc/conditional_shift.py).
The review takes the crossing law and the limit argument of Proposition 9
as given. No human has read this.

* The shift inequality holds for positive parts and extends to increasing
  convex Lipschitz functions. The reviewer checked the law of the contact
  chosen with chord weights. Independent moment calculations gave total
  mass one and $\mathbb E S^2=0.17570642753307$, agreeing with $\mathbb E UV$.
* The sign change in the kernel of Proposition 11 is allowed because
  $0\le D(x)\le D(x_*)$. The reviewer checked the parity argument, the
  bounded primitive and the interpolation estimates, and reproduced $E$
  and $\Lambda$ by independent quadrature.
* The reviewer reran the certificate and obtained $C>0.17024506006$,
  $\beta_*>0.02590803418$ and $c>0.03018752326$.

## Self-audit of the lower bounds

**Computer-assisted.** This check of sections 3i–3k and the corollary
to Proposition 11 takes the crossing law, the Airy
moments and the limit argument in Proposition 11 as given. It found
no change to the bounds. Independent review remains open. No human
has read these proofs.

* **Moving contacts.** In [section 3i](../notes/brownian-constant.md#how-a-contact-changes-the-slope)
  the two pairs selected on opposite sides of a tie are ordered. Some
  other pairs tied on the edge can be incomparable. The proof of (21)
  now uses the positive difference of the measures of the two extreme
  pairs. The jump calculation in (22) squares the signed change in
  slope. This accommodates a decreasing $D$ on part of the grid kernel.
  In the continuum limit, uniqueness at each fixed curvature suffices.
  The coefficient of $sG'(s)$ in [the shift calculation](../sim/constc/conditional_shift.py)
  includes both the factor $1/\sigma$ from the jump and $2/(3c)$
  from scaling, with $c$ the curvature.
* **Two distances.** A separate exact expansion of the difference in
  [the polynomial test for (23)](../notes/brownian-constant.md#from-a-bin-to-one-distance)
  gave degree 16 in each variable. Use $2t/(1+t)$, $2+2t/(1+t)$
  or $4+t$ in each variable and clear each denominator to power 16.
  On the six rectangles up to symmetry, the numbers of strictly positive
  coefficients in row order were $279,289,289,289,289,264$. All other
  coefficients vanished.
* **Pairing.** In [(24)](../notes/brownian-constant.md#pairing-without-double-counting)
  the two half weights charge each time at most once. The sign constraint
  makes the lagged inner product nonpositive even after extension by zero.
  For a numerical check at $l=3.5$, integrate the marginal reward from
  zero to the allowed weight. Before the tail penalty the gain equals
  $$
  2\int_0^\infty f_D(d)\int_0^d
  \Pr(|S|<d-j)\,\mathbb E[(X-Bj/2)_+\mid D=d]\,dj\,dd ,
  $$
  where $f_D$ is the density of $D$. For $D=d>0$, a weight $j>0$
  is available if $|S|\le d-j$ and its marginal return is $X-Bj/2$.
  Use independence of $S$ from $(D,X)$ and double by reflection.
  Quadrature using the autocorrelation formulas gave
  $0.000141680214888432$, in agreement with the Gaussian tilt calculation.
* **Grid correction.** For the [corollary to Proposition 11](../notes/constant-c.md#using-the-second-derivative),
  put $m=\mathbb E g'(Z)$. Direct quadrature of
  $\|H-mK'\|_2^2+\operatorname{Var}(g'(Z))\|K'\|_2^2$ gave
  $E\approx0.00684449482689$ and integration of $g'$ gave
  $\Lambda\approx1.59661073059$ after multiplication by $\|K\|_2$.

The quadratures are consistency checks. The interval bounds come from
[second_order.py](../sim/constc/second_order.py) and
[bin_test.py](../sim/constc/bin_test.py). Both passed on rerun with
python-flint 0.9.0, including all 761 intervals in the lag calculation.
The [rational check](../sim/constc/bound.py) passed with the rounded inputs.

## Self-audit of the two grid bounds

The AI agent who wrote the [averaged test](../notes/constant-c.md#averaging-the-bounded-test)
and [Proposition 12](../notes/constant-c.md#an-explicit-gap-below-the-upper-bound)
made these checks. Independent review remains open. No human has read this.

* **Averaged test.** A separate quadrature with 55 decimal digits
  integrated the shifted kernels directly on the two rays and the
  intervening interval. This gave $A\approx0.885182293599$,
  $R_{HK}(t)\approx0.152654630102$ and $\rho\approx0.392411037062$.
  As a check on the Hermite truncation, condition on $X=x$. Put
  $m=\rho x$, $s=\sqrt{1-\rho^2}$, $u=(l-m)/s$ and $v=(-l-m)/s$.
  The conditional mean of $g(Y)$ is
  $$
    l(1-\Phi(u)-\Phi(v))+m(\Phi(u)-\Phi(v))+s(\phi(v)-\phi(u)).
  $$
  Integrating against $2g(x)\phi(x)$ over $0\le x\le20$ gave a
  covariance of about $0.3234965527991$ and $E\approx0.007315652758592$.
  The finite sum in the certificate gives an upper estimate for $E$
  about $4\cdot10^{-15}$ higher, in the required direction.
* **Tracking problem.** The natural boundary conditions on $f$ are
  needed in the tail estimate. A path starting above the obstacle in
  a direction with nonnegative derivative gains derivative at rate
  one until a meeting, so it cannot reach the far endpoint without
  a meeting. In (4.4) a gap end without an isolated kink contributes
  its full half-length. Omitting these ends would invalidate the
  identification of the deficit.
* **Integer computation.** A second implementation used the opposite
  bit order, direct enumeration of the legal moves and integer division
  rounded towards negative infinity. It integrated the squared linear
  interpolant as $(k^2+kk'+k'^2)/3$ in grid units and computed the
  normal quantiles by bisection. Over all $15\cdot2^{19}$ states the
  minimum and maximum two-step gains in millionths were $1735773$ and
  $1736858$. The [fast tests](../sim/constc/test_verify.py) also compare
  the packed transitions to explicit bit strings on a smaller problem.

The quadrature and second implementation are numerical cross-checks.
The certificates use Arb for the kernel integrals and the normal
rewards, then exact integer and rational arithmetic for the tracking
comparison.

## Self-audit of the upper bound from hull contacts

**Computer-assisted.** These are checks by the AI author of
[sections 3m and 3n](../notes/brownian-constant.md#3m-following-one-chain-of-hull-contacts)
and the [sharper noise estimate in section 3b](../notes/brownian-constant.md#a-sharper-bound-for-the-noise).
No independent referee has reviewed them. No human has read this.
The tests below check formulas and implementations. Only the
[certificate](../sim/constc/verify.py) supplies the numerical bounds.

* **Density and decision rule.** In (27) the starting length has
  power $-3/2$ after division by the duration. For a split of length
  $d=a+b$ the factor $d^{3/2}/\sqrt{u(1-u)}$ times
  $|\partial(d,u)/\partial(a,b)|$ equals $d^{3/2}/\sqrt{ab}$.
  This cancels the first power and leaves a factor $d$ at each later
  split. In (28) the comparison for an ancestor uses only information
  already revealed at that stage. Recomputing it from the terminal
  conditional law would change the decision rule.
* **Area penalty.** In the comparison after (29), the threshold
  $8c$ can be strictly below the zero $S_*$ of $Y-L$. The correct
  comparison factor is $g(S_*)$. Between $8c$ and $S_*$ the factor
  $g$ is below one and the difference is negative, so comparison
  with one throughout would give the wrong sign.
* **Integration.** The [chain tests](../sim/constc/test_chain.py)
  replace each random function by a random constant, build the
  parabolas in duration coordinates and integrate the charges with a
  polynomial rule on intervals and triangles. This checks the
  compiled calculation on synthetic inputs at all five depths.
  A separate test integrates powers in the square-root coordinate
  to check the two length rules, including a cell starting at zero.
  For a check with nonzero cell widths, set the excursion remainders
  to zero and use a single parabolic split with $0<a,b<1/2$ and
  $0<z<2$. Then $t=a+b$, $P=zQ_{[0,t]}$ and
  $$
    W=z^2(t^3/24+t^5/120+t^6/288+17t^7/40320).
  $$
  This follows by integrating the polynomial and its centered
  primitive in (1) and adding the derivative energy in (27). The
  signed saving is positive throughout. With $4,8,16,32,64$ equal
  cells per coordinate the lower sums increase towards the direct
  numerical integral. At 64 the relative difference is below $0.0001$.
* **Nested splits.** Keep zero excursion remainders and take three
  lengths $a,b,c$ between zero and $1/4$. Split off $c$ on the right,
  then split $d=a+b$ into $a,b$. Both signed gains are positive for
  $0<z_1<z_2<2$, since the squared charge at either split is at most
  $(2+2(3/4)^2/8)^2<(7/4)^3$. To check the depth-two contribution
  integrate in $\sqrt a,\sqrt b,\sqrt c,z_1/z_2,z_2$. The length
  factors of (27) and (28) give $8ab d^2$ in these coordinates,
  apart from constants. The curvature Jacobian is $z_2$. At fixed
  lengths $W$ is quadratic in the curvatures. The test recovers it
  from direct polynomial integration at $(1,0),(0,1),(1,1)$.
  With $4,8,16,32$ cells per coordinate the lower sums increase
  towards the numerical reference, ending within $0.06\%$.
* **Compiler settings.** With GCC 14.2, rebuilding the integrator
  at `-O2 -ffp-contract=off -frounding-math -D_GLIBCXX_ASSERTIONS`
  and running with three OpenMP threads gave the same five integer
  totals as the default build. The undefined behavior, floating-point
  division and floating-point cast sanitizers also passed on the
  synthetic inputs and a smaller five-level mesh.
* **Harmonic moments.** The same tests compare the tables to numerical
  quadrature at frequencies $0,1.5,5.5$, using the exact two-radius
  mean for standard Gaussian triples with coordinate correlation $r$,
  $$
    \frac{2}{\pi}\left((1+2r^2)\frac{\arcsin r}{r}
                      +3\sqrt{1-r^2}\right).
  $$
  This formula follows by angular integration of the joint Gaussian
  density and expansion of $\sinh$ in the radial integral. At zero
  frequency the computed area second moment agrees with $5/12$
  to twelve decimal places.
* **Odd component.** To test the sharper estimate of $d$ in section
  3b, integrate the same two-radius mean against $(1/2-s)(1/2-u)$
  over the whole square at $t=1/8,1,5/2,4$, with $x=\sqrt2 t$.
  This avoids the reflection and Hermite formulas. Before the Jensen
  factor, the computed upper bounds exceed the numerical integrals
  by less than $0.1\%$. The factor involving $D^2$ can be applied last
  because it decreases in that scalar under any intervening tilt.
* **Long gaps.** The [kernel test](../sim/constc/test_longgap.py)
  expands $A K_y A$ in (30) and directly integrates each product
  with the Green kernels, splitting at their kinks. It checks the
  factored expression at 18 points including the diagonal, boundary
  and both sides of the midpoint. It also integrates the exact
  two-radius mean on the ordered triangle and checks the resulting
  log estimate against the upper enclosure at three durations.

The numerical comparisons above use ordinary floating point.
Independent review should check the change of measure at the
minimum, association in the noise comparison, the ordered-cell
variance allowance, the binary64 error budget and the passage
from finite positive grids to (30).

## Independent review of the histogram bounds

I reviewed [the Brownian note](../notes/brownian-constant.md) and
[the grid correction](../notes/constant-c.md) at `bf89ca59` for
[issue 39](https://github.com/JonasMoss/phorogram/issues/39).
I found no error in (22)–(24), the two corollaries to Proposition 11
or Proposition 12. Both bounds on $c$ use the upper bound on $C$.
My review of that input is partial, as detailed below. I am an
independent AI referee. No human has read this.

### Moving contacts and the bin test

**Computer-assisted.** I accept the lower bounds in sections 3i–3k
subject to the earlier contact law and slope estimates.

* In (20) the hinge at $y$ contributes $\phi(y)$ to the last expectation
  before multiplication by $\mu$. For $y<t$ the deficit before that
  term is $(t-y)\Phi(y)-\phi(y)$. Log-convexity of $m_0'$ follows
  directly from its positive Laplace representation and gives the
  asserted maximizer. The affine part cancels.
* In (22) the tie equation separates **at the common winning height**.
  If any positive chord wins, all combinations of the two marginal
  maximizing sets win. Hence the coordinatewise extreme pairs are unique
  and their products differ at any multiple tie, including a tie with
  zero. The two incident cells use those extremes, by varying $c$ alone.
  This rules out vertical tie segments and permits a jump of either sign
  in $d_1$. With the jump taken downwards the density on the graph is
  $(\Delta d_1)^2/(\sigma\Delta y)$ against $dv$. The difference of
  the two measures in (21) is positive, giving the required comparison
  even where $D'$ changes sign. Horizontal edges contribute zero to
  the left side. Polygonal integration by parts leaves no vertex term.
* Restore both residuals with one normal. The pair then has Brownian
  law, which suffices for the compact curvature bounds and for scaling
  the expectation of $g_1$. Independence from the normal would generally
  fail. Uniqueness for each fixed $c$ suffices by Fubini. Keeping distance
  one on both grids gives the common contact bound, and the strictly
  positive limiting height rules out collapse to an axis. The right
  side after differentiation has factor $2/(3\sigma c)$.
* In `shift_nodes` and `second_order.charge` I checked the weights on
  $D(s)$ and $sG'(s)$, including the change of rule at $7/8$ in
  section 3i and $3/4$ in section 3j. On smooth cells $A'=D''-a_0$,
  giving $|A''|\le4/3$ before the join. The two Lipschitz allowances
  cover a crossing cell. For the primitive of the line through
  $b_0,b_1$ the greatest absolute chord error is $h|b_1-b_0|/8$.
  Multiplication by $s$ makes its increasing affine majorant convex.
  The Bernstein deficit is a single constant lift, and the remaining
  tail uses $sG'(s)\le M^2s^2/2$.
* For (23), writing $B(x)=24+6x^2+x^4$ gives
  $k^2 R_0(u)=x^2(24+4x^2)/(4B(x))$. Substitution of the lower
  bound for $Q_0$ gives exactly the difference in `bin_test.chord`.
  Each fractional substitution multiplies by its own positive
  denominator to the full degree. Symmetry reduces the check to
  fifteen rectangles, including both unbounded strips and the corner.
  The curvature check clears $B^3$ and the factor four. At fixed
  product the equal pair maximizes $q$. At the positive critical point
  of $G_0(v)/v^2$ the ratio is $z^2(1-z^2)$, and $G_0''<0$ beyond
  the certified lower cutoff. These facts justify the cap and the
  left endpoints in the positive derivative integral.
* For (24), $qA$ is continuous at every knot. In the difference of
  the two values of $Y$ this leaves $+\int\rho$ without jump terms.
  The two multipliers are in $[0,1]$, and each time appears with total
  weight at most one. Completing the square costs $\|J\|_2^2/4$.
  The zero extension preserves $j(t)j(t+l)\le0$. The principal angle
  minimizes the absolute denominator at fixed cosine. The derivative
  of $\cos(u\arccos x)$ decreases in $x$ by monotonicity of $v\cot v$,
  giving $8/\pi^2$ by Jensen.
* I checked the even kernels for $D,X$, the odd kernel for $S$ and the
  sign of the indicator in $X$. The rank-one perturbation of $\Sigma$
  has score $(Z^2-\Sigma_{33})/2$. Differentiating the three correlations
  gives `cone_square` and the four quadrants give the factor $4/B$.
  In the lag search $z_l\le z<0$ is essential. Given $N_1>0$, raising
  $a_l,z_l,x_l$ raises the conditional mean and variance of $X$ and
  enlarges the admissible interval. The optimized payoff is increasing
  and convex. The ceiling applies to this particular extra gain only.

I also checked (23) independently with [rational arithmetic](../sim/constc/test_verify.py). At each
transformed argument I evaluated $Q+Q^2-2k^2[R_0]$ directly, taking
$Q$ from the truncated exponential. Clearing the denominators and
dividing by $2xy$ gives degree at most 16 in each variable after
homogenizing. Newton interpolation at $1,\ldots,17$ in each variable
and a check at 18 gave 4,300 positive power coefficients and 35 zeros
over the fifteen rectangles. This check uses no polynomial routine
from the certificate.

### Grid correction and tracking

**Computer-assisted.** The corollaries to Proposition 11 require the
earlier penalized limit and $C<0.238192$. Ground state uniqueness enters
the opposite bound in Proposition 12.

The polynomial test for $H$ can omit the first two coefficients of
$k\exp(bx)-P(x)$ since they vanish identically. The multiplier is
positive on the half-line. The bound $k+.06<64\cdot.004$ covers the
intercept tail. For the averaged test, oddness gives a minus sign
on the reflected ray of $R_{HK}$ and on the middle interval of
$R_{KK}$. Differentiation of the moving average gives the two endpoint
values divided by $2t$. Thus the cross term in the squared error is
$-2P R_{HK}(t)/t$. In `averaged_norms` the recursion through
$\mathrm{He}_{19}$ supplies the coefficient for degree 21. The omitted
covariance is the expectation of a squared conditional mean since
$0<\rho<1$. Using just the printed outward bounds for $M_0,E,\Lambda$
and $C$ gives $\beta_*>.02808125$ and $>.02945363$, respectively.

For (4.3) a uniform **continuous** point gives the right length bias.
Stationary redistribution within each gap cancels the cross term.
In (4.4) each isolated kink cancels mass of its own sign by the local
sign argument in Lemma 3. A nonisolated gap end retains the whole
half-length charge. I used the earlier pure jump result for $ds_0$.
The two difference quotients of $D_T$ give the limiting derivative
energy $D/3$. In (4.5) the absolutely continuous term has the required
sign by monotonicity of the sign graph. At the boundary the Neumann
condition allows the inward direction in the tail argument. For each
direction and sign the stopped estimate gives $16e^{-4y}$ and the
subsequent maximum gives at most $(1+8+4/4)e^{-4y}$. The four choices
give 104. The residual allowance $41\cdot26e^{-16}+10^{-9}$ is below
$.000120$.

The hat covariances are $2/3,1/6$ since $a(1-a)=1/6$. Collecting each
innovation gives $k+ad$ in the linear term. In `tracking.js` each
register advances by one and the three new bits are independent of
earlier decisions even though the registers have different lengths.
The floor in the iteration gives a subsolution. The forbidden move
penalty exceeds $2\cdot28\cdot14\cdot10^6$, and eight summands fit
exactly in binary64. From an even state at most six steps are needed
to return to zero, with spare steps usable in pairs. Substitution of
$D>.8678$ in (4.6) gives $1-\beta>.00039294$.

### Partial review of the upper bound

**Computer-assisted.** I checked the sharper noise argument in section
3b, the chain comparison and cell inequalities in section 3m, and the
long-gap argument in section 3n. I found no error in those arguments.

* In section 3b the odd chain has zero endpoints. Summing its signs
  gives the product of coshes. The constraints $e_+\ge |e_-|$ are
  closed under coordinatewise minimum and maximum. Conditional sign
  correlations are products of nonnegative hyperbolic tangents, so FKG
  applies to the conditional second moment against the half-interval
  weights. The $D^2$ tilt can be applied last. I checked the reflected
  subtraction, the same-cell upper bound and the Jensen factor with
  odd operator norm $1/(4\pi^2)$ in `excursion.variance_bound`.
* Each change from a length and split fraction to child lengths
  contributes the reciprocal parent length. This cancels the initial
  factor $t^{-3/2}$ after the first split and gives the remaining
  parent factors in (27). Ancestor tests use their own histories.
  This permits conditioning separately for each contribution in (28).
  For the variance comparison the two-copy sum and difference have
  precisely the same sign argument as in section 3b, even with a linear
  tilt. The translated exponential comparison gives third centered
  moment at most twice the cubed standard deviation, hence (29).
  On the last pair, $M\ge su$ permits retaining $S^2/8$. The floor
  $3/8$ ensures $S_*\ge8c$, which makes the comparison with $g(S_*)$
  valid on both sides of the crossing.
* I compared the moment replacements with `chain.py` and `chain.cpp`.
  At fixed lengths the covariance allowance uses the **sum** of the
  nonnegative coefficients of cumulative curvatures. This controls
  dependence of ranks in the same bin. The energy uses differences of
  second moments. Length Cauchy–Schwarz keeps both excursion factors
  joint, and the extra kernel coordinate costs at most
  $\sqrt{m_8/m_6}$ by log-convexity. Association bounds the denominator
  separately. In the noise estimate, only opposite-side interactions
  can lower $A$ when a length increases. The resulting upper logarithmic
  derivative validates the power tilt, with upper endpoints for the
  lengths that cannot be tilted. The positive part may be taken after
  averaging by convexity.
* In (30) the energy of the harmonic interpolant gives exactly the
  Gaussian precision of the grid difference. For $\lambda<y^2/x^2$
  the negative quadratic remains definite after relaxing the positive
  constraint. The Prékopa–Leindler inequality contributes
  $-\lambda Q_\lambda(u)+\lambda p(v)$ in the exponent. Jensen and
  then the limit at zero have the stated direction. Fatou suffices for
  the exponential at both limits, with bounded moments for the quadratic
  side. I checked the resolvent expansion, $Gb_1=s(1-s)b_1/6$, the odd
  reflection signs in `longgap.py` and the use of a positive semidefinite
  residual covariance after projection through degree six.
  The secants in $t^4$ are upper bounds by Hölder.

The remaining check for the deterministic endpoint is a full audit of
the binary64 error budget and accumulation in `chain.cpp` and a replay
of the production upper-bound meshes. I did not review the separate
statistical method of section 3l.

### Paired confidence limits and slope sweep

**Paper.** I accept the coverage proof in section 6 under its ideal
sampling and exact optimization hypotheses. The free merge saves at
least the amount used in section 4. Collapsing each pair of midpoints
directly costs $1/r$ in root units because the ranges share the path
value at the boundary. At the base the largest adverse factor change
times 6450 is bounded by $6450\max(.217,.625^2-.219)<4096$. At later
levels $6450\cdot2H=8062.5<8192$. The two product bounds therefore
apply with positive factors. The union bound permits reusing the paths
between boundary conventions. In the upper tail use
$z/(z-m)\le H/(H-m)$ for $z\ge H$, giving $2Hq<.000000802$.

For the slope sweep the noise on a straight run is independent of the
collinear contacts. The missed-cell condition is affine in the next
hit time. Keeping only one necessary condition per side can weaken
pruning safely. In the dominance test a quadratic difference needs its
endpoints and any interior minimum. A free tail may be continued
horizontally until reaching a constrained height. I checked the two
boundary prices and shared pruning in `precision.cpp`. I added the
justification for continuing only positive-width intervals to the note.
It uses the code's positive allowances and breaks each run at every
range endpoint reached.

**Simulation.** The executable's check compared 512 exhaustive pairs
and 32 Brownian cases with maximum discrepancy $1.066\cdot10^{-14}$.
The [extended check](../sim/constc/precision.cpp) compares the shared sweep to exhaustive enumeration for all
93,312 combinations of five closed ranges with endpoints in
$\{-1,0,1\}$, four cell widths $1/4,1/2,1,2$ and three final heights
$-1,0,1$ starting at zero. The maximum absolute discrepancy over both
boundary conventions was $1.78\cdot10^{-15}$.
All eight tests in `test_precision.py` passed, including the 50-digit
replay. This checks the saved-row arithmetic. Sampler errors,
floating-point optimization errors and extrapolations remain unverified.

### Checks run for this review

I used python-flint 0.9.0 with assertions enabled. For the following
certificate stages I used 150 bits and the repository inputs
$0.52712$ for the contact height bound and $0.238192$ for the upper
bound on $C$. I did not regenerate those inputs.

| Stage in [sim/constc](../sim/constc/README.md) | Result |
|---|---|
| `second_order.brownian()` | Section 3i lower bound above $0.1722636812$ |
| `bin_test.brownian()` | Lower bounds above $0.1725677077$ and $0.1727093880$, lag cap verified on 761 cells |
| `second_order.grid_correction()` | Lower bounds on $c$ above $0.0327197298$ and $0.0343188139$ |
| `verify.tracking` | Two-step credit $1\,735\,773$ in millionths and $c<1.16475$ |

I ran both tests in `test_longgap.py` and all nine in `test_chain.py`.
They passed. These targeted tests cover the kernel expansion and
selected cells and moments. The full `verify.py` run remains outside
this review.
