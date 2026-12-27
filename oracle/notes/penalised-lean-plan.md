# Lean plan for penalised histograms with a minimum width

[Fast-width penalty stability](../lean/Penalised/FastPrice.lean) proves the conditional factor-three transition and finite-error bounds in Lean.

**Recommendation.** Plan both regimes together. Build a shared finite-sample library, then finish the critical-width squared-risk theorem first. Keep the two limiting optimisation arguments separate. Neither needs a numerical comparison with regular bins.

See [empirical transfer](../lean/Penalised/H1Profile.lean) for the integrated derivative, coupling and conditional risk limit.
The [sharp global MISE theorem](../lean/Penalised/EdgeLimit.lean) completes the critical-width least-squares limit for every H¹ density on the unit interval.
The [gluing theorem](../lean/Penalised/GlueExpected.lean) yields the unrestricted fixed-patch limit in probability and expectation.
The [empirical block risk theorem](../lean/Penalised/ErrorGrid.lean) transfers the limit to constrained fits on positive patches.
The [Brownian summation theorem](../lean/Penalised/SumCoupled.lean) gives the integrated mean-square limit following (16).
The [boundary insertion theorem](../lean/Penalised/BoundaryWeight.lean) completes equation (13) for least squares.
The [clock-freezing theorem](../lean/Penalised/ClockLimit.lean) completes equation (15) on ordered blocks.

For the completed first stage see [the Lean risk-rate results](../lean/Penalised/Rate.lean). See also [Brownian limits and critical prices](../lean/Penalised/Tilt.lean) and [common cuts](../lean/Penalised/BrownianPeak.lean). The rest of this document records the initial plan. The source inspection below used the repository's Lean and mathlib v4.37.1. External candidates were checked at source level only. The implementation now adds the Penalised target and the DKW excerpt at the existing pins.

## Statements to freeze before writing proofs

Use the normalisation in [Power penalties](power-penalties.md). For a partition of the known unit interval, empirical height $g_I=N_I/(n|I|)$, and a **total** score, write
$$
 Q_\alpha=n\int\phi_\alpha(g),\qquad
 W_\alpha=\sum_I g_I^\alpha(1-N_I/n).
$$
Compare $Q_\alpha-\lambda W_\alpha$ against every admissible partition up to additive deficit $\Delta_n$. Allow real cuts, count every bin, use $0^0=1$, and retain the strict-left CDF convention. State scalar-count penalties and the truth-aware outer count oracle separately. In particular the count oracle first optimises the empirical score at each count.

| Target | Hypotheses and conclusion | Source |
|---|---|---|
| C. Critical width | $n^{1/3}w_n\to c>0$, fixed $\alpha,\lambda\ge0$, fixed $H^1$ density including zeros. Scaled ISE $n^{2/3}\lVert g-f\rVert_2^2$ tends in mean absolute deviation to $c^{-1}\int_{f>0} f C(c^{3/2}f'/\sqrt f,\lambda)$. | [H¹ draft](h1-fixed-width.md), [audit](h1-proof-audit.md) |
| C+. Strengthenings | All finite moments of the deviation tend to zero for orders $\ge1$. Deterministic total tolerance $o(1/w)$ through power one, $O(w^{\alpha-2})$ above one. Prove necessity separately with the quantifiers in §6. | [H¹ §§2, 5–6](h1-fixed-width.md) |
| F. Faster shrinking floor | First $w=K n^{-\beta}$ with fixed $K>0$, $1/3<\beta<1$. Then $\Lambda=2\log(n^{-1/3}/w)\to\infty$ and $nw/\log n\to\infty$ in full generality. Positive piecewise regular densities as in the draft. For the prescribed near-critical weighted price, $mh\to kM_0$ and $D_\gamma/h^2\to(k/2)M_\gamma$ in probability, $h=(\Lambda/n)^{1/3}$, $k=6^{-1/3}$, $M_j=\int f^j(f'^2/f)^{1/3}$. | [Width rule](width-optimal-price.md) |
| F+. Selection | Prove weighted-family optimality, the price regimes and then the fixed-count curve and outer oracle, respecting ties and the separate assumptions of each draft. | [Fit then count](fit-then-count.md), [joint law](unified-fit-loss.md), [powers](power-penalties.md) |
| H. Comparison | Regular $H^1$ bias, homogeneous scaling, exact best-constant reduction, and matching logarithmic orders. Leave the numerical sign open. | [Universal heterogeneity §§1–3](universal-heterogeneity.md) |

“Faster” refers to the shrinking floor. The proposed polynomial-floor loss scale is $(\log n/n)^{2/3}$, **slower** than $n^{-2/3}$. Do not transport the expectation claim to forward KL. In Lean, use a separate finite-loss event or extended values when a bin is empty. Real.log at zero is totalised.

## Work breakdown

Difficulty estimates are relative to this repository. **1** means routine algebra, **2** a short group of lemmas, **3** a substantial module, **4** several coupled modules, **5** a research-scale proof with an interface or mathematical risk. These are planning judgements, not elapsed-time predictions. As calibration the existing H1Counts, SharpRisk and HaarRisk directories contain roughly 5.6k, 6.8k and 14.8k Lean lines respectively, excluding dependencies. A 5 can be a project that size on its own.

| ID | Deliverable and acceptance test | Needs | Difficulty |
|---|---|---|---|
| S1 | Width-valid partitions, ordered cuts, concatenation, splitting and simultaneous replacement. A near-fit bounds the sum of positive local gains. | Count | 3 |
| S2 | Empirical height and tangent identities, least squares first. Prove exact score gain and integrated bias/noise decomposition. Add power convexity and separate KL empty-bin cases. | S1 | 2 → 4 |
| S3 | Positive-tolerance measurable selectors for real cuts and prescribed counts. Prove theorems for any measurable near-fit first. | S1–2 | 4 |
| S4 | Local count maximum moments, uniform height bounds, exceptional-event estimates. First prove second and fourth moments. | Count, H1Counts | 4 |
| C1 | Refine each parent into widths in $[w,2w)$. Prove bounded scaled MISE for least squares on **all** $H^1$ densities, then uniform integrability and vanishing small-density contribution. | S1–2, S4 | 3 → 4 |
| C2 | Compact Brownian partition problem at fixed integer horizon. Square completion, surrogate, tilt secants, dyadic moment bounds, subadditive mean limit. | S1 geometry, Gaussian paths | 4 |
| C3 | Pathwise tent comparison forcing a common cut, followed by positive probability and measurable marking. | C2, reflection, shifts | 5 |
| C4 | Uniqueness of the fitted step function on deterministic horizons, extension from random endpoints, segment differentiation and summable boundary errors. Conclude $H_q(\theta,\lambda,0)=C(\theta,\lambda)$. | C2–3 | 5 |
| C5 | Insert block boundaries and control trimmed bins with additive tangents. Prove (13) in the draft including both terms. | S1–2, S4, C1 | 4 |
| C6 | Fixed-block comparison via KMT, average $H^1$ slopes, freezing and variance estimates. Obtain the two deterministic secant bounds *before* using differentiability. | C2, C5, KMT | 5 |
| C7 | First finish $\alpha=1$ in $L^1$. Extend to general powers, zeros, all finite orders, then prove the two adversarial tolerance constructions. | C1, C4, C6, power version of S2 | 4 |
| F1 | Deterministic threshold calculus for one long/short pair, weighted rule, optimal constants, price table, fixed-cut LOO identities. Can start immediately. | S2 for score interpretations | 2–3 |
| F2 | Polynomial floors. Uniform upper bound on excesses for singles and touching pairs, matching lower construction on disjoint trials. Test the unweighted likelihood case first. | S1, S4, KMT | 5 |
| F3 | Bias approximation, cross term, weighted near-critical selection, exclusion of competing deterministic price sequences. | S2, F1–2 | 4–5 |
| F4 | General widths. Direct empirical estimates retaining sharp exponents and the $e_n$ error. Replace F2 behind the same conclusions. | S4, F2 statement | 5 |
| F5 | Fixed counts, simultaneous bounds over count ranges, both tails, boundary ray, critical ties, outer oracle. Add AIC/BIC and the wider-floor nonlinear penalty only after checking their own hypotheses. | F1–3, separate count estimates | 5 |
| H1 | Regular projection limit and deterministic heterogeneity decomposition, first conditional on the loss law. Test $3x^2$ and the uniform density. | H1Counts, C7 for sample version | 3 |
| H2 | Price and noise lower bounds and Gaussian upper bound giving matching logarithmic orders. | C2–4, H1, Gaussian tails | 4 |

### Design choices that save work

* Reuse [OracleCount.Bins and PartitionOn](../lean/Count/Grid.lean) with a separate lower-width predicate. Add an ordered endpoint representation for compact optimisation and neighbouring bins, with one conversion theorem. A knot predicate alone cannot impose minimum spacing. Use [sampleMass and sampleHeight](../lean/Count/Sample.lean). The old NearFit optimises a different loss. Define a generic comparison predicate indexed by score and feasible family.
* Reuse [H1Density and h1_iff](../lean/H1Counts/Public.lean), [Dens](../lean/H1Counts/Density.lean), and the existing sample law. State convergence on varying sample spaces by integrating absolute deviations against each sample law. Define $C$ through the tilt derivative of the mean optimum. Avoid choosing a Brownian argmin measurably wherever infima and secants suffice.
* For S3 a useful candidate family is ordered cuts obtained by forward recursion $x_i=\max(x_{i-1}+w,q_i)$ with rational $q_i$ below the target cut. Approximations from the left preserve assignments eventually for a finite sample, including observations on cuts. They never exceed target cuts, hence preserve the last width too. Check also $mw=1$. This handles irrational floors that defeat a naive rational grid. Use first acceptable candidate in a countable enumeration. [FreeMeas](../lean/Count/FreeMeas.lean) is a precedent.
* For C2 use [mathlib Subadditive.tendsto_lim](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Analysis/Subadditive.lean) on **expected** integer-horizon minima with value zero at length zero. The sample proof needs that limit and independent fixed-block averaging. Reserve Kingman's theorem for a separate pathwise result. Write the cross term via integration by parts on continuous paths, avoiding stochastic integration at selected endpoints.
* For C3–4 keep a deterministic theorem about a marked path separate from Gaussian probability. A countable dense family of continuous test directions suffices for uniqueness. Use a continuous-velocity rounded tent with a flat top if using PaperLib's shift theorem. Preserve the cone near the peak with the Brownian estimate and verify the outer slope slack explicitly. The piecewise linear tent itself has discontinuous velocity.
* For C6 first use a fixed positive patch and an integer block size. Keep the order $n\to\infty$, block size to infinity, tilt to zero, then patch exhaustion. The tilt bound depends on the patch for $\alpha>1$. Use a continuous version or a countable dense index set for path suprema. Equality of product-coordinate laws alone does not justify arbitrary uncountable path events.
* For F2 try a Gaussian transfer first. On the positive density class the KMT count error divided by $\sqrt{nw}$ is $O_P(\log n/\sqrt{nw})$, negligible even on the logarithmic precision scale for fixed interior $\beta$. Control the bridge term on short intervals separately. Prove the accumulated errors for the selected collections, not just one-bin convergence. In F4, $nw/\log n\to\infty$ alone does not make this normalised KMT bound vanish. The direct covering proof remains necessary unless improved. [Width §1](width-optimal-price.md) gives the exact inequality to target.

## External theorem shopping list

**Already here.** Do not commission a new KMT proof. [PaperKmt](../lean/HaarRisk/PaperKmt.lean) proves exists_classicalKMT and exists_uniformKMT using [the vendored source](../../vendor/kmt/README.md). [UniformKMT.compare](../lean/HaarRisk/KmtCoupling.lean) already handles zeros via [UniformQuantile](../lean/HaarRisk/UniformQuantile.lean). The [CountComparison](../lean/HaarRisk/CountComparison.lean) interface normalises by the Haar scale and retains a second-moment bound. For different scales or stronger tails use the raw UniformKMT conclusion before that specialisation. Check the local [reflection law](../../vendor/kmt/PaperLib/Probability/BrownianMotion/ReflectionHitting/ReflectionLaw.lean) for the running maximum and [multiplicative Chernoff](../../vendor/kmt/PaperLib/Probability/Concentration/MultiplicativeChernoff.lean) for binomial upper and lower **tail upper bounds**.

**First external search results.** The PaperLib links below use the commit already recorded in vendor/kmt. Its modules below are not in the local trimmed subset. Links refer to theorem source, not a claim that importing the file in isolation works.

| Priority | Source and theorem to inspect | Needed adapter or alternative |
|---|---|---|
| 1 | [PaperLib DKW](https://github.com/google-deepmind/formal-papers/blob/34b8ab7b22fb242b9f2c1223dc133ab3a39783ef/PaperLib/Probability/Concentration/DvoretzkyKieferWolfowitz.lean), measureReal_pi_kolmogorovSmirnovDist_gt_le | Arbitrary iid real law, positive finite sample, two-sided tail. Condition on the window count or index set, handle zero separately, and turn CDF bounds into interval moments. If expensive, derive a weaker empirical maximum bound from local KMT plus reflection. |
| 2 | [PaperLib ParabolicDrift](https://github.com/google-deepmind/formal-papers/blob/34b8ab7b22fb242b9f2c1223dc133ab3a39783ef/PaperLib/Probability/BrownianMotion/ParabolicDrift.lean), IsBrownianReal.cameronMartin_null_iff and exists_cameronMartin_density | Continuous velocity, finite horizon, measurable events on rescaled continuous paths. The density theorem also gives a second moment for quantitative tube estimates via Cauchy–Schwarz. Alternative for piecewise linear shifts is Gaussian tilting on finitely many increments. |
| 3 | [PaperLib EuclideanStayBall](https://github.com/google-deepmind/formal-papers/blob/34b8ab7b22fb242b9f2c1223dc133ab3a39783ef/PaperLib/Probability/BrownianMotion/EuclideanStayBall.lean), IsBrownianReal.probReal_stay_Icc_pos | Small ball at zero plus a shift gives the support event. Still prove the sharp maximum cone and simultaneous pinning locally. |
| 4 | [PaperLib MultinomialNegativeAssociation](https://github.com/google-deepmind/formal-papers/blob/34b8ab7b22fb242b9f2c1223dc133ab3a39783ef/PaperLib/Probability/Independence/MultinomialNegativeAssociation.lean), HasLaw.isNegAssociated_multinomialMeasure | F4 needs only pairwise covariance of increasing exceedance indicators. Compare the cost of proving it by conditioning on one count. |
| 5 | [PaperLib BorellConcentration](https://github.com/google-deepmind/formal-papers/blob/34b8ab7b22fb242b9f2c1223dc133ab3a39783ef/PaperLib/Probability/GaussianTail/BorellConcentration.lean), measureReal_iSup_sub_integral_ge_le | For H2 only. Show continuity, Gaussianity and the variance bound on a compact interval-and-direction index. For order bounds alone try reflection plus a range estimate first. |
| Still sought | Binomial **lower** moderate deviation bound when $p$ varies, $np\gg\Lambda$ and the threshold is $\sqrt{(1-\epsilon)\Lambda}$ standard deviations above the mean | Needed for direct F4. No exact ready-made match verified. Use Stirling over a band of width $\asymp\sqrt{np/\Lambda}$ in count units. A single atom can lose too much. Also check variance-sensitive Bernstein for weighted pairs of adjacent counts. |

Two useful backups from a different TauCeti revision are [map_add_equiv_iff](https://github.com/TauCetiProject/TauCeti/blob/f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b/TauCeti/Probability/BrownianMotion/CameronMartin.lean) for general finite-energy shifts and [measure_forall_abs_sub_lt_pos](https://github.com/TauCetiProject/TauCeti/blob/f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b/TauCeti/Probability/BrownianMotion/Support.lean) for full support. Those paths did not resolve at the vendored TauCeti pin. Check the path space, dependency closure and toolchain before considering a backport. Do not mix revisions of the same namespace in the project.

## First milestones and review gates

1. **Make a small working target.** Proposed Lake library Penalised in oracle/lean, namespace OracleCount.Penalised, with PenalisedCheck.lean mirroring [H1CountsCheck](../lean/H1CountsCheck.lean). Preserve the current default target. Prove S1 and the squared-error part of S2, with the simultaneous replacement lemma first. Test an empty parent, exact width saturation and a sample on a cut.
2. **Run two feasibility checks early.** In isolated scratch targets check the DKW-to-window adapter and the shift-to-path-event adapter. Compare import closure with a local proof. Record revisions, licences, toolchain, exact statements and axiom output as in vendor/kmt. Use explicit hypotheses for unfinished interfaces, never global axioms.
3. **First statistical theorem.** S4 + C1 for $\alpha=1$ and bounded deterministic $w\Delta_n$ should give $\sup_n n^{2/3} E\lVert g-f\rVert_2^2<\infty$ for feasible widths and any fixed $H^1$ density. This needs no Brownian limiting constant. Separately check F1 by proving the $1/2$ and $1$ thresholds including the tie interval.
4. **First exact constant.** Work C2–4 and C5–6 against a common definition of the tilted mean minimum. Check a flat density and $3x^2$ before completing C7. Run F2 on a single sloping piece before committing to all of F3–5.
5. **Release checks.** For each target, build it, run the corresponding Check file with #print axioms on every headline theorem, and inspect the full quantifiers with #check @. Require only propext, Classical.choice and Quot.sound. Audit definitions as well, especially total versus average score, physical versus local width, and the zero conventions. Keep any result conditional on an outstanding hypothesis visibly labelled.

Out of scope for this pass are the strict homogeneous gap, numerical certification, the $w=1/n$ endpoint, a unique selection at exact critical price without a finer argument, and an oracle theorem for LOO that refits cuts in every fold.
