# Audit of the statements of the main Lean theorems

Question: does each statement say what [COUNT-LEAN.md](../COUNT-LEAN.md), section 1 of [handoff-parallel.md](../notes/handoff-parallel.md) and [unit-interval-plan.md](../notes/unit-interval-plan.md) claim? The proofs were not read, except where noted. The author of this audit is an AI agent. No human has read it.

**Result.**

* No error like the one with `phi` was found. Every name in every statement below resolves to the intended definition. No hypothesis is contradictory. No limit is a limit of junk values.
* One theorem says less than the documentation: `data_driven_count` (and `data_driven_contents`). The proof has the missing parts. See problem 1.
* The words "exact oracle histograms" and "every exact minimizer" should be changed, because an unrestricted minimizer often does not exist. See problem 2.
* The other problems are small. They concern the wording of the documentation, not the theorems.

**How each point was checked.** "Lean" means a compiled check, in [StatementAudit.lean](../lean/StatementAudit.lean) unless said otherwise. "Read" means that I read the statement with full names and unfolded every project definition down to Mathlib. "Simulated" means a small simulation, which proves nothing. Run the Lean checks with

```sh
lake env lean oracle/lean/StatementAudit.lean
```

It needs the libraries SharpCount, AlmostSure, GridGeneral, GridH1, GridFine, BorelCounts.Renewal and ScoreWeight.Base. It has 33 theorems and three examples, no `sorry`, and only the three standard axioms.

**What was done after the audit.**

| Problem | Status |
|---|---|
| 1 | fixed in Lean. The structure `FittedRule` is now part of `data_driven_contents` and `data_driven_count`: measurable, countably many values, near fit to the cross-validated spline. Integrability is in the statements too. `data_driven_integrable` was removed from StatementAudit.lean, as it is now part of the theorem |
| 2, 3, 5, 6, 7 | wording fixed in the documentation |
| 4 | `binsNeeded_whp` is the strong version. The same kind of event is used in the new library `Threshold` |
| 8, and the short names in H1Counts | fixed. The names are now in the namespaces `H1Counts`, `TailCounts` and `KernelPilot`, and `Near` of BorelCounts in `BorelCounts`. SharpCount and LineRisk can be imported together. `Count.Splitting` and `KernelPilot.Fourier` both still declare `OracleCount.phase` |

The text below is the audit as it was written, before these changes.

## 1. The theorems

Notation: $T=n^{1/3}$. $L(B)=\int_0^1(H_B-f)^2$. $L_*$ is the infimum of $L$ over finite partitions of $[0,1)$. $m(B)$ is the number of bins with at least one observation. $I_p=\int_0^1(f|f'|)^p$. $C$ is `sharpC`, $\kappa$ is `countC`, $p_k=e^{-k}k^{k-1}/k!$. "Near fit to $g$ within $\tau$" means a partition whose distance $\int(H_B-g)^2$ is at most $\tau$ above that of every other partition. In all theorems $f\in H^1[0,1]$ is a density, and zeros, flat pieces and the uniform density are allowed unless said otherwise. "With high probability" always means: for each $\delta>0$ and all large $n$ there is a measurable event of probability at least $1-\delta$ on which the claim holds.

All rows were read. The last column names the additional check in Lean.

### Risk

| Theorem | Statement | Verdict | Remark | Lean check |
|---|---|---|---|---|
| `oracle_tendsto` | $n^{2/3}\,\mathbb EL_*\to C\,I_{2/3}$ | matches | The limit is 0 exactly for the uniform density. | `limit_pos`, `sharpC_range` |
| `oracle_risk` | There is $C_f>0$ such that for all $n\ge1$, $L_*$ is integrable and $n^{2/3}\,\mathbb EL_*\le C_f$ | matches | This makes the mean in `oracle_tendsto` a real mean. | |
| `line_sharp_risk` | For $f\in H^1(\mathbb R)$: $(f\lvert f'\rvert)^{2/3}$ is integrable, the limit is positive, $L_*$ is integrable, $n^{2/3}\,\mathbb EL_*\to C\int_{\mathbb R}(f\lvert f'\rvert)^{2/3}$ | matches | The same constant `sharpC`. Bins are disjoint, cover the data and may leave gaps, where the histogram is 0. | tent density, scratch file |
| `line_any_knots` | One error $R_n\ge0$ with $n^{2/3}\,\mathbb ER_n\to0$ bounds $L(B)-L_*$ for all knot sets with gaps at most $d_n=o(1/T)$ on $[-K_n,K_n]$ and $A/T$ elsewhere, and for all fits within $\tau_n=o(n^{-2/3})$ to a pilot with risk $o(n^{-2/3})$ | matches | The quantifier "all sets, all fits" is inside the probability. | $\mathbb Z/10$ is such a set, and $g=f$ is such a pilot, scratch file |
| `any_knots_sharp` | Knots and fit may depend on the sample: the risk has the limit $C\,I_{2/3}$ | matches | Assumes that the loss is measurable and that a fit exists for every sample. For $\tau_n>0$ it does. | `grid_fine` |
| `any_knots_data` | There is one pilot $g$, the same for all $f$, with one error $R_n$ as above | matches, small gap | Does not say that $g$ is the cross-validated spline. Problem 6. | |
| `few_bins_sharp` | For $\omega_n\to\infty$ one rule on a grid has at most $\omega_nT$ bins for large $n$, measurable and integrable loss, and the sharp risk for every $f$ | matches | All bins are counted, also empty ones. | |
| `binsNeeded_small` | The probability that some partition with at most $\omega_nT$ bins has $L\le L_*+\delta n^{-2/3}$ tends to 1 | matches | Uses outer measure in the weak direction. Problem 4. | `binsNeeded_whp` |
| `optimal_and_sufficient` | For nonuniform $f$ there is $c>0$: with probability tending to 1 the least limiting count is at least $cn^{2/3}$. And `binsNeeded_small` | matches in Lean, wording | The documentation says "every exact minimizer". Problem 2. | `exact_between` |

### Number of bins and contents

| Theorem | Statement | Verdict | Remark | Lean check |
|---|---|---|---|---|
| `sharp_count` | Pilot with $T\lVert g_n-f\rVert_2\to0$ in probability and slope condition (D), $\tau_n=o(n^{-7/3})$: with high probability all near fits have $\lvert m/n^{2/3}-\kappa I_{1/3}\rvert\le\varepsilon$ | matches | One event for all fits. | $g=f$ satisfies the hypotheses |
| `sharp_count_mean` | The same with one integrable error $R_n$, $\mathbb ER_n\to0$, for almost every sample and all near fits. The pilot has risk $o(n^{-2/3})$ | matches | | |
| `oracle_sharp_count`, `oracle_sharp_count_mean` | The case $g=f$ | matches | For $\tau_n=0$ the family of fits is often empty. Problem 2. | `near_fit_exists` |
| `cv_sharp_count`, `cv_sharp_count_mean` | The case of the spline chosen by cross-validation | matches | Any measurable choice among ties. | |
| `exists_kappa`, `countC` | The time near the fit, per unit length and per tube width, in the Gaussian model has a limit $\kappa>0$ as the tube width tends to 0 | matches | `countC` is this limit. | |
| `contents_law` | For nonuniform $f$: with high probability all near fits have $m>0$, a convergent sum, and $\sum_{k\ge1}\lvert D_k/m-p_k\rvert\le\varepsilon$ | matches | | `borel_values`, `shares_ok` |
| `oracle_contents` | The case $g=f$ | matches in Lean, wording | "exact oracle histograms". Problem 2. | |
| `cv_contents` | The case of the cross-validated spline | matches | | |
| `data_driven_contents` | One rule $B_n(X)$, free partitions, sharp risk for every $f$, Borel contents for every nonuniform $f$ | weaker than claimed | Problem 1. | |
| `data_driven_count` | The same, and $m/n^{2/3}\to\kappa I_{1/3}$ in probability and in mean | weaker than claimed | Problem 1. | `data_driven_integrable` |

### Almost surely

| Theorem | Statement | Verdict | Remark | Lean check |
|---|---|---|---|---|
| `oracle_loss_ae` | For one infinite iid sequence, almost surely $n^{2/3}L_*(X_1,\dots,X_n)\to C\,I_{2/3}$ | matches | | `sequence_law` |
| `oracle_count_ae` | Almost surely every sequence of near fits within $\tau_n=o(n^{-7/3})$ has $m/n^{2/3}\to\kappa I_{1/3}$ | matches | The null set does not depend on the fits. It may depend on $(\tau_n)$. | |
| `oracle_contents_ae` | For nonuniform $f$ almost surely every such sequence has $\sum_k\lvert D_k/m-p_k\rvert\to0$ | matches | The statement does not mention that the sums converge. They do. A limit 0 also forces $m>0$ for large $n$. | `shares_ok`, `contents_cubic` |
| `pilot_count_ae`, `pilot_contents_ae` | The same for all sequences $g_n$ that satisfy `PathClose` for a fixed $r_n\ge0$ with $\int r_n\to0$ | matches | The null set depends on $(r_n)$ but not on $(g_n)$. | $g=f$ satisfies `PathClose` |
| `upgrade` | If a count that is additive over blocks and changes by at most 1 per bin is at most $sn^{2/3}$ on all good fits with probability at least $1/2$, then almost surely it is at most $(s+\varepsilon)n^{2/3}$ for large $n$ | matches | A tool. The probability is $1/2$ for each large $n$, which is much weaker than the conclusion. | |

### Grids

$m_G^-$ and $m_G^+$ are the least and the largest number of occupied bins among the exact minimizers with knots in $\{i/G\}$. These minimizers exist.

| Theorem | Statement | Verdict | Remark | Lean check |
|---|---|---|---|---|
| `grid_sharp_risk` | $G_n/T\to\infty$: the best grid histogram has the limit $C\,I_{2/3}$ | matches | | |
| `grid_critical_risk` | $G_n/T\to\lambda>0$: the limit is $\int_0^1c(\lvert f'\rvert,f,1/\lambda)$ | matches | The form with $\varphi$ is not stated in the library. Problem 7. | `placed_limit_words` |
| `grid_critical_count` | If also $f>0$ almost everywhere, $m_G^\pm/T\to\lambda\int_{\{f'\ne0\}}\psi(f'^2/(\lambda^3f))$ in $L^1$ | matches | $\psi$ is a limit superior. The documentation says so. | `grid_extremes`, `grid_means_ok` |
| `placed_critical_risk` | Knots at the $i/G_n$ quantiles of a density $\rho\ge c>0$: the limit is $\int_0^1c(\lvert f'\rvert,f,1/(\lambda\rho))$ | matches | $\rho$ need only be integrable. | `placed_one`, `placed_limit_words` |
| `best_placement` | For nonuniform $f$, $\lambda>0$ and any minimizers $R(t)$ of $t\varphi(r)+r$: there is $\mu>0$ such that $\rho^*=\lambda^{-1}(f'^2/f)^{1/3}R(f/\mu)$ is the unique best placement up to null sets, with finite cost equal to the greatest lower bound over placements bounded below | matches | The minimizers $R(t)$ exist. | `best_placement_two` |
| `sharpC_lt_phi`, `phi_double` | $C<\varphi(r)$ and $\varphi(2r)<\varphi(r)$ for $r>0$ | matches | Uses `GridGeneral.phi`. | `sharpC_range`, `phi_tendsto` |
| `grid_count_order` (GridH1) | $f>0$ on $[0,1]$, nonuniform: for large $n$ and all $T\le G\le n^{3/4}$, $cr\le\mathbb Em_G^-\le\mathbb Em_G^+\le C'r$ with $r=n^{4/15}G^{1/5}$ | matches | Row 10 of the plan has $G\le Cn^{3/4}$. Problem 5. | `grid_means_ok` |
| `grid_lower_mean` | Lower bound for $\mathbb Em_G^-$, every nonuniform $f$ | matches | | $4x^3$ |
| `grid_lower_probability_all` | For each $\delta>0$ there is $c>0$: $\Pr(m_G^-<cr)\le\delta$ | matches | The strong direction for outer measure. | |
| `grid_upper_zero` | Upper bound for $\mathbb Em_G^+$, all $n$, $T\le G\le C_0n^{3/4}$, if every zero is of power type with $0<\alpha<2$ | matches | $2x$ satisfies the condition, $4x^3$ does not. | `two_powerZero`, `cubic_not_powerZero` |
| `grid_count_order_zero` | Both bounds under this condition | matches | | $2x$ |
| `fine_grid_order` | $f=\frac12+x$, large $n$, $T\le G\le n^{8/9}$: $\mathbb Em_G^-$ has the order $n^{4/15}G^{1/5}$ | matches | The least count only, as documented. | `fine_same` |

### Orders of the mean count, and the variance

The statements in this table were read in the source files, not in the unfolded form. Only H1Counts was compiled on this machine. The files of `expected_free_counts`, `expected_grid_counts`, `expected_gridSup_upper` and `nonattainment_positive` were not.

| Theorem | Statement | Verdict | Remark | Lean check |
|---|---|---|---|---|
| `h1_count_order` | Nonuniform $f$: for large $n$ the means of the least and of the largest limiting count lie between $cn^{2/3}$ and $C'n^{2/3}$. The least one is at least $cn^{2/3}$ with probability tending to 1 | matches | Row 1 of the plan. | `exact_between` |
| `expected_free_counts` | The case $f=\frac12+x$ | matches | | |
| `expected_grid_counts` | $f=\frac12+x$, all $G\ge Dn^2$: both means have the order $n^{2/3}$ | matches | | `fine_same` |
| `expected_gridSup_upper` | $f=\frac12+x$: the largest count over all grids is integrable with mean at most $C'n^{2/3}$ | matches | | |
| `nonattainment_positive` | For $n=2$, $f=\frac12+x$: with positive probability there is no unrestricted minimizer | matches | See problem 2. | |
| variance | none | no claim | COUNT-LEAN.md and row 12 of the plan say that the variance is not in Lean. This is right. | |

## 2. Problems

In order of severity. None of them makes a theorem false or empty.

### Problem 1. `data_driven_count` says less than the documentation

*Place.* `oracle/lean/SharpCount/SharpMean.lean`, line 220. Also `data_driven_contents` in `oracle/lean/SharpCount/ContentsRules.lean`, line 92.

*Statement.* There is $B_n(X)$, a free partition for each $n$ and $X$, such that three limits hold for every $f$.

*What is missing.*

1. The statement does not say that $X\mapsto B_n(X)$ is measurable. So "computed from the sample" only means "a function of the sample".
2. It does not say that the loss and the count are integrable. In Lean the integral of a function that is not integrable is 0.
3. It does not say that $B_n$ is fitted to a linear spline chosen by cross-validation. COUNT-LEAN.md (section "Sharp count and contents of the bins", `data_driven_count`) and the handoff page say this.

*How bad is it?* For nonuniform $f$ point 2 is harmless. The limits are positive, so the functions are integrable for large $n$. This is proved (`data_driven_integrable`). For the uniform density the limits are 0, and the statement alone does not exclude junk values. The proof takes $B_n$ from `data_driven_histogram`, which has all three properties. So the documentation describes the proof and not the statement.

*Fix.* Add the clause `(∀ n, CountableRule (B n)) ∧` after the clause on `FreePartition`. The proof changes in three places. I compiled the changed theorem in a scratch file. The changes are:

```lean
  obtain ⟨s, B, hs, hcr, -, hcv, hB, H⟩ := data_driven_histogram   -- was ⟨s, B, hs, -, -, hcv, hB, H⟩
  refine ⟨B', fun n X => ?_, fun n => ?_, fun f h => ⟨?_, ?_, fun ε hε => ?_, fun hne ε hε => ?_⟩⟩
  -- new second goal, after the goal on FreePartition:
  · rcases Nat.lt_or_ge n 1 with hn | hn
    · have e : B' n = fun _ => B₀ := funext fun X => ite_eq_right hn.not_ge
      rw [e]
      exact ⟨(countable_singleton B₀).mono (by rintro _ ⟨X, rfl⟩; rfl),
        fun b => MeasurableSet.const _⟩
    · rw [show B' n = B n from funext (hB' hn)]; exact hcr n
```

`CountableRule` means countably many values, each on a measurable event. It gives a measurable loss and count. For point 3 also add the selector $s$ with its minimum property and `PilotNear (cvSpline n (s n) X) X (B n X) ((n:ℝ)^(-3:ℝ))` for $n\ge1$. I did not compile this second addition.

### Problem 2. Exact minimizers without restriction on the knots often do not exist

*Place.* COUNT-LEAN.md, `optimal_and_sufficient` ("every exact minimizer has at least $cn^{2/3}$ occupied bins") and `oracle_contents` ("exact oracle histograms"). unit-interval-plan.md, section 4 ("exact minimizers have order $T^2$ bins"). handoff-parallel.md, section 1 ("The oracle minimizes", "$m$ is the number of occupied bins").

*What is wrong.* Bins are $[l,r)$. A good knot often lies just to the right of an observation, and then the infimum is not attained. For $n=2$ this has positive probability (`nonattainment_positive`, proved). In a simulation with $f=\frac12+x$ the best partition had such a knot in 56 percent of the samples at $n=30$, in 95 percent at $n=200$, and in all 4 samples at $n=800$. So a sentence about every exact minimizer is mostly a sentence about nothing.

*The Lean statements are fine.* They are about all partitions within $\tau_n$ of the infimum, and such partitions exist for $\tau_n>0$ (`near_fit_exists`). `optimal_and_sufficient` and `h1_count_order` use the counts that occur arbitrarily close to the infimum. An exact minimizer, if there is one, has a count between the least and the largest of these (`exact_between`, proved). On a grid the minimizers exist.

*Fix.* Write "every histogram whose loss is close enough to the infimum" for "every exact minimizer", and "near oracle histograms, within $o(n^{-7/3})$" for "exact oracle histograms". In the handoff page define $L_*$ as an infimum and $m$ as the count of a histogram within $o(n^{-7/3})$ of it.

### Problem 3. `sample_tube` and `deficit` in the documentation

*Place.* COUNT-LEAN.md, section "Sharp count and contents of the bins", the bullets for these two theorems.

* **sample_tube.** The bullet has no conditions. The theorem needs an interval $[c,d]$ with $f\ge l_0>0$, a tube width $a\le a_0$, and a finite set of subintervals fixed in advance. The loss bound is on $[c,d]$. The error is at most $\delta n^{2/3}$ in mean, with $\delta$ fixed before $a_0$. *Fix:* add "on intervals where $f$ is bounded below, up to a small multiple of $n^{2/3}$".
* **deficit.** The theorem gives one direction only: the number of up-crossings is at most $m+\varepsilon n^{2/3}$. The other direction is `occupied_le_ups` in `oracle/lean/SharpCount/SharpCountMain.lean`, line 23. *Fix:* cite both.

### Problem 4. `binsNeeded_small` uses outer measure in the weak direction

*Place.* `oracle/lean/SharpRisk/FewBins.lean`, lines 185 and 233.

No lemma says that $\{X:K_\tau(X)\le\omega_nT\}$ is measurable. For a set that is not measurable, "the measure tends to 1" is about the outer measure and says little about the complement. The proof does use a measurable event inside this set. So the strong version is true. *Fix:* state it with `WHP`. `binsNeeded_whp` in StatementAudit.lean is this version, with a full proof.

The other direct uses of `.real` are fine. In `grid_lower_probability_all` the outer measure is bounded above, which is the strong direction. In `h1_count_order` and the first part of `optimal_and_sufficient` the count is measurable.

### Problem 5. Row 10 of the plan has a constant that Lean does not have

*Place.* unit-interval-plan.md, table, row 10: $T\le G\le Cn^{3/4}$, marked "yes".

`grid_count_order` has $G\le n^{3/4}$. Only the upper bounds have a general constant, as in `grid_upper_zero`. *Fix:* write $G\le n^{3/4}$. COUNT-LEAN.md has the right range.

### Problem 6. The cross-validated spline is not in some statements

*Place.* unit-interval-plan.md, section 4, "The best fit to a cross-validated spline on that grid has it too (`few_bins_sharp`)". `any_knots_data` in `oracle/lean/SharpRisk/KnotPilot.lean`, line 211.

`few_bins_sharp` says that a measurable rule on the grid exists. `any_knots_data` says that a pilot exists, and not that it is measurable. That these come from the cross-validated spline is in the proofs only. *Fix:* cite `grid_pilot_sharp` and `any_knots` together with the risk bound `cvSpline_risk`, or add the definition of the rule to the statements.

### Problem 7. Facts in the handoff page that the library does not state

*Place.* handoff-parallel.md, section 1.

* "$\varphi(r)\to C$" is not a theorem in the library. It follows. Proved here as `phi_tendsto`.
* The limit $\int(f|f'|)^{2/3}\varphi(\lambda\rho/\theta)$ is not in the library in this form. It follows. Proved here as `placed_limit_words`.
* "$W$ a Brownian motion" and the same words for $C$: Lean defines $\varphi$ and $C$ with sums of independent normal variables on a lattice. That this is the constant of the Brownian problem is not proved in Lean. COUNT-LEAN.md says so for $C$. The handoff page has all of this under "Proved in Lean" or directly below it. *Fix:* add one sentence there. *Later:* for $C$ it is now proved, [`sharpC_brownian`](../lean/BrownianC/Main.lean). For $\varphi$ it is not.

### Problem 8. Two theorems with the same full name

`OracleCount.hits` and `OracleCount.hits_deviation` are defined in TailCounts and again in BorelCounts. `OracleCount.measurable_sampleMass` is in Count and in KernelPilot. No statement is wrong because of this. But Lean refuses to import SharpCount and LineRisk in one file, so a theorem on both $[0,1]$ and the line cannot be written at present. *Fix:* put the names in TailCounts and KernelPilot into their own namespaces.

### Smaller remarks

* `spline_pathClose` needs a number of cells $J_n$ that does not depend on the sample. COUNT-LEAN.md does not say this.
* `oracle_count_ae` and the other almost sure theorems do not assume $\tau_n\ge0$. For $\tau_n<0$ there are no near fits, so nothing is lost.
* The partitions cover $[0,1)$. An observation equal to 1 is in no bin. This has probability 0. For samples in $(0,1)$ the masses sum to 1 (`mass_sum`, proved).

## 3. Names

The error with `phi` can occur when a definition `OracleCount.x` and a definition `OracleCount.Y.x` both exist. Inside `namespace OracleCount.Z` the short name `x` then means `OracleCount.x`, also after `open Y`. I listed all short names with two or more definitions in the compiled files, and all definitions that occur in the main statements after unfolding, with full names. The table gives the ones used by a main statement. "Line" marks the theorems on $\mathbb R$.

* `phi` is `GridGeneral.phi` everywhere. The two others are not used.
* `sampleLaw` is `GeneralPilot.sampleLaw` on $[0,1]$ and `OracleCount.sampleLaw` with the law `tailLaw f` on the line. Both are right.
* `ScoreWeight/Defs.lean` now writes `GridGeneral.phi` in full. The error reported yesterday is repaired there.

To avoid the error in the future, rename the definitions `OracleCount.phi`, `OracleCount.Good`, `OracleCount.Near`, `OracleCount.level`, `OracleCount.budget` and `OracleCount.share` in H1Counts, or make them private.

| Short name | Definitions | Used in a main statement |
|---|---|---|
| `IsKnot` | `OracleCount.IsKnot`, `SharpRisk.IsKnot` | `OracleCount.IsKnot`, only in an auxiliary statement on the line |
| `total` | `Tube.Path.total`, `AlmostSure.total` | `AlmostSure.total` |
| `Full` | `GridH1.Full`, `AlmostSure.Full` | `AlmostSure.Full` |
| `phi` | `Tube.phi`, `GridGeneral.phi`, `OracleCount.phi` | `GridGeneral.phi` |
| `regionField` | `OracleCount.regionField`, `AlmostSure.regionField` | `AlmostSure.regionField` |
| `Good` | `GridH1.Walker.Good`, `GridH1.Good`, `WalkData.Good`, `AlmostSure.Good`, `OracleCount.Good` | `AlmostSure.Good` |
| `sampleLaw` | `GeneralPilot.sampleLaw`, `OracleCount.sampleLaw` | `GeneralPilot.sampleLaw`, `OracleCount.sampleLaw` (line) |
| `cand` | `GeneralPilot.cand`, `SharpCount.Mesh.cand` | `GeneralPilot.cand` |

The other short names with two or more definitions occur in no main statement and in no definition below one:

`outside`, `n`, `left`, `Q`, `share`, `Calm`, `edge`, `halfBin`, `clamp`, `Inside`, `Mergeable`, `inside`, `hits`, `mass`, `Down`, `treeSum`, `ind`, `Cells`, `budget`, `G`, `treeCell`, `a`, `cells`, `reward`, `gain`, `edgeSet`, `c`, `bias`, `gp`, `right`, `jumps`, `walk`, `blockBound`, `win`, `v`, `Near`, `nearSet`, `cellErr`, `chordDev`, `u`, `level`, `cellSlope`, `cellLen`, `Fits`, `fine`, `blockErr`, `h`, `Piece`, `timeCells`, `Avoids`.

## 4. Definitions

All were read down to Mathlib. "Lean" marks those with a check in StatementAudit.lean.

| Definition | Meaning | Check |
|---|---|---|
| `H1Density f` | $f$ absolutely continuous on $[0,1]$, $f'^2$ integrable there, $f\ge0$ on $[0,1]$, $\int_0^1f=1$. Values outside $[0,1]$ do not matter | Lean: $1$, $2x$, $4x^3$, $\frac12+x$ |
| `densLaw f`, `iidLaw`, `GeneralPilot.sampleLaw f n` | The law with density $f$ on $(0,1]$, and the product of $n$ copies | Lean |
| `seqLaw f`, `first n` | The law of an infinite iid sequence, and its first $n$ terms | Lean |
| `Bins`, `PartitionOn`, `FreePartition` | Finite sets of pairs $(l,r)$, $0\le l<r\le1$, disjoint, covering $[0,1)$. `PartitionOn S` has all ends in $S$ | Lean, one example |
| `sampleMass`, `sampleHeight`, `histogram` | $\#\{i:l\le X_i<r\}/n$, this divided by $r-l$, and the step function | Lean, one example |
| `histLoss f X B`, `sqDist`, `totalLoss` | $\int_0^1(H_B-f)^2$. `totalLoss` is the formula for $f=\frac12+x$ | Lean: the value $1/36$ of one example |
| `oracleLoss`, `gridLoss`, `knotLoss` | Infima of `histLoss` over free partitions, partitions on $\{i/G\}$, partitions with ends in $S$. The sets are nonempty when used, and 0 is a lower bound | read |
| `PilotNear`, `GridFit`, `KnotFit` | Partitions with distance to $g$ at most $\tau$ above every other allowed partition | Lean, existence |
| `occupied`, `sizeCount` | Number of bins with positive mass, and with exactly $k$ observations | read |
| `borelMass` | $e^{-k}k^{k-1}/k!$ for $k\ge1$, and 0 for $k=0$ | Lean |
| `oracleCounts`, `loCount`, `hiCount` | The counts that occur within every $\tau>0$ of the infimum, their minimum and maximum | Lean |
| `gridMinOf`, `gridMaxOf`, `gridMinCount`, `gridMaxCount` | Least and largest count among grid minimizers. The last two are for $f=\frac12+x$ | Lean: attained, measurable, integrable |
| `binsNeeded` | Least number of bins, empty ones included, with loss at most $L_*+\tau$ | read |
| `modelCost`, `modelRisk` | $a^2\ell^3/12+b(\Delta W)^2/\ell$ for a bin of length $\ell$, and the mean of the least total cost over partitions of $m$ steps of length $\delta$ | Lean for the cost |
| `sharpC` | $\inf_{m,\delta}$ of `modelRisk 1 1 δ m` divided by $m\delta$ | Lean: $0<C<5/6$ |
| `gridC`, `GridGeneral.phi`, `unitOf` | The infimum over $m$ at fixed $\delta$. $\varphi(r)$ is the case $\delta=1/r$. $(a^2/b)^{1/3}$ | Lean: $\varphi(r)\to C$ |
| `tubeDensity`, `countC` | Limit of the time near the fit per unit length and per tube width, and its limit as the width tends to 0 | read |
| `psi` | Limit superior of the probability that a site is a knot | read |
| `Placement`, `placed`, `Alloc`, `placeRisk`, `IsBest`, `bestR` | Densities bounded below, their quantiles $i/G$, densities $\ge0$, the cost with values in $[0,\infty]$, minimizers of $t\varphi(r)+r$ | Lean |
| `FineKnots`, `OnGrid` | $0,1\in S$ and no gap longer than $d$. $x=i/G$ with $i\le G$ | Lean |
| `PowerZero` | The condition at a zero in `grid_upper_zero` | Lean |
| `WHP`, `Mostly` | Claims on measurable events of large probability | Lean |
| `CloseP`, `PilotRisk`, `SlopeClose`, `SlopeBounds`, `PathClose` | The conditions on pilots. `SlopeClose` is not a consequence of `CloseP` | Lean: $g=f$ satisfies the first, third and last |
| `cvScore`, `cand`, `cvSpline`, `top` | Least-squares cross-validation, spline estimates with $1,2,4,\dots$ cells up to $T$ | read |
| `CountableRule` | Countably many values, each on a measurable event | read |
| `IsCount`, `Good`, `Full`, `total`, `ends`, `blockNum` | Additive counts on blocks for `upgrade`, with $\lfloor n^{1/15}\rfloor$ equal blocks | read |
| `LineH1`, `tailLaw`, `LineFit`, `lineLoss`, `lineOracle`, `LineFine`, `LineKnotFit`, `LinePilotRisk`, `lineLimit` | The versions on $\mathbb R$ | Lean in a scratch file for `LineH1`, `LineFine`, `LinePilotRisk` |

**Powers and natural numbers.** All fractional exponents in the statements have type `ℝ`. No quotient like `1/3` is a quotient of natural numbers. Subtraction of natural numbers occurs in `borelMass` ($k-1$ with $k\ge1$) and in the partition of model steps ($j-i$ with $i\le j$). Both are harmless.

**Vacuity.** The density hypotheses hold for $1$, $2x$, $4x^3$ and $\frac12+x$. For $4x^3$ there are, almost surely, near fits within $n^{-3}$ for all $n\ge1$, and their contents tend to the Borel law (`contents_cubic`). `best_placement` applies to $2x$. `grid_count_order_zero` applies to $2x$, and `grid_lower_mean` to $4x^3$.

## 5. Simulations

They are small and prove nothing. The oracle was computed by dynamic programming over a refined set of knots, so its loss is slightly too large. No optimality of the refinement is proved.

* **Contents**, $f=\frac12+x$ and $\frac32-x$, $n=200$: shares 0.337, 0.137, 0.079, 0.054 for 1 to 4 observations. The Borel law has 0.368, 0.135, 0.075, 0.049. This agrees roughly. It does not test the limit.
* **Oracle loss**, $f=\frac12+x$: $n^{2/3}\,\mathbb EL_*$ is about 0.10, 0.15 and 0.20 for $n=30,200,800$, with 4 samples for $n=800$. The limit is about 0.217. **Count**: $m/n^{2/3}$ is about 0.92, 0.70 and 0.74. The limit is about 0.515. The count is still far from its limit at these sizes, so the simulation does not confirm it and does not contradict it.
* **Critical grids**, $f=\frac12+x$, exact minimizers. For $\lambda=1$ and $n=27000$: risk $0.538\pm0.006$ and limit 0.548, count $m/T=0.696$ and limit 0.703. For $\lambda=3$ the limit of the risk is $0.375\pm0.002$. Simulated: $0.349\pm0.005$ and, in a second run, $0.368\pm0.006$ at $n=27000$, then $0.372\pm0.005$, $0.372\pm0.003$ and $0.377\pm0.004$ at $n=60^3,120^3,240^3$. The count at $\lambda=3$ is 1.053, with limit 1.040. This supports `grid_critical_risk` and `grid_critical_count`, with the formulas of the statements.

## 6. What was not checked

* The proofs. I read parts of the proofs of `data_driven_count`, `few_bins_sharp` and `binsNeeded_small` only.
* Whether `countC` is the constant of the Brownian problem on paper. For `sharpC` this is now [proved in Lean](../lean/BrownianC/Main.lean).
* The theorems in COUNT-LEAN.md outside the list above were read less carefully. This concerns the Poisson and tube lemmas, the older kernel pilots, and the orders of the count on the line. The tables of the ScoreWeight package were not audited, apart from `phi`.
* The files BorelLaw and TotalVariation, the library KernelPilot and the last files of Count were not compiled on this machine. So I rely on earlier builds for their proofs.
* The scratch checks for the line (the tent density $\max(0,1-|x|)$ satisfies `LineH1`, and `line_sharp_risk` applies to it) are not in StatementAudit.lean, because of problem 8.
* No numerical check was made for `upgrade`, `best_placement`, the pilots, the orders on fine grids, and the line.
