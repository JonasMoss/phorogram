/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Modified: excerpt of google-deepmind/formal-papers, PaperLib/Statistics/Nonparametric/EmpiricalCdf.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section EmpiricalCdfDefs

variable {κ κ' : Type*} [Fintype κ] [Nonempty κ] [Fintype κ'] [Nonempty κ']

/-- The empirical cumulative distribution function $\hat{F}_x$ of a nonempty finite sample
$x : \kappa \to \mathbb{R}$, packaged as a `StieltjesFunction ℝ` via the cumulative distribution
function of `TauCeti.Probability.empiricalMeasureOfFintype x`. -/
def empiricalCdfOfFintype (x : κ → ℝ) : StieltjesFunction ℝ :=
  cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)

/-- Unfolding identity expressing `empiricalCdfOfFintype x` as the cumulative distribution function
of the empirical probability measure of `x`. -/
lemma empiricalCdfOfFintype_def (x : κ → ℝ) :
    empiricalCdfOfFintype x = cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) :=
  rfl

/-- Pointwise evaluation of `empiricalCdfOfFintype x` at threshold $t \in \mathbb{R}$ as the
normalized indicator sum $|\kappa|^{-1} \sum_{i \in \kappa} \mathbf{1}_{(-\infty, t]}(x_i)$. -/
@[simp, grind =]
lemma empiricalCdfOfFintype_apply (x : κ → ℝ) (t : ℝ) :
    empiricalCdfOfFintype x t =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) := by
  rw [empiricalCdfOfFintype_def, cdf_eq_real, Measure.real,
    TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iic,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i ≤ t <;> simp [hi]
  · intro i _
    by_cases hi : x i ≤ t <;> simp [hi]

/-- For every fixed threshold $t \in \mathbb{R}$, evaluating `empiricalCdfOfFintype x t` defines a
Borel measurable map $(\kappa \to \mathbb{R}) \to \mathbb{R}$. -/
theorem measurable_empiricalCdfOfFintype_apply (t : ℝ) :
    Measurable (fun x : κ → ℝ ↦ empiricalCdfOfFintype x t) := by
  simp_rw [empiricalCdfOfFintype_apply]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i))

end EmpiricalCdfDefs

section KolmogorovSmirnovDist

/-- The Kolmogorov–Smirnov uniform distance between `ProbabilityTheory.cdf μ` and
`ProbabilityTheory.cdf ν` on `ℝ`, agreeing with $\sup_{t \in \mathbb{R}} |\mu((-\infty, t]) -
\nu((-\infty, t])|$ on Borel probability measures and totalized to all `Measure ℝ` via
`ProbabilityTheory.cdf`. -/
def kolmogorovSmirnovDist (μ ν : Measure ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦ |cdf μ t - cdf ν t|)

private lemma abs_cdf_sub_le_one (μ ν : Measure ℝ) (t : ℝ) : |cdf μ t - cdf ν t| ≤ 1 :=
  abs_sub_le_iff.mpr
    ⟨by linarith [cdf_le_one μ t, cdf_nonneg ν t],
     by linarith [cdf_le_one ν t, cdf_nonneg μ t]⟩

private lemma bddAbove_range_abs_cdf_sub (μ ν : Measure ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ |cdf μ t - cdf ν t|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact abs_cdf_sub_le_one μ ν t

/-- At every threshold $t \in \mathbb{R}$, `|cdf μ t - cdf ν t|` is bounded above by
`kolmogorovSmirnovDist μ ν`. -/
theorem abs_cdf_sub_le_kolmogorovSmirnovDist (μ ν : Measure ℝ) (t : ℝ) :
    |cdf μ t - cdf ν t| ≤ kolmogorovSmirnovDist μ ν :=
  le_csSup (bddAbove_range_abs_cdf_sub μ ν) ⟨t, rfl⟩

/-- Least-upper-bound characterization: `kolmogorovSmirnovDist μ ν ≤ c` holds if and only if
`|cdf μ t - cdf ν t| ≤ c` for every $t \in \mathbb{R}$. -/
theorem kolmogorovSmirnovDist_le_iff {μ ν : Measure ℝ} {c : ℝ} :
    kolmogorovSmirnovDist μ ν ≤ c ↔ ∀ t : ℝ, |cdf μ t - cdf ν t| ≤ c := by
  constructor
  · intro h t
    exact (abs_cdf_sub_le_kolmogorovSmirnovDist μ ν t).trans h
  · intro h
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact h t

/-- `kolmogorovSmirnovDist μ ν` is nonnegative for all measures $\mu, \nu$ on $\mathbb{R}$
(inheriting $[0, 1]$ bounds from `ProbabilityTheory.cdf`). -/
theorem kolmogorovSmirnovDist_nonneg (μ ν : Measure ℝ) :
    0 ≤ kolmogorovSmirnovDist μ ν :=
  (abs_nonneg _).trans (abs_cdf_sub_le_kolmogorovSmirnovDist μ ν 0)

/-- `kolmogorovSmirnovDist μ ν ≤ 1` for all measures $\mu, \nu$ on $\mathbb{R}$, since
`ProbabilityTheory.cdf` takes values in $[0, 1]$ on all `Measure ℝ` (agreeing with
$\mu((-\infty, \cdot])$ on Borel probability measures). -/
theorem kolmogorovSmirnovDist_le_one (μ ν : Measure ℝ) :
    kolmogorovSmirnovDist μ ν ≤ 1 :=
  kolmogorovSmirnovDist_le_iff.mpr (abs_cdf_sub_le_one μ ν)

/-- Countable rational supremum representation: by right-continuity of `ProbabilityTheory.cdf` and
density of $\mathbb{Q}$ in $\mathbb{R}$, `kolmogorovSmirnovDist μ ν` equals
`sSup (Set.range fun q : ℚ ↦ |cdf μ q - cdf ν q|)`. -/
theorem kolmogorovSmirnovDist_eq_sSup_rat (μ ν : Measure ℝ) :
    kolmogorovSmirnovDist μ ν = sSup (Set.range fun q : ℚ ↦ |cdf μ q - cdf ν q|) := by
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ |cdf μ q - cdf ν q|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact abs_cdf_sub_le_one μ ν q
  apply le_antisymm
  · rw [kolmogorovSmirnovDist_le_iff]
    intro t
    obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
          (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le))
        (Eventually.of_forall fun k ↦ (hq1 k).le)
    have hμ_lim : Tendsto (fun k ↦ cdf μ (q k)) atTop (𝓝 (cdf μ t)) :=
      ((cdf μ).right_continuous t).tendsto.comp hq_lim
    have hν_lim : Tendsto (fun k ↦ cdf ν (q k)) atTop (𝓝 (cdf ν t)) :=
      ((cdf ν).right_continuous t).tendsto.comp hq_lim
    exact le_of_tendsto (hμ_lim.sub hν_lim).abs
      (Eventually.of_forall fun k ↦ le_csSup hbddQ ⟨q k, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact abs_cdf_sub_le_kolmogorovSmirnovDist μ ν q

/-- For any nonempty finite index set $\kappa$ and target Borel measure $\nu$ on $\mathbb{R}$, the
empirical Kolmogorov–Smirnov functional $x \mapsto D_{\mathrm{KS}}(\hat{P}_x, \nu)$ is Borel
measurable on $\mathbb{R}^\kappa$. -/
theorem measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype
    {κ : Type*} [Fintype κ] [Nonempty κ] (ν : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ν) := by
  simp_rw [kolmogorovSmirnovDist_eq_sSup_rat, sSup_range]
  refine Measurable.iSup fun q : ℚ ↦ ?_
  exact continuous_abs.measurable.comp
    ((measurable_empiricalCdfOfFintype_apply (q : ℝ)).sub measurable_const)

end KolmogorovSmirnovDist

end ProbabilityTheory
