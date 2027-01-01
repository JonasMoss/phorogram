module

public import TameRisk.Interface
public import SquareRisk.Best

/-! # Tame densities: the assembly

`limit_of_pieces`: a square integrable density with finitely many pieces has the two limits, finite or infinite, if
the three other parts of the proof hold. `tameLimit_of`: so has each definable density. -/

open MeasureTheory Set Filter FirstOrder
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk SquareRisk

namespace Shape
variable {f : ℝ → ℝ}

/-! ### The derivative -/

/-- A density with pieces has a derivative almost everywhere. -/
theorem ae_diff (h : Pieces f) : ∀ᵐ x ∂unitVol, DifferentiableAt ℝ f x := by
  obtain ⟨E, hE⟩ := h
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (E : Set ℝ) := E.finite_toSet.countable.ae_notMem _
  filter_upwards [ae_Ioo, ae_restrict_of_ae h1] with x hx hxE
  obtain ⟨a, b, h2, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((isOpen_Ioo.sdiff E.finite_toSet.isClosed).mem_nhds ⟨hx, hxE⟩)
  have hab := h2.1.trans h2.2
  have h4 : Ioo a b ⊆ Ioo 0 1 := h3.trans sdiff_subset
  rw [Ioo_subset_Ioo_iff hab] at h4
  exact ((hE a b h4.1 hab h4.2 (disjoint_sdiff_left.mono_left h3)).1 x h2).differentiableAt
    (isOpen_Ioo.mem_nhds h2)

/-- The mean square slope is the derivative, so the two rates agree. -/
theorem rate_ae (h : QDens f) (hd : ∀ᵐ x ∂unitVol, DifferentiableAt ℝ f x) : roughRate f =ᵐ[unitVol] rate f := by
  filter_upwards [ae_Ioo, hd] with x hx hd
  have h1 := (Lower.cut_slopeAt hx _).2 (slopeAt_of_hasDerivAt hd.hasDerivAt)
  have h2 := Facts.slope_eq h1 (Facts.nice_cut h).one
  rw [Lower.cut_slope hx] at h2
  rw [roughRate, rate, h2]

theorem int_rate (h : QDens f) (hd : ∀ᵐ x ∂unitVol, DifferentiableAt ℝ f x) :
    ∫ x in (0:ℝ)..1, roughRate f x = J f := by
  rw [J, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact integral_congr_ae (rate_ae h hd)

/-! ### The best bins before the data lose at least as much -/

theorem prob (h : L2Dens f) : IsProbabilityMeasure (densLaw f) where
  measure_univ := by
    have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
    have h1 := h.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [densLaw, withDensity_apply _ .univ, Measure.restrict_univ, ← unitVol,
      ← ofReal_integral_eq_lintegral_ofReal (h.two.integrable one_le_two) (ae_of_all _ h.nonneg)]
    exact h1 ▸ ENNReal.ofReal_one

/-- The histogram on fixed bins is bounded, for all samples at once. -/
theorem hist_le {n : ℕ} (X : Fin n → ℝ) (B : Bins) (x : ℝ) :
    |histogram X B x| ≤ ∑ e ∈ B, 1/|e.2 - e.1| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have hs : |sampleMass X e.1 e.2| ≤ 1 := by
    rw [sampleMass_card, abs_of_nonneg (by positivity)]
    refine div_le_one_of_le₀ ?_ n.cast_nonneg
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [indicator_apply]
  split_ifs
  · rw [sampleHeight, abs_div]; gcongr
  · rw [abs_zero]; positivity

/-- The loss of fixed bins is integrable. -/
theorem loss_int (h : L2Dens f) (n : ℕ) (B : Bins) :
    Integrable (fun X => histLoss f X B) (GeneralPilot.sampleLaw f n) := by
  have := prob h
  have : IsProbabilityMeasure (GeneralPilot.sampleLaw f n) := by
    change IsProbabilityMeasure (iidLaw (densLaw f) n); infer_instance
  have : IsProbabilityMeasure unitVol := ⟨by simp [unitVol]⟩
  set K := ∑ e ∈ B, 1/|e.2 - e.1|
  refine .of_bound (measurable_histLoss_memLp h.two B).aestronglyMeasurable
    (∫ x, (2*K^2 + 2*f x^2) ∂unitVol) (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (histLoss_nonneg f X B), histLoss_eq_sqDist, sqDist_eq]
  refine integral_mono ((histogram_memLp X B).sub h.two).integrable_sq
    ((integrable_const _).add (h.two.integrable_sq.const_mul 2)) fun x => ?_
  have h1 : histogram X B x ^ 2 ≤ K^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hist_le X B x) 2
  change (histogram X B x - f x)^2 ≤ 2*K^2 + 2*f x^2
  nlinarith [sq_nonneg (histogram X B x + f x)]

/-- **The least loss of bins fixed before the data is at least the mean of the least loss.** -/
theorem oracle_le_fixed (h : L2Dens f) (n : ℕ) :
    ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n ≤ fixedLoss f n := by
  have : Nonempty {B : Bins // FreePartition B} := ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  refine le_ciInf fun B => integral_mono_of_nonneg (ae_of_all _ fun X => oracleLoss_nonneg f X)
    (loss_int h n B.val) (ae_of_all _ fun X => oracleLoss_le f X B.prop)

end Shape

/-! ### The assembly -/

/-- Both limits of `TameLimit`, for one density f. -/
def Limits (f : ℝ → ℝ) : Prop :=
  (Integrable (rate f) unitVol →
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 (sharpC * J f)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedLoss f n) atTop (𝓝 (fixedC * J f))) ∧
  (¬ Integrable (rate f) unitVol →
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedLoss f n) atTop atTop)

/-- **The limits for a square integrable density with finitely many pieces.** -/
theorem limits_of_pieces (hC : PiecesCheap) (hI : LowerInfinite) (hF : SquareFixed) {f : ℝ → ℝ}
    (h : L2Dens f) (hP : Pieces f) : Limits f := by
  have hd := Shape.ae_diff hP
  refine ⟨fun hJ => ?_, fun hJ => ?_⟩
  · obtain ⟨hq, hA⟩ := hC f h hP hJ
    rw [← Shape.int_rate hq hd]
    exact ⟨squareBest hq hA, hF f hq hA⟩
  · have h1 := hI f h hd hJ
    exact ⟨h1, tendsto_atTop_mono (fun n =>
      mul_le_mul_of_nonneg_left (Shape.oracle_le_fixed h n) (by positivity)) h1⟩

/-- **The assembly.** The four parts give the limits for all definable densities. -/
theorem tameLimit_of.{u, v} (hT : TamePieces.{u, v}) (hC : PiecesCheap) (hI : LowerInfinite)
    (hF : SquareFixed) : TameLimit.{u, v} := by
  intro L _ hL f hf h0 h2 h1
  obtain ⟨hm, hP, -⟩ := hT L hL f hf
  exact limits_of_pieces hC hI hF ⟨hm, h0, h2, h1⟩ hP

end OracleCount.TameRisk
