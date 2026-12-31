module

public import EdgePlaces.Power
import Budget.LimitDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # A budget as a sharing problem, for any price curve

Let P(s) be the least cost per natural length when each charged item costs s. `conj P r` is the
supremum over s ≥ 0 of P(s) - r s, the cost per natural length with r items. `curveLoss` is
∫ θ f ψ(r) for a curve ψ, and `leastLoss` its least value over r = ν ρ/θ with ρ ≥ 0, ∫ ρ = 1.

`leastLoss_conj`: if P is concave and does not decrease, and the slope of t ↦ ∫ θ f P(t/f) at t is ν,
then the least value for ψ = `conj P` is ∫ θ f P(t/f) - ν t. It is attained at r = P'(t/f). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot GridGeneral ScoreWeight
variable {f r P ρ : ℝ → ℝ} {ψ : ℝ → ℝ≥0∞} {ν t : ℝ}

/-- sup_{s ≥ 0} (P(s) - r s), in [0,∞]. -/
def conj (P : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ := ⨆ s : {s : ℝ // 0 ≤ s}, ENNReal.ofReal (P s - r * s)

/-- ∫ θ f ψ(r). -/
def curveLoss (f : ℝ → ℝ) (ψ : ℝ → ℝ≥0∞) (r : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (theta f x * f x) * ψ (r x) ∂unitVol

/-- The infimum of ∫ θ f ψ(ν ρ/θ) over ρ ≥ 0 with ∫ ρ = 1. -/
def leastLoss (f : ℝ → ℝ) (ψ : ℝ → ℝ≥0∞) (ν : ℝ) : ℝ≥0∞ :=
  ⨅ ρ : {ρ : ℝ → ℝ // Alloc ρ}, curveLoss f ψ fun x => ν * ρ.1 x / theta f x

/-- A way to share ν n^{1/3} items: r ≥ 0 of them per natural length with ∫ θ r ≤ ν. -/
structure Share (f : ℝ → ℝ) (ν : ℝ) (r : ℝ → ℝ) : Prop where
  nonneg : ∀ᵐ x ∂unitVol, 0 ≤ r x
  int : Integrable (fun x => theta f x * r x) unitVol
  mass : ∫ x, theta f x * r x ∂unitVol ≤ ν

open scoped Classical in
/-- The number r = P'(t/f) per natural length at the price t. -/
def slopeAt (P f : ℝ → ℝ) (t x : ℝ) : ℝ := if f x = 0 then 0 else deriv P (t / f x)

/-- **No sharing beats the dual value**, at any price t. -/
theorem conj_lower (h : H1Density f) (ht : 0 ≤ t) (hr : Share f ν r)
    (hi : Integrable (fun x => theta f x * f x * P (t / f x)) unitVol) :
    ENNReal.ofReal (∫ x, theta f x * f x * P (t / f x) ∂unitVol - ν * t) ≤
      curveLoss f (conj P) r := by
  have hi' : Integrable (fun x => theta f x * f x * P (t / f x) - t * (theta f x * r x)) unitVol :=
    hi.sub (hr.int.const_mul t)
  have h1 : ∫ x, theta f x * f x * P (t / f x) ∂unitVol - ν * t ≤
      ∫ x, (theta f x * f x * P (t / f x) - t * (theta f x * r x)) ∂unitVol := by
    rw [integral_sub hi (hr.int.const_mul t), integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hr.mass ht]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_trans (ENNReal.ofReal_le_of_le_toReal (b :=
    ∫⁻ x, ENNReal.ofReal (theta f x * f x * P (t / f x) - t * (theta f x * r x)) ∂unitVol) ?_) ?_)
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi']
    exact sub_le_self _ ENNReal.toReal_nonneg
  refine lintegral_mono_ae ?_
  filter_upwards [theta_nonneg h, h1_ae h] with x h2 h3
  rcases h3.1.eq_or_lt with h4 | h4
  · simp [theta_zero h4.symm]
  have e : theta f x * f x * P (t / f x) - t * (theta f x * r x) =
      theta f x * f x * (P (t / f x) - r x * (t / f x)) := by field_simp
  rw [e, ENNReal.ofReal_mul (mul_nonneg h2 h4.le)]
  gcongr
  exact le_iSup (fun s : {s : ℝ // 0 ≤ s} => ENNReal.ofReal (P s - r x * s))
    ⟨t / f x, div_nonneg ht h4.le⟩

/-- The tangent of a concave function lies above it. -/
theorem concave_tangent (hP : ConcaveOn ℝ (Ici 0) P) {s v : ℝ} (hs : 0 < s) (hv : 0 ≤ v)
    (hd : DifferentiableAt ℝ P s) : P v ≤ P s + deriv P s * (v - s) := by
  have hc : ConvexOn ℝ (Ici 0) (-P) := hP.neg
  have h1 : HasDerivAt (-P) (-deriv P s) s := hd.hasDerivAt.neg
  rcases lt_trichotomy v s with h2 | rfl | h2
  · have h3 := hc.slope_le_of_hasDerivAt (mem_Ici.2 hv) (mem_Ici.2 hs.le) h2 h1
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h2)] at h3
    simp only [Pi.neg_apply] at h3
    linarith
  · simp
  · have h3 := hc.le_slope_of_hasDerivAt (mem_Ici.2 hs.le) (mem_Ici.2 hv) h2 h1
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h2)] at h3
    simp only [Pi.neg_apply] at h3
    linarith

/-- Where P has a derivative, the supremum is attained there. -/
theorem conj_deriv (hP : ConcaveOn ℝ (Ici 0) P) {s : ℝ} (hs : 0 < s) (hd : DifferentiableAt ℝ P s) :
    conj P (deriv P s) = ENNReal.ofReal (P s - deriv P s * s) :=
  le_antisymm (iSup_le fun ⟨v, hv⟩ => ENNReal.ofReal_le_ofReal (by
    linarith [concave_tangent hP hs hv hd]))
    (le_iSup (fun v : {v : ℝ // 0 ≤ v} => ENNReal.ofReal (P v - deriv P s * v)) ⟨s, hs.le⟩)

theorem conj_anti {r r' : ℝ} (h : r ≤ r') : conj P r' ≤ conj P r :=
  iSup_mono fun s => ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_right h s.2])

/-- P has a derivative at t/f(x) for almost every x with θ ≠ 0. -/
theorem slope_smooth (h : H1Density f) (hP : ConcaveOn ℝ (Ici 0) P) (ht : 0 < t) :
    ∀ᵐ x ∂unitVol, theta f x = 0 ∨ 0 < f x ∧ DifferentiableAt ℝ P (t / f x) := by
  let S : Set ℝ := {x ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ P x}
  have hS : ((fun s => t/s) '' S).Countable := (Budget.concave_corners hP).image _
  filter_upwards [level_slope h.dens hS, GridGeneral.ext_ae f, h1_ae h] with x h1 h2 h3
  rw [h2.1, h2.2] at h1
  rcases h3.1.eq_or_lt with h4 | h4
  · exact .inl (theta_zero h4.symm)
  by_cases h5 : DifferentiableAt ℝ P (t / f x)
  · exact .inr ⟨h4, h5⟩
  · left
    rw [theta, h1 ⟨t / f x, ⟨div_pos ht h4, h5⟩, by field_simp⟩]
    norm_num

/-- **The sharing r = P'(t/f) attains the dual value** if it uses the whole budget. -/
theorem conj_attains (h : H1Density f) (hP : ConcaveOn ℝ (Ici 0) P) (hm : MonotoneOn P (Ici 0))
    (h0 : 0 ≤ P 0) (hν : 0 < ν) (ht : 0 < t)
    (hi : Integrable (fun x => theta f x * f x * P (t / f x)) unitVol)
    (hmass : ∫ x, theta f x * slopeAt P f t x ∂unitVol = ν) :
    Share f ν (slopeAt P f t) ∧ curveLoss f (conj P) (slopeAt P f t) =
      ENNReal.ofReal (∫ x, theta f x * f x * P (t / f x) ∂unitVol - ν * t) := by
  have hint : Integrable (fun x => theta f x * slopeAt P f t x) unitVol := by
    by_contra h1
    rw [integral_undef h1] at hmass; exact hν.ne hmass
  have hr0 : ∀ᵐ x ∂unitVol, 0 ≤ slopeAt P f t x := by
    filter_upwards [h1_ae h] with x h1
    unfold slopeAt
    split_ifs with h2
    · exact le_rfl
    · have h3 := div_pos ht (h1.1.lt_of_ne' h2)
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds h3)]
      exact hm.derivWithin_nonneg
  refine ⟨⟨hr0, hint, hmass.le⟩, ?_⟩
  have key : ∀ᵐ x ∂unitVol, 0 ≤ theta f x * f x * P (t / f x) - t * (theta f x * slopeAt P f t x) ∧
      ENNReal.ofReal (theta f x * f x) * conj P (slopeAt P f t x) =
        ENNReal.ofReal (theta f x * f x * P (t / f x) - t * (theta f x * slopeAt P f t x)) := by
    filter_upwards [slope_smooth h hP ht, theta_nonneg h] with x h1 h2
    rcases h1 with h1 | ⟨h1, h3⟩
    · simp [h1]
    have hs := div_pos ht h1
    have e : theta f x * f x * P (t / f x) - t * (theta f x * slopeAt P f t x) =
        theta f x * f x * (P (t / f x) - deriv P (t / f x) * (t / f x)) := by
      simp only [slopeAt, h1.ne', ite_false]; field_simp
    have h4 : 0 ≤ P (t / f x) - deriv P (t / f x) * (t / f x) := by
      linarith [concave_tangent hP hs le_rfl h3]
    have h5 : 0 ≤ theta f x * f x := mul_nonneg h2 h1.le
    rw [e]
    refine ⟨mul_nonneg h5 h4, ?_⟩
    rw [ENNReal.ofReal_mul h5, ← conj_deriv hP hs h3, slopeAt, ite_eq_right h1.ne']
  have hi' : Integrable (fun x => theta f x * f x * P (t / f x) -
      t * (theta f x * slopeAt P f t x)) unitVol := hi.sub (hint.const_mul t)
  rw [curveLoss, lintegral_congr_ae (key.mono fun x hx => hx.2),
    ← ofReal_integral_eq_lintegral_ofReal hi' (key.mono fun x hx => hx.1),
    integral_sub hi (hint.const_mul t), integral_const_mul, hmass, mul_comm t]

/-- **The least loss over all densities ρ is the dual value.** -/
theorem leastLoss_conj (h : H1Density f) (hP : ConcaveOn ℝ (Ici 0) P) (hm : MonotoneOn P (Ici 0))
    (h0 : 0 ≤ P 0) (hν : 0 < ν) (ht : 0 < t)
    (hi : Integrable (fun x => theta f x * f x * P (t / f x)) unitVol)
    (hmass : ∫ x, theta f x * slopeAt P f t x ∂unitVol = ν) :
    leastLoss f (conj P) ν =
      ENNReal.ofReal (∫ x, theta f x * f x * P (t / f x) ∂unitVol - ν * t) := by
  obtain ⟨h1, h2⟩ := conj_attains h hP hm h0 hν ht hi hmass
  refine le_antisymm ?_ (le_iInf fun ⟨ρ, hρ⟩ => conj_lower h ht.le ?_ hi)
  · have hA : Alloc fun x => theta f x * slopeAt P f t x / ν :=
      ⟨h1.int.div_const ν, by
        filter_upwards [theta_nonneg h, h1.nonneg] with x h3 h4
        exact div_nonneg (mul_nonneg h3 h4) hν.le, by rw [integral_div, hmass, div_self hν.ne']⟩
    rw [← h2]
    refine (iInf_le _ ⟨_, hA⟩).trans_eq (lintegral_congr fun x => ?_)
    rcases eq_or_ne (theta f x) 0 with h3 | h3
    · simp [h3]
    · dsimp only
      congr 2; field_simp
  · have h3 : ∀ᵐ x ∂unitVol, 0 ≤ ν * ρ x := hρ.nonneg.mono fun x hx => mul_nonneg hν.le hx
    have h4 : ∀ᵐ x ∂unitVol, 0 ≤ theta f x * (ν * ρ x / theta f x) ∧
        theta f x * (ν * ρ x / theta f x) ≤ ν * ρ x := by
      filter_upwards [h3] with x h5
      rcases eq_or_ne (theta f x) 0 with h6 | h6
      · simpa [h6] using h5
      · rw [mul_div_cancel₀ _ h6]; exact ⟨h5, le_rfl⟩
    have h5 : Integrable (fun x => theta f x * (ν * ρ x / theta f x)) unitVol := by
      refine (hρ.int.const_mul ν).mono' ((theta_meas h).mul
        ((hρ.int.aestronglyMeasurable.aemeasurable.const_mul ν).div
          (theta_meas h))).aestronglyMeasurable (h4.mono fun x hx => ?_)
      rw [Real.norm_of_nonneg hx.1]; exact hx.2
    refine ⟨?_, h5, (integral_mono_ae h5 (hρ.int.const_mul ν) (h4.mono fun x hx => hx.2)).trans_eq
      (by rw [integral_const_mul, hρ.mass, mul_one])⟩
    filter_upwards [theta_nonneg h, h3] with x h6 h7 using div_nonneg h7 h6

end OracleCount.EdgePlaces
