module

public import LineCount.UnitLaw
import Mathlib.Tactic

/-! # Knots near the ends of [0,1], and the excess of near fits

A partition with small loss has a knot close to an end point at which the density is not constant.
`excess_of_near` is the part of `SharpCount.near_excess` that concerns one sample. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {d ρ l r : ℝ}

/-- The distance of a function that is not constant on [l,r] to the constants is positive. -/
theorem nonconst_pos (hf : Continuous f) (hlr : l < r)
    (hne : ∃ x ∈ Icc l r, ∃ y ∈ Icc l r, f x ≠ f y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ c : ℝ, ρ ≤ ∫ x in l..r, (c - f x)^2 := by
  refine ⟨bias f l r, ?_, fun c => bias_le hf hlr.le c⟩
  refine (bias_nonneg hlr.le).lt_of_ne fun h0 => ?_
  set m := (prim f r - prim f l)/(r-l)
  have hc : Continuous fun x => (f x - m)^2 := by fun_prop
  have h1 : ∀ x ∈ Icc l r, f x = m := by
    by_contra! h2
    obtain ⟨x, hx, hxm⟩ := h2
    refine (intervalIntegral.integral_pos hlr hc.continuousOn (fun _ _ => sq_nonneg _)
      ⟨x, hx, ?_⟩).ne' h0.symm
    have := sub_ne_zero.mpr hxm
    positivity
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  exact hxy ((h1 x hx).trans (h1 y hy).symm)

/-- If the first bin is long then the loss is large. -/
theorem first_knot (h : H1Density f) (hB : FreePartition B) (hd : 0 < d) (hd1 : d ≤ 1)
    (hρ : ∀ c : ℝ, ρ ≤ ∫ x in (0:ℝ)..d, (c - ext f x)^2) (hL : histLoss f X B < ρ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ d ∧ OracleCount.IsKnot B a := by
  obtain ⟨e, he, h0⟩ := hB.covers 0 ⟨le_rfl, zero_lt_one⟩
  have hp := hB.proper e he
  have he1 : e.1 = 0 := le_antisymm h0.1 hp.1
  refine ⟨e.2, h0.2, ?_, (bin_knots hB he).2.1⟩
  by_contra! hlt
  have h1 := loss_interval h X hB le_rfl hd.le hd1
  have h2 : (∫ x in (0:ℝ)..d, (histogram X B x - f x)^2) =
      ∫ x in (0:ℝ)..d, (sampleHeight X e.1 e.2 - ext f x)^2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hd.le] at hx
    rw [hB.histogram_eq X he ⟨he1.trans_le hx.1, hx.2.trans_lt hlt⟩, ext_eq ⟨hx.1, hx.2.trans hd1⟩]
  linarith [hρ (sampleHeight X e.1 e.2)]

/-- If the last bin is long then the loss is large. -/
theorem last_knot (h : H1Density f) (hB : FreePartition B) (hd : 0 < d) (hd1 : d ≤ 1)
    (hρ : ∀ c : ℝ, ρ ≤ ∫ x in (1-d)..1, (c - ext f x)^2) (hL : histLoss f X B < ρ) :
    ∃ a : ℝ, 1-d ≤ a ∧ a < 1 ∧ OracleCount.IsKnot B a := by
  obtain ⟨e, he, h0⟩ := hB.covers (1-d) ⟨by linarith, by linarith⟩
  have hp := hB.proper e he
  rcases hp.2.2.lt_or_eq with h1 | h1
  · exact ⟨e.2, h0.2.le, h1, (bin_knots hB he).2.1⟩
  refine ⟨e.1, ?_, by linarith [hp.2.1], (bin_knots hB he).1⟩
  by_contra! hlt
  have h3 := loss_interval h X hB (show 0 ≤ 1-d by linarith) (show 1-d ≤ 1 by linarith) le_rfl
  have h2 : (∫ x in (1-d)..1, (histogram X B x - f x)^2) =
      ∫ x in (1-d)..1, (sampleHeight X e.1 e.2 - ext f x)^2 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    rw [hB.histogram_eq X he ⟨hlt.le.trans hx.1, hx.2.trans_eq h1.symm⟩,
      ext_eq ⟨by linarith [hx.1], hx.2.le⟩]
  linarith [hρ (sampleHeight X e.1 e.2)]

/-- Near fits to a pilot close to f have small excess. -/
theorem excess_of_near (h : H1Density f) {M e : ℝ} (hM : 0 ≤ M) (he : 0 < e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (X : Fin n → ℝ), 1 ≤ cube n → Budget f M n X →
      ∀ (g : ℝ → ℝ) (B : Bins) (τ : ℝ), MemLp g 2 unitVol → 0 ≤ τ → PilotNear g X B τ →
        cube n^2*sqDist g f ≤ ε → cube n^2*τ ≤ ε → Excess f X B e := by
  let η := e/(4*(M+1))
  have hη : 0 < η := by positivity
  let K := 2/η+4
  have hK : 0 < K := by positivity
  let ε := min 1 (e/(6*K))
  have hε : 0 < ε := by positivity
  have hεK : K*(3*ε) ≤ e/2 := by
    have h1 : ε ≤ e/(6*K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨ε, hε, fun n X hT hB g B τ hg h0 hN h3 h4 => ⟨hN.1, ?_⟩⟩
  change _ ≤ _ + e*cube n
  have hT0 := cube_nonneg n
  have h1 := hN.excess h0 (h1_memLp h) hg hη
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h5 : n*(2*sqDist g f + τ/2) ≤ 3*ε*cube n := by
    calc (n:ℝ)*(2*sqDist g f + τ/2)
        = cube n*(2*(cube n^2*sqDist g f) + cube n^2*τ/2) := by
          nth_rw 1 [← cube_pow n]; ring
      _ ≤ cube n*(2*ε+ε/2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hT0 hε.le]
  have h6 := mul_le_mul_of_nonneg_left h5 hK.le
  have h7 := mul_le_mul_of_nonneg_right hεK hT0
  have h8 := mul_le_mul_of_nonneg_left hB.1 (by positivity : 0 ≤ 2*η)
  have h9 : 2*η*(M*cube n) ≤ e/2*cube n := by
    have : 2*η*M ≤ e/2 := by
      simp only [η]
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc 2*η*(M*cube n) = 2*η*M*cube n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hT0
  have e1 : (n:ℝ)*(2*η*oracleLoss f X + (2/η+4)*(2*sqDist g f + τ/2)) =
    2*η*(n*oracleLoss f X) + K*(n*(2*sqDist g f + τ/2)) := by simp only [K]; ring
  rw [e1] at h2
  linarith

end OracleCount.LineCount
