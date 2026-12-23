module

public import LineRisk.Risk
public import SharpRisk.KnotPilot

/-! # Fits to a pilot with knots in any fine set

One error bounds the excess loss of all fits to an accurate pilot, for all fine sets at once. So the
set and the fit may depend on the sample in any way. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ}

/-- The squared distance of two functions on the line. -/
def lineDist (g f : ℝ → ℝ) : ℝ := ∫ x, (g x - f x)^2

theorem lineDist_nonneg (g f : ℝ → ℝ) : 0 ≤ lineDist g f := integral_nonneg fun _ => sq_nonneg _

/-- The triangle inequality for the roots of the losses. -/
theorem lineLoss_tri {g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {C : Bins} (hC : LineFit X C)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    √(lineLoss f X C) ≤ √(lineLoss g X C) + √(lineDist g f) := by
  have hl {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
      √(lineLoss u X C) = ‖hC.memLp.toLp _ - hu.toLp u‖ := by
    rw [← MemLp.toLp_sub, norm_toLp_eq]; rfl
  have hgf : √(lineDist g f) = ‖hg.toLp g - hf.toLp f‖ := by
    rw [← MemLp.toLp_sub, norm_toLp_eq]; rfl
  rw [hl hf, hl hg, hgf]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem lineDist_comm (g f : ℝ → ℝ) : lineDist g f = lineDist f g :=
  integral_congr_ae (Eventually.of_forall fun x => sub_sq_comm (g x) (f x))

/-- A fit to g is almost as close to f as the best histogram with knots in S. -/
theorem LineKnotFit.attain {g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {S : Set ℝ} {τ a : ℝ} {B : Bins}
    (h : LineKnotFit g X S τ B) (hτ : 0 ≤ τ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (ha : lineKnotLoss f X S ≤ a) :
    √(lineLoss f X B) ≤ √a + 2 * √(2 * lineDist g f + τ) := by
  set c := √(lineLoss f X B) - 2 * √(2 * lineDist g f + τ)
  suffices c ≤ √a by simp only [c] at this; linarith
  rcases le_total c 0 with hc | hc
  · exact hc.trans (Real.sqrt_nonneg a)
  have : Nonempty {C : Bins // LineFit X C ∧ KnotsIn S C} := ⟨⟨B, h.1, h.2.1⟩⟩
  refine Real.le_sqrt_of_sq_le (le_trans (le_ciInf fun C => ?_) ha)
  have h1 := (Real.sqrt_le_sqrt (h.2.2 C.val C.2.1 C.2.2)).trans
    (SharpRisk.sqrt_add_le (lineLoss_nonneg g X C.val) hτ)
  have h2 := lineLoss_tri h.1 hf hg
  have h3 := lineLoss_tri C.2.1 hg hf
  rw [lineDist_comm f g] at h3
  have h4 : c ≤ √(lineLoss f X C.val) := by
    have := sqrt_two_add (lineDist_nonneg g f) hτ
    simp only [c]; linarith
  calc c^2 ≤ √(lineLoss f X C.val)^2 := pow_le_pow_left₀ hc h4 2
    _ = _ := Real.sq_sqrt (lineLoss_nonneg _ _ _)

/-- **Any fine knots, any fit, on the line.** -/
theorem line_any_knots (h : LineH1 f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : LinePilotRisk f g)
    {A : ℝ} (hA : 0 < A) {d K τ : ℕ → ℝ} (hd0 : ∀ n, 0 ≤ d n) (hτ0 : ∀ n, 0 ≤ τ n)
    (hK : Tendsto K atTop atTop)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ R n X) ∧
      (∀ᶠ n in atTop, Integrable (R n) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, R n X ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ (S : Set ℝ) (B : Bins),
        LineFine S (d n) (K n) (A * (n:ℝ)^(-(1/3):ℝ)) → LineKnotFit (g n X) X S (τ n) B →
          lineLoss f X B ≤ lineOracle f X + R n X := by
  have hp0 := h.density.prob
  have hp (n : ℕ) : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by
    unfold sampleLaw; infer_instance
  obtain ⟨R, hR0, hRi, hRl, hR⟩ := line_knots_uniform h hA hd0 hK hd
  have hOi := lineOracle_integrable h
  set ℓ := lineLimit f
  let a (n : ℕ) (X : Fin n → ℝ) : ℝ := lineOracle f X + R n X
  let E (n : ℕ) (X : Fin n → ℝ) : ℝ := 2 * lineDist (g n X) f + τ n
  have ha0 (n X) : 0 ≤ a n X := add_nonneg (lineOracle_nonneg f X) (hR0 n X)
  have hE0 (n X) : 0 ≤ E n X := by have := lineDist_nonneg (g n X) f; have := hτ0 n; positivity
  have hai : ∀ᶠ n in atTop, Integrable (a n) (sampleLaw n (tailLaw f)) :=
    hRi.mono fun n h1 => (hOi n).add h1
  have hEi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw n (tailLaw f)) :=
    hg.int.mono fun n h1 => (h1.const_mul 2).add (integrable_const _)
  have hal : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, a n X ∂sampleLaw n (tailLaw f)) atTop
      (𝓝 ℓ) := by
    have h1 := (line_sharp_risk h).2.2.2.add hRl
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hRi] with n h1
    rw [← mul_add, ← integral_add (hOi n) h1]
  have hEl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, E n X ∂sampleLaw n (tailLaw f)) atTop
      (𝓝 0) := by
    have h1 := (hg.lim.const_mul 2).add hτ
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hg.int] with n h1
    have h2 : ∫ X, E n X ∂sampleLaw n (tailLaw f) =
        2 * (∫ X, lineDist (g n X) f ∂sampleLaw n (tailLaw f)) + τ n := by
      have h3 := integral_add (h1.const_mul 2)
        (integrable_const (μ := sampleLaw n (tailLaw f)) (τ n))
      rw [integral_const, probReal_univ, one_smul, integral_const_mul] at h3
      exact h3
    rw [h2]
    simp only [lineDist]
    ring
  -- The product term is small against a and E.
  have hs (η : ℝ) (hη : 0 < η) (n X) : 4 * √(a n X * E n X) ≤ 2*η * a n X + 2/η * E n X := by
    rw [Real.sqrt_mul (ha0 n X)]
    have h1 := Real.sq_sqrt (ha0 n X)
    have h2 := Real.sq_sqrt (hE0 n X)
    have h3 : 0 ≤ 2/η * (η * √(a n X) - √(E n X))^2 := by positivity
    have h4 : 2/η * (η * √(a n X) - √(E n X))^2 =
        2*η * √(a n X)^2 + 2/η * √(E n X)^2 - 4 * (√(a n X) * √(E n X)) := by field_simp; ring
    rw [h4, h1, h2] at h3
    linarith
  have hsi : ∀ᶠ n in atTop, Integrable (fun X => 4 * √(a n X * E n X))
      (sampleLaw n (tailLaw f)) := by
    filter_upwards [hai, hEi] with n h1 h2
    refine ((h1.const_mul (2*1)).add (h2.const_mul (2/1))).mono'
      ((Real.continuous_sqrt.comp_aestronglyMeasurable (h1.1.mul h2.1)).const_mul 4)
      (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hs 1 one_pos n X
  have hsl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, 4 * √(a n X * E n X)
      ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun v hv => Eventually.of_forall fun n => hv.trans_le ?_,
      fun v hv => ?_⟩
    · exact mul_nonneg (by positivity) (integral_nonneg fun X => by positivity)
    · have hc : Tendsto (fun η : ℝ => 2*η*ℓ) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun η : ℝ => 2*η*ℓ) (𝓝 0) (𝓝 (2*0*ℓ)) :=
          Continuous.tendsto (by fun_prop) 0
        simpa using this.mono_left nhdsWithin_le_nhds
      obtain ⟨η, he, hη⟩ := ((hc.eventually_lt_const hv).and self_mem_nhdsWithin).exists
      have hη0 : 0 < η := hη
      have h1 := (hal.const_mul (2*η)).add (hEl.const_mul (2/η))
      rw [mul_zero, add_zero] at h1
      filter_upwards [h1.eventually_lt_const he, hai, hEi, hsi] with n h2 h3 h4 h5
      have h6 := integral_mono h5 ((h3.const_mul (2*η)).add (h4.const_mul (2/η))) (hs η hη0 n)
      simp only [Pi.add_apply] at h6
      rw [integral_add (h3.const_mul _) (h4.const_mul _), integral_const_mul (2*η) (a n),
        integral_const_mul (2/η) (E n)] at h6
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
      refine lt_of_le_of_lt (h7.trans_eq ?_) h2
      ring
  refine ⟨fun n X => R n X + 4 * √(a n X * E n X) + 4 * E n X, fun n X => ?_, ?_, ?_, ?_⟩
  · have := hR0 n X; have := hE0 n X; positivity
  · filter_upwards [hRi, hsi, hEi] with n h1 h2 h3 using (h1.add h2).add (h3.const_mul 4)
  · have h1 := (hRl.add hsl).add (hEl.const_mul 4)
    rw [mul_zero, add_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hRi, hsi, hEi] with n h1 h2 h3
    have h4 := integral_add (h1.add h2) (h3.const_mul 4)
    have h5 := integral_add h1 h2
    simp only [Pi.add_apply] at h4
    rw [h4, h5, integral_const_mul 4 (E n)]
    ring
  · filter_upwards [hR] with n h1
    filter_upwards [h1] with X hX S B hS hB
    have h2 := hB.attain (hτ0 n) h.density.memLp (hg.l2 n X) (hX S hS)
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt (lineLoss_nonneg _ _ _)] at h3
    have h4 := Real.sq_sqrt (ha0 n X)
    have h5 := Real.sq_sqrt (hE0 n X)
    change _ ≤ (√(a n X) + 2 * √(E n X))^2 at h3
    rw [Real.sqrt_mul (ha0 n X)]
    simp only [a] at h3 h4 ⊢
    nlinarith

end OracleCount.LineRisk
