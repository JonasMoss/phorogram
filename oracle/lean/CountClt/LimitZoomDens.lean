module

public import CountClt.LimitDefs
import CountClt.Class
import Mathlib.Tactic

/-! # A density with one short piece of another one

Let F be continuously differentiable and positive on [a,b], with a slope that is not zero. Then
every short piece of F is a piece of a density φ of the class `Smooth`, in other units:
F(y) = s φ(t + s y) (`exists_zoom`). If F increases, the piece is at the left end of [0,1]. For
large s it has little mass there, and φ can grow behind it until the mass is 1. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- A continuously differentiable density with a slope that is not zero is in the class `Smooth`. -/
theorem smooth_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, deriv f x ≠ 0) (hm : ∫ x in (0:ℝ)..1, f x = 1) :
    Smooth f (deriv f) := by
  have hdc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  refine ⟨hf.continuous, sloped_of_contDiff hf h0 h1 hm, hdc, fun x _ => ?_⟩
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun y _ => (hf.differentiable one_ne_zero).differentiableAt) (hdc.intervalIntegrable _ _)]
  ring

/-- The increasing case. -/
theorem exists_zoom_up {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ y ∈ Icc a b, 0 < F y ∧ 0 < deriv F y) : ∃ s : ℝ, 0 < s ∧
    ∀ c d, a ≤ c → c < d → d ≤ b → d - c ≤ 1/(2*s) → ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧
      (∀ y ∈ Icc (0:ℝ) 1, 0 < φ y) ∧ (∀ y ∈ Icc (0:ℝ) 1, 0 < deriv φ y) ∧
      (∫ y in (0:ℝ)..1, φ y) = 1 ∧ ∀ y ∈ Icc c d, F y = s*φ (s*(y-c)) := by
  have hdc : Continuous (deriv F) := hF.continuous_deriv le_rfl
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hF.continuous.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hdc.continuousOn
  have hm' (y) (hy : y ∈ Icc a b) : F y ≤ m := hm ⟨y, hy, rfl⟩
  have hM' (y) (hy : y ∈ Icc a b) : deriv F y ≤ M := hM ⟨y, hy, rfl⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have m0 : 0 < m := (h0 a ha).1.trans_le (hm' a ha)
  have M0 : 0 < M := (h0 a ha).2.trans_le (hM' a ha)
  let s := m + M + 1
  have hs1 : 1 ≤ s := by simp only [s]; linarith
  have hs : 0 < s := by linarith
  refine ⟨s, hs, fun c d hac hcd hdb hδ => ?_⟩
  let q := s*(d-c)
  have hq0 : 0 < q := mul_pos hs (sub_pos.mpr hcd)
  have hq : q ≤ 1/2 := by
    calc q ≤ s*(1/(2*s)) := mul_le_mul_of_nonneg_left hδ hs.le
      _ = 1/2 := by field_simp
  -- the two parts of the slope
  let G (z : ℝ) : ℝ := deriv F (max c (min d (c + z/s)))/s^2
  let H (z : ℝ) : ℝ := max (z - q) 0
  have hG : Continuous G := (hdc.comp (by fun_prop)).div_const _
  have hH : Continuous H := by fun_prop
  have hcl (z : ℝ) : max c (min d (c + z/s)) ∈ Icc a b :=
    ⟨hac.trans (le_max_left _ _), max_le (hcd.le.trans hdb) ((min_le_left _ _).trans hdb)⟩
  have G0 (z : ℝ) : 0 < G z := div_pos (h0 _ (hcl z)).2 (by positivity)
  have G1 (z : ℝ) : G z ≤ M/s^2 := div_le_div_of_nonneg_right (hM' _ (hcl z)) (by positivity)
  have H0 (z : ℝ) : 0 ≤ H z := le_max_right _ _
  have hc : c ∈ Icc a b := ⟨hac, hcd.le.trans hdb⟩
  let φ₀ (y : ℝ) : ℝ := F c/s + ∫ z in (0:ℝ)..y, G z
  let ψ (y : ℝ) : ℝ := ∫ z in (0:ℝ)..y, H z
  have d₀ (y : ℝ) : HasDerivAt φ₀ (G y) y :=
    ((hG.integral_hasStrictDerivAt 0 y).hasDerivAt).const_add _
  have dψ (y : ℝ) : HasDerivAt ψ (H y) y := (hH.integral_hasStrictDerivAt 0 y).hasDerivAt
  have c₀ : Continuous φ₀ := continuous_iff_continuousAt.mpr fun y => (d₀ y).continuousAt
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun y => (dψ y).continuousAt
  have ψ0 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ ψ y :=
    intervalIntegral.integral_nonneg hy fun z _ => H0 z
  have ψ1 : 0 < ψ 1 :=
    intervalIntegral.integral_pos one_pos hH.continuousOn (fun z _ => H0 z)
      ⟨1, ⟨zero_le_one, le_rfl⟩, lt_max_of_lt_left (by linarith)⟩
  have hB : 0 < ∫ y in (0:ℝ)..1, ψ y :=
    intervalIntegral.integral_pos one_pos cψ.continuousOn (fun y hy => ψ0 y hy.1.le)
      ⟨1, ⟨zero_le_one, le_rfl⟩, ψ1⟩
  have hφ₀ (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : φ₀ y ≤ m/s + M/s^2 := by
    have h1 : ∫ z in (0:ℝ)..y, G z ≤ ∫ _ in (0:ℝ)..y, M/s^2 :=
      intervalIntegral.integral_mono_on hy.1 (hG.intervalIntegrable _ _) (by simp) fun z _ => G1 z
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have h2 : y*(M/s^2) ≤ M/s^2 := mul_le_of_le_one_left (by positivity) hy.2
    have h3 : F c/s ≤ m/s := div_le_div_of_nonneg_right (hm' c hc) hs.le
    simp only [φ₀]; linarith
  have hA : ∫ y in (0:ℝ)..1, φ₀ y ≤ 1 := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (c₀.intervalIntegrable 0 1) (g := fun _ => m/s + M/s^2) intervalIntegrable_const hφ₀
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at h1
    refine h1.trans ?_
    have h2 : M/s^2 ≤ M/s := div_le_div_of_nonneg_left M0.le hs (le_self_pow₀ hs1 two_ne_zero)
    have h3 : m/s + M/s ≤ 1 := by
      rw [← add_div, div_le_one hs]; simp only [s]; linarith
    linarith
  let κ := (1 - ∫ y in (0:ℝ)..1, φ₀ y)/∫ y in (0:ℝ)..1, ψ y
  have hκ : 0 ≤ κ := div_nonneg (by linarith) hB.le
  have dφ (y : ℝ) : HasDerivAt (fun y => φ₀ y + κ*ψ y) (G y + κ*H y) y :=
    (d₀ y).add ((dψ y).const_mul κ)
  have eφ : deriv (fun y => φ₀ y + κ*ψ y) = fun y => G y + κ*H y := funext fun y => (dφ y).deriv
  refine ⟨fun y => φ₀ y + κ*ψ y, contDiff_one_iff_deriv.mpr ⟨fun y => (dφ y).differentiableAt, ?_⟩,
    fun y hy => ?_, fun y _ => ?_, ?_, fun y hy => ?_⟩
  · rw [eφ]; exact hG.add (hH.const_mul κ)
  · have h1 : 0 < F c/s := div_pos (h0 c hc).1 hs
    have h2 : 0 ≤ ∫ z in (0:ℝ)..y, G z :=
      intervalIntegral.integral_nonneg hy.1 fun z _ => (G0 z).le
    have h3 := mul_nonneg hκ (ψ0 y hy.1)
    simp only [φ₀]; linarith
  · rw [eφ]
    have := mul_nonneg hκ (H0 y)
    have := G0 y
    dsimp only; linarith
  · rw [intervalIntegral.integral_add (c₀.intervalIntegrable _ _)
      ((cψ.const_mul κ).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      div_mul_cancel₀ _ hB.ne']
    ring
  · have hy0 : 0 ≤ s*(y-c) := mul_nonneg hs.le (sub_nonneg.mpr hy.1)
    have hyq : s*(y-c) ≤ q := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hs.le
    have h1 : ψ (s*(y-c)) = 0 := by
      have : ∫ z in (0:ℝ)..s*(y-c), H z = ∫ _ in (0:ℝ)..s*(y-c), (0:ℝ) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [uIcc_of_le hy0] at hz
        exact max_eq_right (by linarith [hz.2])
      simpa using this
    have h2 : ∫ z in (0:ℝ)..s*(y-c), G z = (F y - F c)/s := by
      have h3 : ∫ z in (0:ℝ)..s*(y-c), G z =
          ∫ z in (0:ℝ)..s*(y-c), (fun x => deriv F x/s^2) (c + z/s) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [uIcc_of_le hy0] at hz
        have h4 : 0 ≤ z/s := div_nonneg hz.1 hs.le
        have h5 : z/s ≤ d - c := by
          rw [div_le_iff₀ hs]; have := hz.2.trans hyq; simp only [q] at this; linarith
        simp only [G]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [h3, intervalIntegral.integral_comp_add_div (fun x => deriv F x/s^2) hs.ne',
        intervalIntegral.integral_div, zero_div, add_zero, mul_div_cancel_left₀ _ hs.ne',
        add_sub_cancel, intervalIntegral.integral_deriv_eq_sub
        (fun y _ => (hF.differentiable one_ne_zero).differentiableAt)
        (hdc.intervalIntegrable _ _), smul_eq_mul]
      field_simp
    simp only [φ₀]
    rw [h1, h2]
    field_simp
    ring

/-- **A short piece of F is a piece of a density of the class.** -/
theorem exists_zoom {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ y ∈ Icc a b, 0 < F y ∧ deriv F y ≠ 0) : ∃ δ s : ℝ, 0 < δ ∧ 0 < s ∧
    ∀ c d, a ≤ c → c < d → d ≤ b → d - c ≤ δ → ∃ (φ γ : ℝ → ℝ) (t : ℝ), Smooth φ γ ∧
      0 ≤ t + s*c ∧ t + s*d ≤ 1 ∧ ∀ y ∈ Icc c d, F y = s*φ (t+s*y) := by
  have hdc : ContinuousOn (deriv F) (Icc a b) := (hF.continuous_deriv le_rfl).continuousOn
  have h2 : (∀ x ∈ Icc a b, 0 < deriv F x) ∨ ∀ x ∈ Icc a b, deriv F x < 0 := by
    by_contra! h
    obtain ⟨⟨x, hx, h3⟩, y, hy, h4⟩ := h
    obtain ⟨z, hz, h5⟩ := isPreconnected_Icc.intermediate_value hx hy hdc ⟨h3, h4⟩
    exact (h0 z hz).2 h5
  have half {s c d : ℝ} (hs : 0 < s) (h : d - c ≤ 1/(2*s)) : s*(d-c) ≤ 1 := by
    calc s*(d-c) ≤ s*(1/(2*s)) := mul_le_mul_of_nonneg_left h hs.le
      _ = 1/2 := by field_simp
      _ ≤ 1 := by norm_num
  rcases h2 with h2 | h2
  · obtain ⟨s, hs, h⟩ := exists_zoom_up hF hab fun y hy => ⟨(h0 y hy).1, h2 y hy⟩
    refine ⟨1/(2*s), s, by positivity, hs, fun c d h3 h4 h5 h6 => ?_⟩
    obtain ⟨φ, p1, p2, p3, p4, p5⟩ := h c d h3 h4 h5 h6
    have h7 := half hs h6
    refine ⟨φ, _, -(s*c), smooth_of_contDiff p1 p2 (fun y hy => (p3 y hy).ne') p4, by linarith,
      by linarith, fun y hy => ?_⟩
    rw [p5 y hy]; congr 2; ring
  · have hF' : ContDiff ℝ 1 fun x => F (-x) := hF.comp contDiff_neg
    obtain ⟨s, hs, h⟩ := exists_zoom_up hF' (neg_le_neg hab) fun y hy => by
      have hy' : -y ∈ Icc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      refine ⟨(h0 _ hy').1, ?_⟩
      rw [deriv_comp_neg]; linarith [h2 _ hy']
    refine ⟨1/(2*s), s, by positivity, hs, fun c d h3 h4 h5 h6 => ?_⟩
    obtain ⟨φ, p1, p2, p3, p4, p5⟩ := h (-d) (-c) (by linarith) (by linarith) (by linarith)
      (by linarith)
    have h7 := half hs h6
    have hr {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : 1 - y ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    refine ⟨fun y => φ (1-y), _, 1 - s*d, smooth_of_contDiff
      (p1.comp (contDiff_const.sub contDiff_id)) (fun y hy => p2 _ (hr hy)) (fun y hy => ?_) ?_,
      by linarith, by linarith, fun y hy => ?_⟩
    · rw [deriv_comp_const_sub]
      exact neg_ne_zero.mpr (p3 _ (hr hy)).ne'
    · rw [intervalIntegral.integral_comp_sub_left (fun y => φ y)]
      simpa using p4
    · have h8 := p5 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [neg_neg] at h8
      rw [h8]; congr 2; ring

end OracleCount.CLT
