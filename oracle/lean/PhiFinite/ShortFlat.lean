module

public import PhiFinite.KinkDefs
public import PhiFinite.LongBin
public import PhiFinite.OneSide
import Mathlib.Tactic

/-! # Flat steps over an interval are rare

The first step in the proof of Lemma 8(a) of `oracle/notes/phi-law-finite.md`. If the path makes a
small step from the first to the last piece of an interval, then the increment over the interval
is small, or the path moves far in one of the two pieces. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- A normal variable with variance H is rarely smaller than a√H. -/
theorem sum_small {H : ℕ} (hH : 0 < H) (x : ℕ) {a : ℝ} (ha : 0 < a) :
    gaussLaw.real {g | |psum g (x+H) - psum g x| ≤ a * √H} ≤ 2 * a := by
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hr : 0 < √(H:ℝ) := Real.sqrt_pos.2 hH'
  set s := (2 * a * √H)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hl := gaussianReal_const_mul (gaussLaw_sum (Finset.Ico x (x+H))) s
  rw [mul_zero, Nat.card_Ico, Nat.add_sub_cancel_left] at hl
  set v : ℝ≥0 := NNReal.mk (s^2) (sq_nonneg _) * (H : ℝ≥0) with hv
  have hv' : (v:ℝ) = (2*a)⁻¹^2 := by
    rw [hv, hs]; push_cast
    rw [mul_inv, mul_pow, inv_pow (√(H:ℝ)), Real.sq_sqrt hH'.le]
    field_simp
  have hv0 : v ≠ 0 := by
    intro h; rw [h] at hv'; have : (0:ℝ) < (2*a)⁻¹^2 := by positivity
    rw [← hv'] at this; simp at this
  have h1 := gauss_unit hv0 (-(1/2))
  rw [hv', Real.sqrt_sq (by positivity), one_div (2*a)⁻¹, inv_inv] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [← hl.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hl.aemeasurable measurableSet_Icc]
  congr 2
  ext g
  rw [mem_ofPred_eq, mem_preimage, mem_Icc, psum_sub g (Nat.le_add_right x H), abs_le]
  have e : s * (a * √H) = 1/2 := by rw [hs]; field_simp
  constructor
  · rintro ⟨h2, h3⟩
    have := mul_le_mul_of_nonneg_left h2 hs0.le
    have := mul_le_mul_of_nonneg_left h3 hs0.le
    constructor <;> linarith
  · rintro ⟨h2, h3⟩
    constructor <;> refine le_of_mul_le_mul_left ?_ hs0 <;> linarith

/-- The path makes a small step from the first to the last piece of length ρ of an interval of H
cells. A depends on Y and ε only. -/
theorem flat_step : ∀ Y ε : ℝ, 0 < Y → 0 < ε → ∃ A h₀ : ℝ, 1 ≤ A ∧ 0 < h₀ ∧
    ∀ (δ ρ : ℝ) (H x : ℕ), 0 < δ → δ ≤ ρ → A * ρ ≤ δ * H → δ * H ≤ h₀ →
      gaussLaw {g | ∃ u v : ℕ, x ≤ u ∧ δ * ((u:ℝ) - x) ≤ ρ ∧ v ≤ x + H ∧
        δ * ((x:ℝ) + H - v) ≤ ρ ∧ √δ * |psum g v - psum g u| ≤ Y * (δ * H)} ≤
          ENNReal.ofReal ε := by
  intro Y ε hY hε
  set η := ε/16 with hη
  have hη0 : 0 < η := by positivity
  refine ⟨1 + 64/(η^2*ε), (ε/(8*Y))^2, by linarith [show 0 < 64/(η^2*ε) by positivity],
    by positivity, fun δ ρ H x hδ hδρ hA hh => ?_⟩
  have hρ : 0 < ρ := hδ.trans_le hδρ
  have hA0 : 0 < 64/(η^2*ε) := by positivity
  have hH' : (0:ℝ) < H := by
    have h1 : 0 < δ * H := lt_of_lt_of_le (by positivity) hA
    exact pos_of_mul_pos_right h1 hδ.le
  have hH : 0 < H := by exact_mod_cast hH'
  have hr : 0 < √(H:ℝ) := Real.sqrt_pos.2 hH'
  have hd : 0 < √δ := Real.sqrt_pos.2 hδ
  have hdd : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have hHH : √(H:ℝ) * √H = H := Real.mul_self_sqrt hH'.le
  set R := ⌊ρ/δ⌋₊ with hR
  have hR1 : 1 ≤ R := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hδ]; linarith)
  have hR1' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have hRδ : δ * R ≤ ρ := by
    have := Nat.floor_le (show 0 ≤ ρ/δ by positivity)
    rw [le_div_iff₀ hδ] at this; linarith
  set t := η * √H with ht
  -- the event
  have hsub : {g : ℕ → ℝ | ∃ u v : ℕ, x ≤ u ∧ δ * ((u:ℝ) - x) ≤ ρ ∧ v ≤ x + H ∧
        δ * ((x:ℝ) + H - v) ≤ ρ ∧ √δ * |psum g v - psum g u| ≤ Y * (δ * H)} ⊆
      (far x R t ∪ far (x+H) R t) ∪ {g | |psum g (x+H) - psum g x| ≤ (ε/4) * √H} := by
    rintro g ⟨u, v, h1, h2, h3, h4, h5⟩
    by_cases hg : g ∈ far x R t ∪ far (x+H) R t
    · exact .inl hg
    refine .inr ?_
    rw [mem_union, not_or] at hg
    have k1 : u - x ≤ R := by
      refine Nat.le_floor ?_
      rw [Nat.cast_sub h1, le_div_iff₀ hδ]; linarith
    have k2 : x + H - v ≤ R := by
      refine Nat.le_floor ?_
      rw [Nat.cast_sub h3, le_div_iff₀ hδ]; push_cast; linarith
    have k3 : |psum g u - psum g x| ≤ t := by
      by_contra! h; exact hg.1 ⟨u, by omega, by omega, h⟩
    have k4 : |psum g v - psum g (x+H)| ≤ t := by
      by_contra! h; exact hg.2 ⟨v, by omega, by omega, h⟩
    have k5 : |psum g v - psum g u| ≤ ε/8 * √H := by
      have e1 : √(δ*H) ≤ ε/(8*Y) := Real.sqrt_le_iff.2 ⟨by positivity, hh⟩
      rw [Real.sqrt_mul hδ.le] at e1
      refine le_of_mul_le_mul_left ?_ hd
      calc √δ * |psum g v - psum g u| ≤ Y * (δ * H) := h5
        _ = Y * (√δ * √H) * (√δ * √H) := by
          linear_combination (-(Y*H))*hdd + (-(Y*(√δ*√δ)))*hHH
        _ ≤ Y * (ε/(8*Y)) * (√δ * √H) := by gcongr
        _ = _ := by field_simp
    change |psum g (x+H) - psum g x| ≤ _
    rw [abs_le] at k3 k4 k5 ⊢
    constructor <;> linarith [k3.1, k3.2, k4.1, k4.2, k5.1, k5.2, show t = ε/16 * √H from rfl]
  -- the probabilities
  have hfar (p : ℕ) : gaussLaw.real (far p R t) ≤ ε/4 := by
    refine (far_prob (by positivity) p R).trans ?_
    have h1 : 64/(η^2*ε) * R ≤ H := by
      have h2 : 64/(η^2*ε) * (δ * R) ≤ δ * H := by
        refine le_trans ?_ hA
        have := mul_le_mul_of_nonneg_left hRδ hA0.le
        linarith
      refine le_of_mul_le_mul_left ?_ hδ
      linarith
    have h2 : 32/ε*2 ≤ t^2/(2*R) * 2 := by
      have h3 : t^2 = η^2 * H := by rw [ht, mul_pow, Real.sq_sqrt hH'.le]
      have h4 : 64/ε * R ≤ η^2 * H := by
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        refine le_trans (le_of_eq ?_) this
        field_simp
      rw [h3, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith [show 64/ε = 32*2/ε by ring]
    set y := t^2/(2*R)
    have hy : 0 < 32/ε := by positivity
    have h5 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    rw [neg_div, Real.exp_neg]
    have h6 : (Real.exp y)⁻¹ ≤ (32/ε)⁻¹ := by
      refine inv_anti₀ hy ?_
      linarith
    have h7 : (32/ε)⁻¹ = ε/32 := inv_div _ _
    linarith
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans ?_)
  refine (measureReal_union_le _ _).trans ?_
  have h1 := measureReal_union_le (μ := gaussLaw) (far x R t) (far (x+H) R t)
  have h2 := sum_small hH x (show 0 < ε/4 by positivity)
  linarith [hfar x, hfar (x+H)]

end OracleCount.PhiFinite
