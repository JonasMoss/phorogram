module

public import RegularSecond.LineFormula.Far

/-! # Excluding very small widths at every origin -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Influence
open LineGap LineFormula

variable {n : ℕ} {f : ℝ → ℝ} {F m : ℝ}

theorem excluded (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 < F) :
    ∃ K : ℝ, 16 ≤ K ∧ ∀ {n : ℕ} {x m : ℝ}, Big K x n (log n) m →
      ∃ A : Set (Fin n → ℝ), (sampleLaw f n).real A ≤ K/n ∧ MeasurableSet A ∧
        ∀ X ∉ A, ∀ h a, 0 < h → loss f h a X ≤ 2*m/n → 1/h ≤ 8*m := by
  obtain ⟨K,hK,he⟩ := noise_floor_n hf hF hF0 (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨max K 16,le_max_right _ _,fun {n x m} hb => ?_⟩
  have hh := hb.x0
  have hx := hb.x1
  have hn := hb.n0
  have hm := hb.m0
  have hn' : 0 < n := by exact_mod_cast hn
  obtain ⟨A,hA,hme,hbnd⟩ := he hb (le_max_left _ _)
  refine ⟨A,?_,hme,fun X hX h a hpos hl => ?_⟩
  · have := hf.isProbability_sample n
    rw [← ofReal_measureReal] at hA
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (hA.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)))
  by_contra! hlt
  let H := 1/(8*m)
  have hH : 0 < H := by unfold H; positivity
  have hsmall : h < H := by
    rw [lt_div_iff₀ (by positivity : 0 < 8*m)]
    rw [lt_div_iff₀ hpos] at hlt; linarith
  let r := ⌊H / h⌋₊
  have hr1 : 1 ≤ H / h := by rw [le_div_iff₀ hpos]; simpa using hsmall.le
  have hr : 0 < r := Nat.floor_pos.2 hr1
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have r1 : r * h ≤ H := by rw [← le_div_iff₀ hpos]; exact Nat.floor_le (by positivity)
  have r2 : H < (r + 1) * h := by rw [← div_lt_iff₀ hpos]; exact Nat.lt_floor_add_one _
  have r3 : 1 / (16*m) ≤ r*h := by
    have e : 1 / (16*m) = H/2 := by unfold H; ring
    rw [e]; nlinarith
  have r4 : 16*m ≤ x^40 :=
    (mul_le_mul_of_nonneg_left hb.high (by norm_num : (0:ℝ) ≤ 16)).trans
      (hb.pw (le_max_right _ _) (by norm_num))
  have r5 : H ≤ 1/x := one_div_le_one_div_of_le hh (by linarith [hb.m1])
  have hmrg := noise_merge_weak (a := a) hf hpos hn' hr X
  have hlb := hbnd X hX _ a ((one_div_le_one_div_of_le (by positivity) r4).trans r3) (r1.trans r5)
  have hl' : 4*m/n ≤ (1-1/2)/(n*(r*h)) := by
    calc
      _ = (1-1/2)/(n*H) := by unfold H; field_simp; ring
      _ ≤ _ := by gcongr
  rw [loss_eq hpos hf.sq,mul_div_assoc] at hl
  rw [mul_div_assoc] at hl'
  linarith only [hl,hmrg,hlb,hl',bias_nonneg f h a,show 0 < m/n by positivity]

end OracleCount.RegularSecond.Influence
