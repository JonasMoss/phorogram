module
public import GridCounts.FlatCount
public import GridCounts.VisitInterval
import Mathlib.Tactic

/-! # The fixed-sample second moment on nearly flat intervals

For oracle/notes/ratio-one-general.md, §3, Lemma 2(ii).
Cover [L,U] by at most 2 T (U-L) / R blocks with R = δ^(-2/3).
The constant is chosen before the slope bound or the density.
-/

open MeasureTheory Set Real Filter Asymptotics
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem flat_rate {δ R T X w : ℝ} (hX : 0 < X) (hr : 0 < R)
    (he : R^((1:ℝ)/5)/R = δ^((8:ℝ)/15)) (B : ℝ) :
    2*(T/R*w)*(B*(X*R)^((1:ℝ)/5)) =
      2*B*δ^((8:ℝ)/15)*w*(T*X^((1:ℝ)/5)) := by
  rw [← he,mul_rpow hX.le hr.le]
  ring

theorem sample_flat_count {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T G : ℕ → ℝ}, SampleRegime T G →
      ((fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop, ∀ {f : ℝ → ℝ}
        [IsProbabilityMeasure (densLaw f)], ContinuousOn f (Icc 0 1) →
        (∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) → (∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) →
        ∀ {a L U : ℝ}, 0 ≤ L → U ≤ 1 → flatLength δ ≤ T n*(U-L) →
          BoundedSlope L U (3*δ) f →
          Integrable (fun z => visitMax n (T n) (G n) a L U (3*δ) 0 z ^ 2) (iidLaw (densLaw f) n) ∧
          (∫ z, visitMax n (T n) (G n) a L U (3*δ) 0 z ^ 2 ∂iidLaw (densLaw f) n) ≤
            (C*δ^((8:ℝ)/15)*(U-L)*(T n*(G n/T n)^((1:ℝ)/5)))^2 := by
  obtain ⟨B,hB,hblock⟩ := flat_count_block hm hM
  have hB' := zero_lt_one.trans_le hB
  refine ⟨2*B,by positivity,?_⟩
  intro T G h hsmall δ hd hd1
  obtain ⟨hR,hu,he⟩ := flat_units hd hd1
  have hr := zero_lt_one.trans_le hR
  filter_upwards [hblock h hsmall hR hd hu,h.root,h.size,h.fine.eventually_ge_atTop 1]
    with n hb ht hg hfine
  intro f _ hf hlo hhi a L U hL hU hlen hs
  let S := T n/flatLength δ*(U-L)
  have hS : 1 ≤ S := by
    unfold S
    rw [div_mul_eq_mul_div,one_le_div hr]
    exact hlen
  have hq := one_le_rpow (one_le_mul_of_one_le_of_one_le hfine hR)
    (by norm_num : (0:ℝ) ≤ 1/5)
  have hQ := one_le_mul_of_one_le_of_one_le hB hq
  have hw : T n/flatLength δ*(U-L) ≤ (⌈S⌉₊:ℝ) := Nat.le_ceil S
  have htiles := visit_tiling (T := T n) (n := n) (a := a) (D := 3*δ) (β₀ := 0)
    (P := densLaw f) (div_pos ht hr) hg hs hQ (Nat.ceil_pos.mpr (zero_lt_one.trans_le hS)) hw
  apply And.imp_right _ (htiles ?_)
  · intro hbound
    have hceil := (Nat.ceil_lt_add_one (zero_le_one.trans hS)).le
    have hc : (⌈S⌉₊:ℝ) ≤ 2*S := by linarith
    rw [← flat_rate (T := T n) (w := U-L) (div_pos hg ht) hr he B]
    exact hbound.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hQ)) _)
  intro l N hN hl hu hsize
  rw [div_mul_eq_mul_div,div_le_one hr] at hsize
  exact hb hf hlo hhi hN (hL.trans hl) (hu.trans hU) hsize

end OracleCount.GridCone
