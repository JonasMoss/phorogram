module
public import GridCounts.VisitInterval
import Mathlib.Tactic

/-! # The length factor in the sample count bound

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i).
The endpoints need not be grid sites. For natural length S the
root mean square of the maximum is at most C (1+S) λ^(1/5).
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

theorem sample_count_interval {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} {D E β₀ : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hβ : 0 ≤ β₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {a L U : ℝ}, 0 ≤ L → L ≤ U → U ≤ 1 →
      BoundedSlope L U E f →
      Integrable (fun z => visitMax n (T n) (G n) a L U D β₀ z ^ 2) (iidLaw (densLaw f) n) ∧
      (∫ z, visitMax n (T n) (G n) a L U D β₀ z ^ 2 ∂iidLaw (densLaw f) n) ≤
        ((1 + T n*(U-L))*(C*(G n/T n)^((1:ℝ)/5)))^2 := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf
  obtain ⟨M,hmax⟩ := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  have hl : ∀ y ∈ Icc (0:ℝ) 1, f x ≤ f y := fun _ hy => hmin hy
  have hu : ∀ y ∈ Icc (0:ℝ) 1, f y ≤ M := fun _ hy => hmax (mem_image_of_mem f hy)
  obtain ⟨C,hC,hcount⟩ := sample_count_second h hsmall hf (hp x hx) hl hu hD hE hβ le_rfl
  refine ⟨max 1 C,le_max_of_le_right hC,?_⟩
  filter_upwards [h.root,h.size,h.fine.eventually_ge_atTop 1,hcount,
    h.visit_mass hf (fun y hy => (hp y hy).le) hu] with n ht hg hfine hm hmass
  intro a L U hL hlu hU hs
  have hq : 1 ≤ (G n/T n)^((1:ℝ)/5) := one_le_rpow hfine (by norm_num)
  have hQ := one_le_mul_of_one_le_of_one_le (le_max_left 1 C) hq
  let r := ⌊T n*(U-L)⌋₊+1
  have hw : T n*(U-L) ≤ (r:ℝ) := by
    rw [show r = _ + 1 from rfl,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hr : (r:ℝ) ≤ 1 + T n*(U-L) := by
    unfold r
    rw [Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add_right (Nat.floor_le (mul_nonneg ht.le (sub_nonneg.mpr hlu))) _
  have htile := visit_tiling (T := T n) (n := n) (a := a) (D := D) (β₀ := β₀)
    (P := densLaw f) ht hg hs hQ (Nat.succ_pos _) hw
  apply And.imp_right _ (htile ?_)
  · intro he
    exact he.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hr (zero_le_one.trans hQ)) _)
  intro l N hN hl hu hlen hs'
  obtain ⟨hi,he⟩ := hm hN (hL.trans hl) (hu.trans hU) hlen
    (hmass _ _ (hL.trans hl) (le_add_of_nonneg_right (by positivity)) (hu.trans hU) hlen) hs'
  exact ⟨hi,he.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hq)) _)⟩

end OracleCount.GridCone
