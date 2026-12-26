module

public import PseudoRegular.WindowBand
import Mathlib.Tactic

open MeasureTheory Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

/-- Contribution at lag d to a centered quadratic form, including both
orders of an off-diagonal pair. -/
def lagNoise (g : ℕ → ℝ) (k d : ℕ) : ℝ :=
  if d = 0 then (g k)^2 - 1 else 2*g k*g (k-d)

private theorem lagNoise_moments {k d : ℕ} (hd : d ≤ k) :
    Integrable (fun g => lagNoise g k d) gaussLaw ∧
    (∫ g, lagNoise g k d ∂gaussLaw) = 0 := by
  have hi (l : ℕ) : Integrable (fun g => (g l)^2) gaussLaw := by
    simpa using gaussLaw_sum_sq_integrable {l}
  have hv (l : ℕ) : (∫ g, (g l)^2 ∂gaussLaw) = 1 := by
    simpa using gaussLaw_sum_sq {l}
  by_cases h : d = 0
  · simp only [lagNoise,h,ite_true]
    refine ⟨(hi k).sub (integrable_const _),?_⟩
    rw [integral_sub (hi _) (integrable_const _), hv, integral_const, probReal_univ, one_smul, sub_self]
  have hn : k ≠ k-d := by omega
  have ha : Integrable (fun g => (g k + g (k-d))^2) gaussLaw := by
    simpa [hn] using gaussLaw_sum_sq_integrable {k,k-d}
  have hb : (∫ g, (g k + g (k-d))^2 ∂gaussLaw) = 2 := by
    simpa [hn] using gaussLaw_sum_sq {k,k-d}
  have he (g : ℕ → ℝ) : lagNoise g k d = (g k + g (k-d))^2 - (g k)^2 - (g (k-d))^2 := by
    simp only [lagNoise,h,ite_false]
    ring
  simp_rw [he]
  have ht : Integrable (fun g => (g k + g (k-d))^2 - (g k)^2) gaussLaw := ha.sub (hi k)
  refine ⟨ht.sub (hi _),?_⟩
  rw [integral_sub ht (hi _),integral_sub ha (hi _),hb,hv,hv]
  norm_num

theorem lagNoise_int {k d : ℕ} (hd : d ≤ k) :
    Integrable (fun g => lagNoise g k d) gaussLaw := (lagNoise_moments hd).1

theorem lagNoise_mean {k d : ℕ} (hd : d ≤ k) :
    (∫ g, lagNoise g k d ∂gaussLaw) = 0 := (lagNoise_moments hd).2

theorem lagNoise_block (g : ℕ → ℝ) (i w : ℕ) :
    (∑ k ∈ range w, ∑ d ∈ range (k+1), lagNoise g (i+k) d) =
      (∑ l ∈ Ico i (i+w), g l)^2 - w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ,ih,sum_range_succ',← Nat.add_assoc,
      sum_Ico_succ_top (Nat.le_add_right i w)]
    have he : (∑ d ∈ range w, lagNoise g (i+w) (d+1)) =
        2*g (i+w)*(∑ l ∈ Ico i (i+w), g l) := by
      rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
        ← sum_range_reflect (fun d => g (i+d)) w,mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have := mem_range.mp hd
      simp [lagNoise,show i+w-(d+1) = i+(w-1-d) by omega]
    rw [he]
    simp only [lagNoise,ite_true,Nat.cast_succ]
    ring

end OracleCount.PseudoRegular
