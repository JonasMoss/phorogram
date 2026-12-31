module

public import BrownianRange.Upper
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The upper bound C < 0.32509 -/

open Real Set
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open SharpRisk

private def mass : ℝ := ∑ k ∈ Finset.range 20, ac k

private def coef (k : ℕ) : ℝ := if k < 20 then ac k else if k = 20 then π/2 - mass else 0

private theorem coef_nonneg (k : ℕ) : 0 ≤ coef k := by
  unfold coef; split_ifs
  · exact (ac_pos k).le
  · have := cut_one 20
    simp only [cut, one_pow, mul_one] at this
    exact sub_nonneg.2 this
  · exact le_rfl

private theorem coef_arc (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    arcsin x ≤ ∑ k ∈ Finset.range 21, coef k * x^(2*k+1) := by
  refine (arcsin_le 20 h0 h1).trans (le_of_eq ?_)
  have e : cut 20 x = ∑ k ∈ Finset.range 20, coef k * x^(2*k+1) :=
    Finset.sum_congr rfl fun k hk => by simp only [coef, Finset.mem_range.1 hk, ite_true]
  rw [Finset.sum_range_succ (fun k => coef k * x^(2*k+1)) 20, e,
    show coef 20 = π/2 - mass by simp [coef]]
  rfl

private theorem mass_gt : 1.44438 < mass := by
  unfold mass
  norm_num [Finset.sum_range_succ, ac, cof]

private theorem second_lt : ∑ k ∈ Finset.range 20, ac k/(2*k+1)^2 < 1.023296 := by
  norm_num [Finset.sum_range_succ, ac, cof]

/-- **C is smaller than 0.32509.** -/
theorem sharpC_lt : sharpC < (0.32509:ℝ) := by
  have h := upper_bound (b := 0.8669) (by norm_num) coef_nonneg coef_arc
  rw [Finset.sum_range_succ] at h
  have e : ∑ k ∈ Finset.range 20, coef k/(2*(k:ℝ)+1)^2 = ∑ k ∈ Finset.range 20, ac k/(2*k+1)^2 :=
    Finset.sum_congr rfl fun k hk => by simp only [coef, Finset.mem_range.1 hk, ite_true]
  rw [e, show coef 20 = π/2 - mass by simp [coef]] at h
  have h1 := mass_gt
  have h2 := second_lt
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have h3 : ∑ k ∈ Finset.range 20, ac k/(2*(k:ℝ)+1)^2 + (π/2 - mass)/(2*((20:ℕ):ℝ)+1)^2 <
      1.023372 := by
    push_cast; norm_num at *; linarith
  have h4 : 1/(4*π*0.8669^2) ≤ 0.105890 := by
    rw [div_le_iff₀ (by positivity)]
    norm_num at *; linarith
  have h5 : 0 < 1/(4*π*0.8669^2) := by positivity
  have h6 := mul_le_mul_of_nonneg_left h3.le h5.le
  have h7 := mul_le_mul_of_nonneg_right h4 (show (0:ℝ) ≤ 1.023372 by norm_num)
  refine h.trans_lt ((add_le_add_right (h6.trans h7) _).trans_lt ?_)
  norm_num

end OracleCount.BrownianRange
