module
public import GridCounts.StableVisitSurplusWindow
import Mathlib.Tactic

/-! # One sign carries half the rate difference

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Select the sign from the deterministic intensity curve before observing
the paths. Allow two count errors and the cost of passing to the cores.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem visit_rate_sign {u h ε : ℝ}
    (hgap : 12*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h)) :
    ∃ σ : ℝ, |σ| = 1 ∧ 6*ε ≤ σ*(bridgeRate u 0 - bridgeRate u (σ*h)) := by
  rw [mul_sub] at hgap
  change 12*ε < bridgeRate u (-h) - bridgeRate u h at hgap
  by_cases hs : 6*ε ≤ bridgeRate u 0 - bridgeRate u h
  · exact ⟨1,abs_one,by simpa using hs⟩
  refine ⟨-1,by norm_num,?_⟩
  rw [neg_one_mul,neg_one_mul]
  linarith only [hgap,hs]

theorem visit_rate_count {u h ε σ t L : ℝ} {j m : ℕ}
    (hε : 0 < ε) (ht : 0 < t) (hL : 1 ≤ L) (hσ : |σ| = 1)
    (hs : 6*ε ≤ σ*(bridgeRate u 0 - bridgeRate u (σ*h)))
    (hx : |(j:ℝ)-bridgeRate u 0*L*t| ≤ ε*L*t)
    (hy : |(m:ℝ)-bridgeRate u (σ*h)*L*t| ≤ ε*L*t) :
    3*ε*L*t + ε*t ≤ σ*((j:ℝ)-m) := by
  have h₀ : 0 < L := zero_lt_one.trans_le hL
  have h₁ (s : ℝ) : σ*s ≤ |s| := (le_abs_self _).trans_eq (by rw [abs_mul,hσ,one_mul])
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs h₀.le) ht.le
  have h₃ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε.le hL) ht.le
  rw [abs_sub_comm] at hx
  linarith only [h₂,h₃,(h₁ _).trans hx,(h₁ _).trans hy]

end OracleCount.GridCone
