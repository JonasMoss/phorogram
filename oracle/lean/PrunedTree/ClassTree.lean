import PrunedTree.GoodMain
import PrunedTree.ClassCoef

/-! # A good tree for every density of the class

`class_tree`: the cost of a good tree is n^(-rate α b) up to a power of log n, uniformly on the class.
`class_square`: the integral of f² is bounded on the class. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good
open ClassRisk

variable {α b p L : ℝ}

theorem class_square (hα : 0 < α) (hp : 0 < p) (hp2 : p ≤ 2) (hL : 0 < L) (hb : b = 1/p - α) (hb1 : b < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, InClass α p L f → ∫ x in (0:ℝ)..1, f x ^ 2 ≤ C := by
  obtain ⟨D, hD, h⟩ := class_small hα hp hL hb hb1
  set ρ := (2:ℝ)^(-(1-2*b)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hρ2 : 0 < 1-ρ := by linarith
  refine ⟨1 + D^2 * (1-ρ)⁻¹, by positivity, fun f hf => ?_⟩
  refine square_le (class_int hf) (class_sq hf) fun j => ?_
  rw [energy_eq (class_int hf) hf.mass]
  have h1 : ∀ i, level f i ≤ D^2 * ρ^i := fun i => by
    refine (level_le (by positivity) hp hp2 (h f hf i)).trans_eq ?_
    rw [pow_zero, mul_one, mul_pow, hρ, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
    congr 2; push_cast; ring
  calc _ ≤ 1 + ∑ i ∈ range j, D^2 * ρ^i := by gcongr with i; exact h1 i
    _ = 1 + D^2 * ∑ i ∈ range j, ρ^i := by rw [mul_sum]
    _ ≤ _ := by
        gcongr
        rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
        exact (summable_geometric_of_lt_one hρ0.le hρ1).sum_le_tsum _ fun _ _ => by positivity

/-- **Over the class** every density has a good tree, for every n ≥ 3. The constants depend only on α, p and L. -/
theorem class_tree (hα : 0 < α) (hp : 0 < p) (hp2 : p ≤ 2) (hL : 0 < L) (hb : b = 1/p - α) (hb0 : 0 < b)
    (hb1 : b < 1/2) : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ f, InClass α p L f →
      ∃ T, IsTree n T ∧ cost f n T ≤ C * Real.log n ^ k * (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*b)/(1-b))) := by
  obtain ⟨D, hD, h⟩ := class_small hα hp hL hb hb1
  have e : α + b = 1/p := by rw [hb]; ring
  have hab : 1/2 ≤ α + b := by rw [e]; exact one_div_le_one_div_of_le hp hp2
  obtain ⟨C, hC, k, hk⟩ := good_tree hα hb0 hb1 hab hD 0
  refine ⟨C, hC, k, fun n hn f hf => hk n hn f (class_int hf) (class_sq hf) hf.mass ?_⟩
  rw [e, one_div_one_div]; exact h f hf

end OracleCount.PrunedTree.Good
