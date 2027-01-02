module

public import PseudoRegular.WindowCorrection
public import PseudoRegular.MenuCoordinate
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open Finset ProbabilityTheory
local notation "γ" => (gaussianReal 0 1)

theorem windowB_update (x : ℝ) (g : ℕ → ℝ) (u : ℝ) {n k : ℕ} (h : n ≤ k) :
    windowB x (Function.update g k u) n = windowB x g n := by
  unfold windowB lagForm
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun d _ => ?_
  have hh := mem_range.mp hi
  simp only [lagNoise, Function.update_of_ne (show i ≠ k by omega),
    Function.update_of_ne (show i-d ≠ k by omega)]

theorem lagForm_update_mean (g : ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) :
    (∫ u, lagForm k f (Function.update g k u) ∂γ) = 0 := by
  have hi : Integrable (fun u => u^2) γ := (memLp_id_gaussianReal 2).integrable_sq
  have hj : Integrable (fun u => u) γ := (memLp_id_gaussianReal 2).integrable (by norm_num)
  have he : (∫ u, u^2 ∂γ) = 1 := by
    have hh := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hh
    simpa using hh
  have h (d : ℕ) (hd : d ∈ range (k+1)) :
      Integrable (fun u => lagNoise (Function.update g k u) k d) γ ∧
      (∫ u, lagNoise (Function.update g k u) k d ∂γ) = 0 := by
    by_cases h0 : d = 0
    · simp only [lagNoise,h0,ite_true,Function.update_self]
      exact ⟨hi.sub (integrable_const _), by rw [integral_sub hi (integrable_const _),he]; simp⟩
    have := mem_range.mp hd
    simp only [lagNoise,h0,ite_false,Function.update_self,
      Function.update_of_ne (show k-d ≠ k by omega)]
    exact ⟨(hj.const_mul _).mul_const _, by rw [integral_mul_const,integral_const_mul]; simp⟩
  unfold lagForm
  rw [integral_finsetSum _ (fun d hd => (h d hd).1.const_mul _)]
  exact sum_eq_zero fun d hd => by rw [integral_const_mul,(h d hd).2,mul_zero]


theorem window_cancel (x : ℝ) (i n : ℕ)
    (hi : Integrable (fun g => (windowB x g (i+n) - windowB x g i)^3 *
      lagForm (i+n) (tent x) g) gaussLaw) :
    (∫ g, (windowB x g (i+n) - windowB x g i)^3 * lagForm (i+n) (tent x) g ∂gaussLaw) = 0 := by
  have h := menu_update_law (i+n)
  rw [← h.integral_comp hi.aestronglyMeasurable,integral_prod _ (h.integrable_comp hi)]
  simp only [Function.comp_apply,windowB_update _ _ _ le_rfl,
    windowB_update _ _ _ (Nat.le_add_right i n),integral_const_mul,lagForm_update_mean,
    mul_zero,integral_zero]

end OracleCount.PseudoRegular
