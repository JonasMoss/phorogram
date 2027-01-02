module
public import GridCounts.CostPrice
public import GridCounts.CostVisit
public import GridCounts.ConeMinimizer
import Mathlib.Tactic

/-! # The window error with one sample-dependent count factor

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
A cheaper sample price gives a comparison chain for each Gaussian
minimizer. All sample counts used here are covered by one maximum.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {M N g q : ℝ → ℝ} {x y : ℕ → ℝ} {n j k : ℕ}
  {l r a T G α β β₀ H u ω : ℝ}

def StepWindow (n : ℕ) (T G a l r β₀ H K u ω : ℝ) (M N g q : ℝ → ℝ) : Prop :=
  ∀ {β : ℝ} {x : ℕ → ℝ} {k : ℕ}, |β| ≤ β₀ → x 0 = l → x k = r →
    (BestPath (latticeSites a (1/G)) (histogramFee M g (samplePrice n T G β)) x k ∨
      BestPath (latticeSites a (1/G)) (histogramFee N q (samplePrice n T G β)) x k) →
    stepCount (G/T) k ≤ 3*K ∧
      |stepGap n T l r M N g q x k| ≤ H*K*stepRate (G/T) β u ω

theorem StepControl.window {X : Fin n → ℝ} {D : ℝ}
    (h : StepControl n T G l r (β₀+1) H u ω (leftCDF X) N g q)
    (hn : 0 < n) (ht : 0 < T) (hL : 1 ≤ G/T) (hH : 0 ≤ H) (hu : 0 ≤ u) (ho : 0 ≤ ω)
    (hsmall : H*(G/T)*stepRate (G/T) 1 u ω ≤ 1/2) (hlr : l < r)
    (hg : BoundedSlope l r D g)
    (he : EqOn (leftCDF X) (observedMass n (draw n X)) (latticeSites a (1/G))) :
    StepWindow n T G a l r β₀ (3*H) (stepBudget n T G a l r D β₀ X) u ω
      (leftCDF X) N g q := by
  intro β y k hb hyl hyr hy
  have hG := ht.trans_le ((one_le_div ht).mp hL)
  have hβ : |β| ≤ β₀+1 := hb.trans (le_add_of_nonneg_right zero_le_one)
  have hc : stepCount (G/T) k ≤ 3*stepBudget n T G a l r D β₀ X := by
    rcases hy with hs|hz
    · have hk := step_budget_fit hG ht hg hβ hs hyl hyr he
      exact hk.trans (le_mul_of_one_le_left (zero_le_one.trans (step_budget_one hG ht X))
        (by norm_num))
    have hl : l ∈ latticeSites a (1/G) := hyl ▸ hz.mem 0 (Nat.zero_le k)
    have hr : r ∈ latticeSites a (1/G) := hyr ▸ hz.mem k le_rfl
    obtain ⟨x,j,hxl,hxr,hx⟩ := lattice_best_path
      (histogramFee (leftCDF X) g (samplePrice n T G (β-1))) (by positivity) hl hr hlr
    have hα : |β-1| ≤ β₀+1 := (abs_sub _ _).trans (by rw [abs_one]; gcongr)
    exact (h.count hn hL hH hu ho hsmall hb hx hz hxl hxr hyl hyr).trans
      (mul_le_mul_of_nonneg_left (step_budget_fit hG ht hg hα hx hxl hxr he) (by norm_num))
  refine ⟨hc,(h hβ hyl hyr hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hc hH).trans_eq (by ring)) (stepRate_nonneg hL hu ho)

end OracleCount.GridCone
