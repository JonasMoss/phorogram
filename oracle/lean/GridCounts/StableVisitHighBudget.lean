module
public import GridCounts.StableVisitHighFilter
public import GridCounts.StableVisitInnerCount
import Mathlib.Tactic

/-! # Choosing the two tolerances for the height tests

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the fraction of high knots before the relative tolerance on low
returns. The resulting cut and return budgets do not use the height.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local



theorem visit_high_budget {ε F ζ : ℝ} (hε : 0 < ε) (hF : 1 ≤ F) (hz : 0 < ζ) :
    ∃ ρ > (0:ℝ), ρ ≤ ε/64 ∧ ∀ c ≤ ρ, ∀ L ≥ (1:ℝ), ∀ t > (0:ℝ),
      let G := ε/128*L*t
      let E := 5*(ρ*L*t)
      let T := ε*L*t
      T/8 + (2*(3*(G+G/2)+F*(20*(c*t)+2*E)) + (4*F/ζ)*E) ≤ T/4 := by
  let K := 60*F+20*F/ζ
  have hK : 2 ≤ K := by
    have hf := zero_lt_one.trans_le hF
    unfold K
    linarith only [hF,show 0 < 20*F/ζ by positivity]
  have hK' : 0 < K := by linarith
  let ρ := ε/32/K
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hρ,(div_le_iff₀ hK').mpr ?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hK hε.le]
  intro c hc L hL t ht G E T
  have hl : c*t ≤ ρ*L*t :=
    mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right hρ.le hL)) ht.le
  have he : K*(ρ*L*t) = ε/32*L*t := by
    rw [← mul_assoc,← mul_assoc,show K*ρ = ε/32 from mul_div_cancel₀ _ hK'.ne']
  have he' : 20*F/ζ = 5*(4*F/ζ) := by ring
  unfold K at he
  rw [he'] at he
  unfold G E T
  have hp := zero_lt_one.trans_le hL
  linarith only [he,mul_le_mul_of_nonneg_left hl (zero_le_one.trans hF),
    show 0 < ε*L*t by positivity]

end OracleCount.GridCone
