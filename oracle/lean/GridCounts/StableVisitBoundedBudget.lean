module
public import GridCounts.StableVisitBoundedCuts
import Mathlib.Tactic

/-! # Fix the relative gap before the minimum length

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two count tests have different tolerances. The coarser one
sets the ratio bound. The finer one pays for each new boundary.
Neither tolerance uses the height threshold.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local



theorem visit_bounded_budget {ε K F : ℝ} (hε : 0 < ε) (hK : 0 < K) (hF : 1 ≤ F) :
    ∃ η > (0:ℝ), ∀ M ≥ (0:ℝ), ∃ ρ > (0:ℝ), ρ ≤ ε/64 ∧
      ∃ P : ℕ, 0 < P ∧ K ≤ ρ*P ∧ ∀ L ≥ (1:ℝ), ∀ t > (0:ℝ),
        let T := ε*L*t
        let b := ρ*L*t
        let e := ε/256*L*t
        let G := e+e/2
        T/8 + 8*G + 2*(13*b)*(16*F*(M+1)) + η/2*(2*(K*t)) + 12*b ≤ T/4 ∧
        T/16 + 2*(3*G+F*(20*(12*b))) ≤ T/8 := by
  let η := ε/64/K
  refine ⟨η,by unfold η; positivity,?_⟩
  intro M hM
  let C := 12+416*F*(M+1)+480*F
  have hf := zero_lt_one.trans_le hF
  have hC : 1 ≤ C := by unfold C; linarith only [hF,mul_nonneg hf.le hM]
  have hC' := zero_lt_one.trans_le hC
  let ρ := ε/64/C
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨P,hP⟩ := exists_nat_gt (K/ρ)
  have hp : 0 < P := Nat.cast_pos.mp ((div_pos hK hρ).trans hP)
  refine ⟨ρ,hρ,div_le_self (by positivity) hC,P,hp,((div_lt_iff₀' hρ).mp hP).le,?_⟩
  intro L hL t ht T b e G
  have hη : η/2*(2*(K*t)) ≤ T/64 := by
    rw [show η/2*(2*(K*t)) = ε/64*t by unfold η; field_simp]
    unfold T
    linarith only [mul_le_mul_of_nonneg_right hL (mul_pos hε ht).le]
  have hb : C*b = T/64 := by
    unfold b T
    rw [← mul_assoc,← mul_assoc,show C*ρ = ε/64 from mul_div_cancel₀ _ hC'.ne']
    ring
  have he : G = 3*T/512 := by unfold G e T; ring
  have hT : 0 ≤ T := by have := zero_lt_one.trans_le hL; unfold T; positivity
  have hbp : 0 < b := by have := zero_lt_one.trans_le hL; unfold b; positivity
  unfold C at hb
  constructor <;> linarith only [hb,hη,he,hT,hbp,mul_pos hf hbp,
    mul_nonneg (mul_pos hf hbp).le hM]

end OracleCount.GridCone
