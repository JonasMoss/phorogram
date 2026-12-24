module

public import HaarRisk.BridgeShift
import Mathlib.Tactic

/-! Each finite tree uses finitely many evaluations of the noise primitive.
The full oracle is measurable by countability, with no balance assumption. -/

noncomputable section
namespace OracleCount.HaarRisk
variable {Ω : Type*} [MeasurableSpace Ω]

public theorem objective_measurable (f : ℝ → ℝ) (m : ℝ) {X : ℝ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (T : Tree) :
    Measurable (fun ω => objective f (fun x => X x ω) m T) := by
  suffices ∀ l r : ℝ, Measurable (fun ω =>
      T.fold (fun _ _ _ => 0) (treeCost f (fun x => X x ω) m) l r) from this 0 1
  induction T with
  | leaf =>
    intro l r
    simp only [Tree.fold,treeCost]
    exact measurable_const.add ((((hX r).sub (hX l)).pow_const 2).div_const _)
  | split t L R ih jh =>
    intro l r
    simp only [Tree.fold,zero_add]
    exact (ih l t).add (jh t r)

public theorem oracle_measurable (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ) (m : ℝ)
    {X : ℝ → Ω → ℝ} (hX : ∀ t, Measurable (X t)) :
    Measurable (fun ω => oracleValue D f (fun x => X x ω) m) := by
  have := dict_countable D 0
  unfold oracleValue
  exact Measurable.iInf fun T => objective_measurable f m hX T.val

end OracleCount.HaarRisk
