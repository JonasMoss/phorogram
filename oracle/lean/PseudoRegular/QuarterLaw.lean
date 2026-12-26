module

public import PseudoRegular.WindowOverlap
public import PseudoRegular.WindowVec
public import PseudoRegular.BrownianSegments
public import PseudoRegular.SegmentMoment
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {n : ℕ} {a d b : Fin n → ℝ}

theorem window_quarter_law (h : IsBrownianReal W P)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) (hs : ∀ i j, i < j → a i + d i < a j)
    (hb : ∀ i, a i ≤ b i ∧ b i + d i/4 ≤ a i + d i) :
    P.map (windowVec h b (fun i => d i/4)) =
      P.map fun ω => (1/2:ℝ) • windowVec h a d ω := by
  have hi := windowMk_indep (a := a) h (fun i => (hd i).le) (fun i j hij => by
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact .inl (hs _ _ h1).le
    exact .inr (hs _ _ h1).le)
  have hj := windowMk_indep (a := b) (d := fun i => d i/4) h (fun i => by
    exact div_nonneg (hd i).le (by norm_num)) (fun i j hij => by
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact .inl ((hb i).2.trans ((hs i j h1).le.trans (hb j).1))
    exact .inr ((hb j).2.trans ((hs j i h1).le.trans (hb i).1)))
  let f := fun x : C(unitInterval, ℝ) => (1/2:ℝ) • x
  have hf : Measurable f := by unfold f; fun_prop
  have hi' := hi.comp (fun _ => f) (fun _ => hf)
  refine (hj.map_fun_eq_pi_map (fun i => (windowMk_meas h _ _).aemeasurable)).trans
    (Eq.trans ?_ (hi'.map_fun_eq_pi_map (fun i =>
      (hf.comp (windowMk_meas h _ _)).aemeasurable)).symm)
  congr 1
  funext i
  have hp := hd i
  rw [← Measure.map_map hf (windowMk_meas h _ _), windowMk_law h (ha i).le hp,
    windowMk_law h ((ha i).le.trans (hb i).1) (by positivity),
    Measure.map_map hf (by fun_prop)]
  congr 1
  funext x
  simp [f,Real.sqrt_div hp.le,smul_smul,show Real.sqrt 4 = 2 by norm_num]
  ring_nf

end OracleCount.PseudoRegular
