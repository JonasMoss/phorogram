module

public import PseudoRegular.WindowVec
public import PseudoRegular.WindowIndep
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

variable {ι κ : Type*}

/-- The increments on the gaps are independent of all the paths within
the windows. The two families may be indexed separately. -/
theorem window_gap_indep (h : IsBrownianReal W P)
    (a d : ι → ℝ) (b e : κ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ j, 0 ≤ e j)
    (hs : ∀ i j, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i)
    (ht : ∀ i j, i ≠ j → b i + e i ≤ b j ∨ b j + e j ≤ b i)
    (hu : ∀ i j, a i + d i ≤ b j ∨ b j + e j ≤ a i) :
    IndepFun (fun ω i => windowMk h (a i) (d i) ω)
      (fun ω j => windowMk h (b j) (e j) ω 1) P := by
  let l : ι ⊕ κ → ℝ := Sum.elim a b
  let w : ι ⊕ κ → ℝ := Sum.elim d e
  have h0 : ∀ t, 0 ≤ w t := by
    rintro (i|j)
    · exact hd i
    · exact he j
  have h1 : ∀ t u, t ≠ u → l t + w t ≤ l u ∨ l u + w u ≤ l t := by
    rintro (i|i) (j|j) hij
    · exact hs i j fun heq => hij (congrArg Sum.inl heq)
    · exact hu i j
    · exact (hu j i).symm
    · exact ht i j fun heq => hij (congrArg Sum.inr heq)
  have hi := indep_of_sum (windowMk_indep h h0 h1) (fun t => windowMk_meas h (l t) (w t))
  let T := fun x : κ → C(unitInterval, ℝ) => fun j => x j 1
  have hm : Measurable T := Measurable.of_eval fun j =>
    (ContinuousMap.measurable_eval (1 : unitInterval)).comp (measurable_pi_apply j)
  exact hi.comp measurable_id hm

theorem window_gap_law [Fintype κ] (h : IsBrownianReal W P) (b e : κ → ℝ)
    (hb : ∀ j, 0 ≤ b j) (he : ∀ j, 0 ≤ e j)
    (ht : ∀ i j, i ≠ j → b i + e i ≤ b j ∨ b j + e j ≤ b i) :
    P.map (fun ω j => windowMk h (b j) (e j) ω 1) =
      Measure.pi (fun j => gaussianReal 0 (e j).toNNReal) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hi : iIndepFun (fun j ω => windowMk h (b j) (e j) ω 1) P :=
    (windowMk_indep h he ht).comp (fun _ x => x 1) (fun _ => ContinuousMap.measurable_eval _)
  have hm (j : κ) : Measurable (fun ω => windowMk h (b j) (e j) ω 1) :=
    (ContinuousMap.measurable_eval (1 : unitInterval)).comp (windowMk_meas h (b j) (e j))
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j => (hm j).aemeasurable)).mp hi]
  exact congrArg Measure.pi (funext fun j => window_endpoint h (hb j) (he j))

end OracleCount.PseudoRegular
