module
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Centering a window statistic at a fixed score

For oracle/notes/ratio-one-general.md, §5, Step 4.
The subtracted mean uses the path marginal at the displayed score.
The score need not be independent of the actual path.
-/

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {α : Type*} [MeasurableSpace α] (P : Measure α) {F : α × ℝ → ℝ} {K : ℝ}

def centered (P : Measure α) (F : α × ℝ → ℝ) (z : α × ℝ) : ℝ :=
  F z - ∫ v, F (v,z.2) ∂P

theorem measurable_centered [SFinite P] (hm : Measurable F) :
    Measurable (centered P F) :=
  hm.sub ((hm.stronglyMeasurable.integral_prod_left' (μ := P)).measurable.comp measurable_snd)

variable [IsProbabilityMeasure P]

theorem integrable_score_slice (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hb : ∀ z, F z ≤ K) (s : ℝ) : Integrable (fun v => F (v,s)) P := by
  refine (integrable_const K).mono'
    (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  exact .of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]; exact hb _

theorem abs_centered_le (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hb : ∀ z, F z ≤ K) (z : α × ℝ) : |centered P F z| ≤ K := by
  have hi := integrable_score_slice P hm hn hb z.2
  have h₀ : 0 ≤ ∫ v, F (v,z.2) ∂P := integral_nonneg fun v => hn _
  have h₁ : (∫ v, F (v,z.2) ∂P) ≤ K :=
    (integral_mono hi (integrable_const K) (fun v => hb _)).trans_eq (by simp)
  rw [centered,abs_le]
  constructor <;> linarith [hn z, hb z]

theorem integrable_centered (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hb : ∀ z, F z ≤ K) (Q : Measure (α × ℝ)) [IsFiniteMeasure Q] :
    Integrable (centered P F) Q := by
  refine (integrable_const K).mono' (measurable_centered P hm).aestronglyMeasurable ?_
  exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_centered_le P hm hn hb z

theorem integral_centered (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hb : ∀ z, F z ≤ K) (s : ℝ) :
    (∫ v, centered P F (v,s) ∂P) = 0 := by
  simp only [centered]
  rw [integral_sub (integrable_score_slice P hm hn hb s) (integrable_const _)]
  simp

theorem integral_centered_snd {β : Type*} [MeasurableSpace β]
    (J : Measure (β × α)) [IsProbabilityMeasure J] (hm : Measurable F)
    (hn : ∀ z, 0 ≤ F z) (hb : ∀ z, F z ≤ K) (s : ℝ) :
    (∫ v, centered J.snd F (v.2,s) ∂J) = 0 := by
  have h := integral_centered J.snd hm hn hb s
  have hm' : Measurable (fun v => centered J.snd F (v,s)) :=
    (measurable_centered _ hm).comp (measurable_id.prodMk measurable_const)
  exact (integral_map (μ := J) measurable_snd.aemeasurable hm'.aestronglyMeasurable).symm.trans h

end OracleCount.GridCone
