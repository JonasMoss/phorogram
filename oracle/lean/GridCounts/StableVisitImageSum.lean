module
public import GridCounts.StableVisitOdds
import Mathlib.Tactic

/-! # Comparing a common event to overlapping exchanges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A destination may arise under several exchanges. Charge the number
of possible exchanges when summing the image probabilities. The same
argument applies to unions over a list of choices.
-/

open Real MeasureTheory Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {ι : Type*} [Fintype ι]

theorem visit_image_sum {k : ℕ} {u D K J H κ M : ℝ} {E : Set (Fin k → ℝ)}
    (T : ι → VisitScheme k) (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hE : MeasurableSet E) (h : ∀ i, ∀ v ∈ E, (T i).fits u D K J H κ v)
    (hm : ∀ w, ((univ.filter fun i => w ∈ (T i).swap D '' E).card:ℝ) ≤ M) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    (Fintype.card ι:ℝ)*μ.real E ≤ exp (4*J*κ*(H+κ))*M*μ.real (⋃ i, (T i).swap D '' E) := by
  intro μ
  have hs := sum_le_sum (s:=univ) fun i _ => visit_exchange_probability hu hκ hH hE (h i)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hs
  rw [mul_assoc (exp _)]
  exact hs.trans (mul_le_mul_of_nonneg_left
    (visit_sum_multiplicity μ (fun i => (T i).measurableSet_image D hE) hm) (exp_pos _).le)

theorem visit_menu_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {E B : ι → Set Ω} {A M : ℝ} (hA : 0 ≤ A)
    (hE : ∀ i, μ.real (E i) ≤ A * μ.real (B i)) (hB : ∀ i, MeasurableSet (B i))
    (hm : ∀ v, ((univ.filter fun i => v ∈ B i).card:ℝ) ≤ M) :
    μ.real (⋃ i, E i) ≤ A*M*μ.real (⋃ i, B i) := by
  refine (measureReal_iUnion_fintype_le E).trans ((sum_le_sum fun i _ => hE i).trans ?_)
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (visit_sum_multiplicity μ hB hm) hA

end OracleCount.GridCone
