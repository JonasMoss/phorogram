module
public import GridCounts.LocalShiftFillOne
public import GridCounts.LocalSplice
import Mathlib.Tactic

/-! # The mean absolute change in a sum of pilot scores

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Match each
candidate observation to its own outside filler. On the product
law of the two samples each pair contributes independently.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def fillChange (A : Set ℝ) (Y : ℝ → ℝ) {n : ℕ} (X Z : Fin n → ℝ) : ℝ :=
  (∑ i, Y (splice A X Z i)) - ∑ i, Y (Z i)

theorem fill_change_sum (A : Set ℝ) (Y : ℝ → ℝ) {n : ℕ} (z : Fin n → ℝ × ℝ) :
    fillChange A Y (fun i => (z i).1) (fun i => (z i).2) =
      ∑ i, fillIncrement A Y (z i) := by
  rw [fillChange,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : (z i).1 ∈ A <;> simp [splice,fillIncrement,hi]

theorem fill_change_bound {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set ℝ} {Y : ℝ → ℝ} {B M : ℝ} (ha : MeasurableSet A) (hy : Measurable Y)
    (h : ∀ t ∈ A, |Y t| ≤ B) (hy2 : MemLp Y 2 Q) (hm : (∫ t, Y t ^ 2 ∂Q) ≤ M) (n : ℕ) :
    ∃ c : ℝ, Integrable (fun z => |fillChange A Y z.1 z.2 - c|) ((iidLaw P n).prod (iidLaw Q n)) ∧
      (∫ z, |fillChange A Y z.1 z.2 - c| ∂(iidLaw P n).prod (iidLaw Q n)) ≤
        √((n:ℝ)*P.real A * (2*B^2+2*M)) := by
  obtain ⟨h2,hv⟩ := fill_increment_variance (P := P) ha hy h hy2 hm
  let ν := Measure.pi (fun _ : Fin n => P.prod Q)
  let Z := ∑ i, fun z : Fin n → ℝ × ℝ => fillIncrement A Y (z i)
  have hZ : MemLp Z 2 ν := memLp_finsetSum' _ fun i _ =>
    h2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P.prod Q) i)
  have hs := variance_sum_pi (μ := fun _ : Fin n => P.prod Q)
    (X := fun _ => fillIncrement A Y) fun _ => h2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  obtain ⟨c,hi,he⟩ := local_center_abs hZ
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hmp : MeasurePreserving e ν ((iidLaw P n).prod (iidLaw Q n)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => P) (fun _ => Q)
  let F := fun z : (Fin n → ℝ) × (Fin n → ℝ) => |fillChange A Y z.1 z.2 - c|
  have hF : F ∘ e = fun z => |Z z - c| := by
    funext z
    change |fillChange A Y (fun i => (z i).1) (fun i => (z i).2) - c| = _
    rw [fill_change_sum]
    simp only [Z,Finset.sum_apply]
  refine ⟨c,(hmp.integrable_comp_emb e.measurableEmbedding).mp ?_,?_⟩
  · rw [hF]
    exact hi
  · rw [← hmp.integral_comp e.measurableEmbedding F]
    change (∫ z, (F ∘ e) z ∂ν) ≤ _
    rw [hF]
    refine he.trans (sqrt_le_sqrt ?_)
    rw [mul_assoc]
    exact hs.le.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))

end OracleCount.GridCone
