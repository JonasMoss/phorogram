module
public import GridCounts.LocalShiftVariance
import Mathlib.Tactic

/-! # Concentration of smoothing weights

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Each
coordinate carries a weight in [0,1]. Its variance is at
most its mean. Summing over any fixed set of independent
coordinates controls the expected absolute deviation.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Q : Measure ℝ} [IsProbabilityMeasure Q] {n : ℕ} {J : Finset (Fin n)}
  {w w' : ℝ → ℝ} {m : ℝ}

theorem local_weight_l1 (J : Finset (Fin n))
    (hw : Measurable w) (hw1 : ∀ t, w t ∈ Icc (0:ℝ) 1) (hwμ : (∫ t, w t ∂Q) = m) :
    (∫ X, |(∑ i ∈ J, w (X i)) - J.card*m| ∂iidLaw Q n) ≤ √((J.card:ℝ)*m) := by
  let W := fun (i : Fin n) (X : Fin n → ℝ) => w (X i)
  let P := iidLaw Q n
  have h2 : MemLp w 2 Q := memLp_of_bounded (.of_forall hw1) hw.aestronglyMeasurable _
  have hW (i : Fin n) : MemLp (W i) 2 P :=
    h2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => Q) i)
  have hμ (i : Fin n) : (∫ X, W i X ∂P) = m :=
    (integral_comp_eval (μ := fun _ : Fin n => Q) (i := i) h2.aestronglyMeasurable).trans hwμ
  have hv (i : Fin n) : variance (W i) P ≤ m := by
    refine (variance_le_sub_mul_sub (X := W i) (.of_forall fun X => hw1 (X i)) (hW i).aemeasurable).trans ?_
    rw [hμ]
    nlinarith [sq_nonneg m]
  let Z := fun X => ∑ i ∈ J, W i X
  have hz : MemLp Z 2 P := memLp_finsetSum _ fun i _ => hW i
  have he : (∫ X, Z X ∂P) = J.card*m := by
    unfold Z
    rw [integral_finsetSum J (fun i _ => (hW i).integrable one_le_two)]
    simp only [hμ,Finset.sum_const,nsmul_eq_mul]
  have hvar : variance Z P ≤ J.card*m := by
    have hi := iIndepFun_pi (μ := fun _ : Fin n => Q) (X := fun _ => w) fun _ => h2.aemeasurable
    have heq : Z = ∑ i ∈ J, W i := by ext X; simp [Z]
    rw [heq,IndepFun.variance_sum (fun i _ => hW i) (fun _ _ _ _ h => hi.indepFun h)]
    exact (Finset.sum_le_sum (fun i _ => hv i)).trans_eq (by simp)
  rw [variance_eq_integral hz.aemeasurable,he] at hvar
  have hdev := (hz.sub (memLp_const ((J.card:ℝ)*m))).abs
  have h0 := variance_nonneg |Z - fun _ => (J.card:ℝ)*m| P
  rw [variance_eq_sub hdev] at h0
  simp only [Pi.pow_apply,Pi.abs_apply,Pi.sub_apply,sq_abs] at h0
  exact le_sqrt_of_sq_le ((sub_nonneg.mp h0).trans hvar)

end OracleCount.GridCone
