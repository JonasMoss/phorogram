module
public import GridCounts.LocalWeightL1
import Mathlib.Tactic

/-! # Comparing two tests by reweighting single coordinates

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Match the
tests after reweighting any one of the common observations.
Average over these observations to make the change in each
test's expectation small.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Q : Measure ℝ} [IsProbabilityMeasure Q] {n : ℕ} {J : Finset (Fin n)}
  {w w' : ℝ → ℝ} {m : ℝ}
  {F G : (Fin n → ℝ) → ℝ}

theorem local_weight_error (J : Finset (Fin n))
    (hw : Measurable w) (hw1 : ∀ t, w t ∈ Icc (0:ℝ) 1) (hwμ : (∫ t, w t ∂Q) = m)
    (hF : Measurable F) (hF1 : ∀ X, F X ∈ Icc (0:ℝ) 1) :
    |(∑ i ∈ J, ∫ X, w (X i) * F X ∂iidLaw Q n) - J.card*m*(∫ X, F X ∂iidLaw Q n)| ≤
      √((J.card:ℝ)*m) := by
  let P := iidLaw Q n
  let Z := fun X : Fin n → ℝ => ∑ i ∈ J, w (X i)
  have h2 : MemLp w 2 Q := memLp_of_bounded (.of_forall hw1) hw.aestronglyMeasurable _
  have hW (i : Fin n) : MemLp (fun X => w (X i)) 2 P :=
    h2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => Q) i)
  have hF2 : MemLp F 2 P := memLp_of_bounded (.of_forall hF1) hF.aestronglyMeasurable _
  have hZ : MemLp Z 2 P := memLp_finsetSum _ fun i _ => hW i
  have hZF : Integrable (fun X => Z X * F X) P := hZ.integrable_mul hF2
  have hCF := (hF2.integrable one_le_two).const_mul ((J.card:ℝ)*m)
  have hZC := (hZ.integrable one_le_two).sub (integrable_const ((J.card:ℝ)*m))
  have he : (∑ i ∈ J, ∫ X, w (X i) * F X ∂P) = ∫ X, Z X * F X ∂P := by
    unfold Z
    simp_rw [Finset.sum_mul]
    exact (integral_finsetSum J (f := fun i X => w (X i) * F X)
      (fun i _ => (hW i).integrable_mul hF2)).symm
  rw [he,← integral_const_mul,← integral_sub hZF hCF]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (hZF.sub hCF).abs hZC.abs ?_).trans (local_weight_l1 J hw hw1 hwμ))
  intro X
  change |Z X * F X - J.card*m * F X| ≤ |Z X - J.card*m|
  rw [← sub_mul,abs_mul,abs_of_nonneg (hF1 X).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF1 X).2

theorem local_weight_compare (hJ : J.Nonempty) (hm : 0 < m)
    (hw : Measurable w) (hw1 : ∀ t, w t ∈ Icc (0:ℝ) 1) (hwμ : (∫ t, w t ∂Q) = m)
    (hw' : Measurable w') (hw1' : ∀ t, w' t ∈ Icc (0:ℝ) 1) (hwμ' : (∫ t, w' t ∂Q) = m)
    (hF : Measurable F) (hF1 : ∀ X, F X ∈ Icc (0:ℝ) 1)
    (hG : Measurable G) (hG1 : ∀ X, G X ∈ Icc (0:ℝ) 1)
    (he : ∀ i ∈ J, (∫ X, w (X i) * F X ∂iidLaw Q n) = ∫ X, w' (X i) * G X ∂iidLaw Q n) :
    |(∫ X, F X ∂iidLaw Q n) - ∫ X, G X ∂iidLaw Q n| ≤ 2 / √((J.card:ℝ)*m) := by
  have h1 := local_weight_error J hw hw1 hwμ hF hF1
  have h2 := local_weight_error J hw' hw1' hwμ' hG hG1
  rw [Finset.sum_congr rfl he,abs_sub_comm] at h1
  have hp := mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hJ) : (0:ℝ) < J.card) hm
  rw [← mul_le_mul_iff_right₀ hp,← abs_of_pos hp,← abs_mul,mul_sub,abs_of_pos hp]
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  have hs := sqrt_pos.mpr hp
  field_simp
  rw [sq_sqrt hp.le,one_add_one_eq_two]

end OracleCount.GridCone
