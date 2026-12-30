module
public import Patterns.ContrastThirds
import Mathlib.Tactic

/-! # Bounds for the excess split noise

See oracle/notes/split-patterns.md, §4.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory ProbabilityTheory Filter Set Real HaarRisk
open scoped NNReal Topology

theorem excess_int (Q : Pattern) (b : ℝ) :
    Integrable (fun w => max 0 (contrast Q w - b)) pathLaw :=
  (integrable_const (0:ℝ)).sup (((contrast_stats Q).1.integrable one_le_two).sub (integrable_const _))

theorem saving_int (Q : Pattern) (b : ℝ) :
    Integrable (fun w => max 0 (b - contrast Q w)) pathLaw :=
  (integrable_const (0:ℝ)).sup ((integrable_const _).sub ((contrast_stats Q).1.integrable one_le_two))

theorem balance (Q : Pattern) (b : ℝ) :
    excess Q b = saving Q b + (Q.k - (1:ℝ)) - b := by
  obtain ⟨hm,he,_,_⟩ := contrast_stats Q
  rw [excess,saving,← he,← integral_add (saving_int Q b) (hm.integrable one_le_two)]
  have hb : b = ∫ _ : W, b ∂pathLaw := by simp
  conv_rhs => rhs; rw [hb]
  have hi : Integrable (fun w => max 0 (b - contrast Q w) + contrast Q w) pathLaw :=
    (saving_int Q b).add (hm.integrable one_le_two)
  rw [← integral_sub hi (integrable_const _)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  cases le_total (contrast Q w) b with
  | inl h => rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
  | inr h => rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring

/-- Majorize the positive part by a square touching both linear pieces.
The parameter a moves the point of contact. -/
theorem excess_bound (Q : Pattern) (b a : ℝ) :
    4*(b - (Q.k - (1:ℝ)) + a) * excess Q b ≤ 2*(Q.k - (1:ℝ)) + a^2 := by
  obtain ⟨hm,he,hv,_⟩ := contrast_stats Q
  let m : ℝ := Q.k - (1:ℝ)
  have hs : MemLp (fun w => contrast Q w - (m-a)) 2 pathLaw := hm.sub (memLp_const (m-a))
  have var : Var[fun w => contrast Q w - (m-a); pathLaw] = 2*m := by
    rw [variance_sub_const]
    exact hv
    exact hm.aestronglyMeasurable
  have mean : (∫ w, (contrast Q w - (m-a)) ∂pathLaw) = a := by
    rw [integral_sub (hm.integrable one_le_two) (integrable_const _),he]
    simp [m]
  have eq : (∫ w, (contrast Q w - (m-a))^2 ∂pathLaw) = 2*m+a^2 := by
    rw [variance_eq_sub hs,mean] at var
    exact sub_eq_iff_eq_add.mp var
  unfold excess
  rw [← integral_const_mul,← eq]
  refine integral_mono ((excess_int Q b).const_mul _) hs.integrable_sq fun w => ?_
  change 4*(b-m+a) * max 0 (contrast Q w-b) ≤ (contrast Q w - (m-a))^2
  rcases le_total (contrast Q w-b) 0 with le|le
  · rw [max_eq_left le,mul_zero]
    exact sq_nonneg _
  rw [max_eq_right le]
  nlinarith only [sq_nonneg (contrast Q w - 2*b + m - a)]

#print axioms excess_bound

end OracleCount.Patterns.Equal
