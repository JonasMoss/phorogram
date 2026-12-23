module

public import AlmostSure.Basic
public import Count.Blocks
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-! # Hoeffding's inequality for functions of disjoint intervals

In the Poisson model the restrictions to disjoint intervals are independent. So bounded functions
of them satisfy Hoeffding's inequality. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {z : ℕ → ℝ} {Y : ℕ → Batch → ℝ} {R : ℕ → ℝ}

theorem region_measurable {a b : ℝ} {φ : Batch → ℝ} (h : Measurable[regionField a b] φ) :
    Measurable φ :=
  h.mono (measurable_iff_comap_le.mp (Measurable.of_eval fun S => measurable_countIn S.2.1)) le_rfl

/-- Functions of disjoint intervals are independent in the Poisson model. -/
theorem region_indep (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) (hz : Monotone z)
    (hm : ∀ J, Measurable[regionField (z J) (z (J+1))] (Y J)) :
    iIndepFun Y (poissonSample μ r) := by
  classical
  let S (J : ℕ) (T : Set ℝ) : Set ℝ := if MeasurableSet T ∧ T ⊆ Ico (z J) (z (J+1)) then T else ∅
  have h1 := independent_regions μ r (A := fun J => Ico (z J) (z (J+1))) (S := S)
    (fun i j hij => ?_) (fun J T => ?_) (fun J T => ?_)
  · refine iIndep_of_iIndep_of_le h1.iIndep fun J => ?_
    refine (hm J).comap_le.trans ?_
    refine measurable_iff_comap_le.mp ?_
    let _ : MeasurableSpace Batch :=
      MeasurableSpace.comap (fun w T => countIn (S J T) w) inferInstance
    refine Measurable.of_eval fun T => ?_
    have h2 : (fun w => countIn T.1 w) = fun w => countIn (S J T.1) w := by
      simp only [S, ite_eq_left T.2]
    rw [h2]
    exact (measurable_pi_apply T.1).comp
      (comap_measurable (fun (w : Batch) (T : Set ℝ) => countIn (S J T) w))
  · refine disjoint_left.mpr fun x hx hx' => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hx.2.not_ge ((hz h).trans hx'.1)
    · exact hx'.2.not_ge ((hz h).trans hx.1)
  · simp only [S]; split_ifs with h
    · exact h.1
    · exact .empty
  · simp only [S]; split_ifs with h
    · exact h.2
    · exact empty_subset _

/-- **Hoeffding's inequality for the blocks.** Here V is any positive bound for the sum of the
squares. -/
theorem region_hoeffding (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) (hz : Monotone z)
    (hm : ∀ J, Measurable[regionField (z J) (z (J+1))] (Y J)) (hY : ∀ J w, |Y J w| ≤ R J)
    (G : Finset ℕ) {V : ℝ} (hV : ∑ J ∈ G, R J ^ 2 ≤ V) {t : ℝ} (ht : 0 ≤ t) :
    (poissonSample μ r).real {w | t ≤ |∑ J ∈ G, Y J w -
      ∑ J ∈ G, ∫ w', Y J w' ∂poissonSample μ r|} ≤ 2 * Real.exp (-t^2/(2*V)) := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun J _ => sq_nonneg _).trans hV
  have hR (J) : 0 ≤ R J := (abs_nonneg _).trans (hY J ⟨0, Fin.elim0⟩)
  -- one side, for Y and for -Y
  have key (Z : ℕ → Batch → ℝ) (hZm : ∀ J, Measurable[regionField (z J) (z (J+1))] (Z J))
      (hZ : ∀ J w, |Z J w| ≤ R J) : (poissonSample μ r).real {w | t ≤ ∑ J ∈ G, (Z J w -
        ∫ w', Z J w' ∂poissonSample μ r)} ≤ Real.exp (-t^2/(2*V)) := by
    have h1 : iIndepFun (fun J w => Z J w - ∫ w', Z J w' ∂poissonSample μ r) (poissonSample μ r) :=
      (region_indep μ r hz hZm).comp (fun J x => x - ∫ w', Z J w' ∂poissonSample μ r)
        fun J => measurable_id.sub_const _
    have h2 (J) (_ : J ∈ G) := hasSubgaussianMGF_of_mem_Icc (μ := poissonSample μ r)
      (region_measurable (hZm J)).aemeasurable (Eventually.of_forall fun w => abs_le.mp (hZ J w))
    have h3 := HasSubgaussianMGF.sum_of_iIndepFun h1 h2
    have h4 : HasSubgaussianMGF (fun w => ∑ J ∈ G, (Z J w - ∫ w', Z J w' ∂poissonSample μ r))
        ⟨V, hV0⟩ (poissonSample μ r) := by
      refine ⟨h3.1, fun s => (h3.2 s).trans (Real.exp_le_exp.mpr ?_)⟩
      have h5 : ((∑ J ∈ G, (‖R J - -R J‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤ V := by
        refine le_of_eq_of_le ?_ hV
        push_cast
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Real.norm_of_nonneg (by linarith [hR J])]; ring
      change _ ≤ V * s^2 / 2
      gcongr
    exact h4.measure_ge_le ht
  have k1 := key Y hm hY
  have k2 := key (fun J w => -Y J w) (fun J => (hm J).neg)
    (fun J w => by rw [abs_neg]; exact hY J w)
  simp only [integral_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at k1 k2
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add k1 k2).trans_eq (two_mul _).symm))
  refine measureReal_mono fun w hw => ?_
  rcases le_abs.mp (mem_ofPred.mp hw) with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    simp only [mem_ofPred]; linarith

end OracleCount.AlmostSure
