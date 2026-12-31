module

public import GridCounts.Tree
import Mathlib.Tactic

/-! # Conditioning a local tree estimate on the sample size

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). A statistic
of a region of probability at most one half has a bounded transfer
factor. The region record includes the almost surely constant tie flag.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem region_indep_compl {A : Set ℝ} (hA : MeasurableSet A) (n : ℕ) :
    Indep (regionField A) (regionField Aᶜ) (poissonSample uniformTime n) := by
  let R : Bool → Set ℝ := fun i => if i then A else Aᶜ
  have hm (i : Bool) : MeasurableSet (R i) := by
    cases i
    · exact hA.compl
    · exact hA
  have hd : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (hij rfl).elim
  have hi := (region_indep n hm hd).indep (show true ≠ false by decide)
  simpa only [R, Bool.false_eq_true, ite_true, ite_false] using hi

theorem region_integral_transfer :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ {A : Set ℝ}, MeasurableSet A →
      uniformTime.real A ≤ 1/2 → ∀ f : Batch → ℝ, Measurable[regionField A] f →
      (∀ w, 0 ≤ f w) → Integrable f (poissonSample uniformTime n) →
      Integrable (fun X => f (sampleTimes n X)) (iidLaw linearLaw n) ∧
      (∫ X, f (sampleTimes n X) ∂iidLaw linearLaw n) ≤
        C * ∫ w, f w ∂poissonSample uniformTime n := by
  obtain ⟨C,hC,h⟩ := iid_transfer uniformTime
  refine ⟨C,hC,?_⟩
  intro n hn A hA hp f hf h0 hi
  have hm : Measurable f := hf.mono (region_le hA) le_rfl
  have hpair : Measurable[regionField A] fun w => (f w,countIn A w) :=
    hf.prodMk (region_count hA hA subset_rfl)
  have hind : IndepFun (fun w => (f w,countIn A w)) (countIn Aᶜ)
      (poissonSample uniformTime n) :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (region_indep_compl hA n) (region_count hA.compl hA.compl subset_rfl).comap_le)
      hpair.comap_le
  have hrate : (n:ℝ)/2 ≤ ((n:ℝ≥0)*(uniformTime Aᶜ).toNNReal : ℝ≥0) := by
    rw [NNReal.coe_mul,NNReal.coe_natCast,ENNReal.coe_toNNReal_eq_toReal,
      ← measureReal_def,measureReal_compl hA,probReal_univ]
    nlinarith
  obtain ⟨hi',hbound⟩ := (h n hn).2 f (countIn A) (countIn Aᶜ) _ hm hi h0
    (measurable_countIn hA) (measurable_countIn hA.compl) (ae_of_all _ (size_partition A))
    (countIn_law uniformTime n hA.compl) hrate hind
  constructor
  · have hmap : Integrable f ((iidLaw linearLaw n).map (sampleTimes n)) := by
      rw [sampleTimes_law, integrable_map_measure hm.aestronglyMeasurable
        (measurable_draw _).aemeasurable]
      exact hi'
    exact hmap.comp_measurable (measurable_sampleTimes n)
  · rw [← integral_map (measurable_sampleTimes n).aemeasurable hm.aestronglyMeasurable,
      sampleTimes_law, integral_map (measurable_draw n).aemeasurable hm.aestronglyMeasurable]
    exact hbound

end OracleCount.GridCone
