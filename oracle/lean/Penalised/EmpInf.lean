module
public import Penalised.EmpBound
public import Penalised.RoundLoss
import Mathlib.Tactic

/-! The tilted empirical infimum over all admissible partitions.
Rounding gives a countable family with identical strict sublevel sets. -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

def empValue (f : ℝ → ℝ) (w p q : ℝ) {n : ℕ} (X : Fin n → ℝ) :=
  sInf ((fun B => -lsScore X p B + q * (n * histLoss f X B)) '' {B | Valid w B})

theorem empValue_le {f : ℝ → ℝ} (hf : H1Density f) {n : ℕ} {X : Fin n → ℝ}
    {B : Bins} {w p : ℝ} (hw : 0 < w) (h : Valid w B) (q : ℝ) :
    empValue f w p q X ≤ -lsScore X p B + q * (n * histLoss f X B) := by
  obtain ⟨K,hK⟩ := empirical_bound hf n hw p q
  refine csInf_le ⟨-K, ?_⟩ ⟨B,h,rfl⟩
  rintro _ ⟨C,hC,rfl⟩
  exact (abs_le.mp (hK X C hC)).1

open WidthApprox in
theorem empValue_measurable {f : ℝ → ℝ} (hf : H1Density f) (n : ℕ)
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (p q : ℝ) :
    Measurable (fun X : Fin n → ℝ => empValue f w p q X) := by
  have hu : Valid w {(0,1)} :=
    ⟨(unit_partition (G := 1) (by decide)).free, by simpa using hw'⟩
  let s := range (candidates w) ∩ {B | Valid w B}
  have hc : s.Countable := (countable_range _).mono inter_subset_left
  apply measurable_of_Iio
  intro t
  have he : (fun X : Fin n → ℝ => empValue f w p q X) ⁻¹' Iio t =
      ⋃ B ∈ s, {X : Fin n → ℝ | -lsScore X p B + q * (n * histLoss f X B) < t} := by
    ext X
    simp only [mem_preimage,mem_Iio,mem_iUnion,mem_ofPred_eq]
    constructor
    · intro h
      unfold empValue at h
      obtain ⟨_,⟨B,hB,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt
        (image_nonempty.mpr ⟨_,hu⟩) h
      have ht := (score_tendsto hB hw X p).neg.add
        (((loss_tendsto hf hB hw X).const_mul (n:ℝ)).const_mul q)
      obtain ⟨G,hG,hlt'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_lt_const hlt)).exists
      exact ⟨_, ⟨rounded_mem B w G, (valid hB hw hG).1⟩, hlt'⟩
    · rintro ⟨B,hB,hlt⟩
      exact (empValue_le hf hw hB.2 q).trans_lt hlt
  rw [he]
  exact MeasurableSet.biUnion hc fun B hB => measurableSet_lt
    ((measurable_lsScore n p B).neg.add (measurable_const.mul
      (measurable_const.mul (measurable_histLoss hf n B hB.2.1)))) measurable_const

theorem empValue_int {f : ℝ → ℝ} (hf : H1Density f) (n : ℕ) {w : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1) (p q : ℝ) :
    Integrable (fun X : Fin n → ℝ => empValue f w p q X) (iidLaw (densLaw f) n) := by
  have := hf.prob
  have hu : Valid w {(0,1)} :=
    ⟨(unit_partition (G := 1) (by decide)).free, by simpa using hw'⟩
  obtain ⟨K,hK⟩ := empirical_bound hf n hw p q
  refine (integrable_const K).mono' (empValue_measurable hf n hw hw' p q).aestronglyMeasurable ?_
  filter_upwards with X
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨le_csInf (image_nonempty.mpr ⟨_,hu⟩) ?_,
    (empValue_le hf hw hu q).trans (abs_le.mp (hK X _ hu)).2⟩
  rintro _ ⟨B,hB,rfl⟩
  exact (abs_le.mp (hK X B hB)).1

theorem empValue_secant {f : ℝ → ℝ} (hf : H1Density f) {n : ℕ} {X : Fin n → ℝ}
    {B : Bins} {w p δ : ℝ} (hw : 0 < w) (h : NearMax w δ (lsScore X p) B) (q : ℝ) :
    empValue f w p q X ≤ empValue f w p 0 X + δ + q * (n * histLoss f X B) := by
  apply (empValue_le hf hw h.valid q).trans
  apply add_le_add_left
  apply sub_le_iff_le_add.mp
  refine le_csInf (image_nonempty.mpr ⟨_,h.valid⟩) ?_
  rintro _ ⟨C,hC,rfl⟩
  linarith [h.bound C hC]

end OracleCount.Penalised
