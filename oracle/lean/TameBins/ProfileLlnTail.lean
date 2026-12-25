module

public import TameBins.ProfileLlnDet
public import TameBins.SparseProbMain
import Mathlib.Tactic

/-!
# The law of large numbers: rare events of a sample

The guards of finitely many sites hold from a distance `s` on, off an event with an exponentially
small probability. A set of places has at most three times the expected number of points, off a
rare event. No point has an integer place.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open OracleCount
open TameBins.Sparse (num)
open TameBins.Sparse.Prob

variable {n : ℕ} {ν : Measure ℝ} {Y : ℝ}

/-- The guards of the site `b` from the distance `s` on. -/
def GuardsAt (Ξ : Set ℝ) (G s b : ℕ) : Prop := ∀ m : ℕ, s ≤ m →
  (num Ξ (Ioc (b - m - 1) b) : ℝ) ≤ 3 / 2 * m + 20 ∧
  (num Ξ (Ioc (b + 2 * G + 1) (b + 2 * G + 1 + m + 1)) : ℝ) ≤ 20 + 2 * m

variable [IsProbabilityMeasure ν]

theorem interval_fail (h : Spread ν n Y) (p : ℝ) (m : ℕ) {θ x : ℝ} (hθ : 1 ≤ θ) :
    (sampleLaw n ν).real {Z | x ≤ num (pts Y Z) (Ioc p (p + m + 1))} ≤
      θ ^ (-x) * Real.exp ((θ - 1) * (m + 1)) := by
  have hI := measurableSet_Ioc (a := p) (b := p + m + 1)
  have hm := m.cast_nonneg (α := ℝ)
  refine (measureReal_mono (s₂ := {Z | x ≤ tally Z (Ioc p (p + m + 1) ∩ Ioo 0 Y)}) fun Z hZ =>
    le_trans (show x ≤ _ from hZ) (Nat.cast_le.2 (num_le Y Z _))).trans ?_
  refine (many_le (hI.inter measurableSet_Ioo) hθ x).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_
    (by linarith))) (by positivity)
  have := h.le hI (show p ≤ p + m + 1 by linarith) Ioc_subset_Icc_self
  linarith

/-- **Guards.** -/
theorem guard_fail (h : Spread ν n Y) (F : Finset ℕ) (G s : ℕ) :
    (sampleLaw n ν).real {Z | ∃ b ∈ F, ¬GuardsAt (pts Y Z) G s b} ≤ F.card * (9 / 10) ^ s := by
  let E₁ (b m : ℕ) : Set (Fin n → ℝ) :=
    {Z | 3 / 2 * (m : ℝ) + 20 ≤ num (pts Y Z) (Ioc (b - m - 1) (b - m - 1 + m + 1))}
  let E₂ (b m : ℕ) : Set (Fin n → ℝ) :=
    {Z | 20 + 2 * (m : ℝ) ≤ num (pts Y Z) (Ioc (b + 2 * G + 1) (b + 2 * G + 1 + m + 1))}
  have h1 : ∀ b m, (sampleLaw n ν).real (E₁ b m) ≤ 1 / 1000 * (9 / 10) ^ m := fun b m =>
    (interval_fail h _ m (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans (bound_left m)
  have h2 : ∀ b m, (sampleLaw n ν).real (E₂ b m) ≤ 1 / 1000 * (9 / 10) ^ m := fun b m =>
    (interval_fail h _ m (by norm_num : (1 : ℝ) ≤ 2)).trans (bound_right m)
  have hsub : {Z | ∃ b ∈ F, ¬GuardsAt (pts Y Z) G s b} ⊆
      ⋃ b ∈ F, ⋃ m ∈ Finset.Ico s (s + n), E₁ b m ∪ E₂ b m := by
    rintro Z ⟨b, hb, hZ⟩
    have hn : ∀ I, (num (pts Y Z) I : ℝ) ≤ n := fun I =>
      Nat.cast_le.2 ((num_le Y Z I).trans (Sparse.Prob.tally_le _ _))
    unfold GuardsAt at hZ
    push Not at hZ
    obtain ⟨m, hm, h3⟩ := hZ
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    simp only [mem_iUnion]
    by_cases h4 : (num (pts Y Z) (Ioc (b - m - 1) b) : ℝ) ≤ 3 / 2 * m + 20
    · have h5 := h3 h4
      refine ⟨b, hb, m, Finset.mem_Ico.2 ⟨hm, ?_⟩, .inr h5.le⟩
      have h6 : (m : ℝ) < n := by linarith [hn (Ioc (b + 2 * G + 1) (b + 2 * G + 1 + m + 1))]
      have : m < n := by exact_mod_cast h6
      omega
    · refine ⟨b, hb, m, Finset.mem_Ico.2 ⟨hm, ?_⟩, .inl ?_⟩
      · have h6 : (m : ℝ) < n := by linarith [hn (Ioc (b - m - 1) b), not_le.1 h4]
        have : m < n := by exact_mod_cast h6
        omega
      · change _ ≤ _
        rw [show (b : ℝ) - m - 1 + m + 1 = b by ring]
        exact (not_le.1 h4).le
  have hgeo : ∑ m ∈ Finset.Ico s (s + n), (9 / 10 : ℝ) ^ m ≤ 10 * (9 / 10) ^ s := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [pow_add, ← Finset.mul_sum, Nat.add_sub_cancel_left]
    have := geom_le (r := 9 / 10) (by norm_num) (by norm_num) n
    norm_num at this
    nlinarith [pow_pos (show (0 : ℝ) < 9 / 10 by norm_num) s]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul F _ ((9 / 10) ^ s) fun b _ => ?_).trans_eq (nsmul_eq_mul _ _)
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun m _ =>
    (measureReal_union_le _ _).trans (add_le_add (h1 b m) (h2 b m))).trans ?_)
  have e : ∑ m ∈ Finset.Ico s (s + n), (1 / 1000 * (9 / 10 : ℝ) ^ m + 1 / 1000 * (9 / 10) ^ m) =
      1 / 500 * ∑ m ∈ Finset.Ico s (s + n), (9 / 10 : ℝ) ^ m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [e]
  linarith [pow_pos (show (0 : ℝ) < 9 / 10 by norm_num) s]

/-- **Few points in a small set of places.** -/
theorem edge_fail (h : Spread ν n Y) {I : Set ℝ} (hI : MeasurableSet I) {l : ℝ}
    (hl : volume.real (I ∩ Ioo 0 Y) ≤ l) :
    (sampleLaw n ν).real {Z | 3 * l ≤ num (pts Y Z) I} ≤ Real.exp (-l) := by
  refine (measureReal_mono (s₂ := {Z | 3 * l ≤ tally Z (I ∩ Ioo 0 Y)}) fun Z hZ =>
    le_trans (show 3 * l ≤ _ from hZ) (Nat.cast_le.2 (num_le Y Z _))).trans ?_
  refine (many_le (hI.inter measurableSet_Ioo) one_le_two (3 * l)).trans ?_
  have hl0 : 0 ≤ l := measureReal_nonneg.trans hl
  rw [h.real hI]
  have h1 : (2 : ℝ) ^ (-(3 * l)) = Real.exp (-(3 * Real.log 2) * l) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
  rw [h1, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [Real.log_two_gt_d9]

/-- No point has an integer place. -/
theorem integer_fail (hn : 0 < n) (h : Spread ν n Y) :
    (sampleLaw n ν).real {Z | ¬∀ ξ ∈ pts Y Z, ∀ j : ℕ, ξ ≠ j} = 0 := by
  set N : Set ℝ := range (Nat.cast : ℕ → ℝ) ∩ Ioo 0 Y with hN
  have hNm : MeasurableSet N := (countable_range _).measurableSet.inter measurableSet_Ioo
  have h0 : ν N = 0 := by
    have h1 := h N inter_subset_right hNm
    rw [((countable_range (Nat.cast : ℕ → ℝ)).mono inter_subset_left).measure_zero volume] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by simpa using hn.ne')
  have h2 : ∀ᵐ Z ∂sampleLaw n ν, ∀ i, Z i ∉ N := ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 h0)
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
  left
  refine measure_mono_null ?_ (ae_iff.1 h2)
  intro Z hZ hZ'
  refine hZ ?_
  rintro _ ⟨⟨i, rfl⟩, h3⟩ j hj
  exact hZ' i ⟨⟨j, hj.symm⟩, h3⟩

end TameBins.Profile.Lln
