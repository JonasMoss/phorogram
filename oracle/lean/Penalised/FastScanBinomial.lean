module
public import Penalised.FastScanSlice
import Mathlib.Tactic

/-! The number of labels in a window of an iid sample. The exceptional
probability is charged once per window, before conditioning on the labels. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanBinomial

open MeasureTheory Real Filter Set ScanSlice

variable {μ : Measure ℝ} {S : Set ℝ} {n k : ℕ} {L m : ℝ}

theorem count_eq_card {A : Finset (Fin n)} {X : Fin n → ℝ} (hx : X ∈ slice S A) :
    count S X = (A.card : ℝ) := by
  classical
  simp [count, Set.indicator, mem_slice.mp hx, Finset.sum_ite_mem]

def Good (L m : ℝ) (k : ℕ) : Prop := |(k : ℝ) - m| ≤ 8 * √(m * log L)

def bad (μ : Measure ℝ) (n : ℕ) (S : Set ℝ) (L : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ A : Finset (Fin n), X ∈ slice S A ∧
    8 * √(mean μ n S * log L) < |(A.card : ℝ) - mean μ n S|}

theorem bad_meas (hS : MeasurableSet S) : MeasurableSet (bad μ n S L) := by
  simp only [bad, ofPred_exists, ofPred_and, ofPred_mem_eq]
  exact MeasurableSet.iUnion fun A =>
    (slice_meas hS A).inter (measurableSet_setOfPred.mpr measurable_const)

theorem good_of_not_bad {A : Finset (Fin n)} {X : Fin n → ℝ}
    (hx : X ∈ slice S A) (hg : X ∉ bad μ n S L) :
    Good L (mean μ n S) A.card :=
  not_lt.mp fun hh => hg ⟨A, hx, hh⟩

theorem Good.bounds (hg : Good L m k) (hL : 1 < L) (hm : 256 * log L ≤ m) :
    m / 2 ≤ k ∧ (k : ℝ) ≤ 3 * m / 2 := by
  have hl := log_pos hL
  have hp : 0 < m := by linarith
  have he : 8 * √(m * log L) ≤ m / 2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [sq_sqrt (mul_nonneg hp.le hl.le), mul_le_mul_of_nonneg_left hm hp.le]
  obtain ⟨ha, hb⟩ := abs_le.mp (le_trans hg he)
  constructor <;> linarith

theorem Good.pos (hg : Good L m k) (hL : 1 < L) (hm : 256 * log L ≤ m) : 0 < k := by
  have ha := (hg.bounds hL hm).1
  have hk : (0 : ℝ) < k := by linarith [log_pos hL]
  exact_mod_cast hk

theorem Good.relative (hg : Good L m k) (hp : 0 < m) :
    |(k : ℝ) / m - 1| ≤ 8 * √(log L / m) := by
  rw [← div_self hp.ne', ← sub_div, abs_div, abs_of_pos hp]
  refine (div_le_div_of_nonneg_right hg hp.le).trans (le_of_eq ?_)
  rw [sqrt_mul hp.le, sqrt_div' _ hp.le]
  have hh := sqrt_pos.mpr hp
  field_simp
  rw [sq_sqrt hp.le, mul_comm]

theorem Good.sqrt_relative (hg : Good L m k) (hp : 0 < m) :
    |√((k : ℝ) / m) - 1| ≤ 8 * √(log L / m) := by
  refine le_trans ?_ (hg.relative hp)
  set x := (k : ℝ) / m
  have hx : 0 ≤ x := by unfold x; positivity
  calc |√x - 1|
    _ ≤ |√x - 1| * |√x + 1| :=
      le_mul_of_one_le_right (abs_nonneg _) (by
        rw [abs_of_nonneg (by positivity)]
        linarith [sqrt_nonneg x])
    _ = _ := by rw [← abs_mul, mul_comm, ← sq_sub_sq, sq_sqrt hx, one_pow]

/-- A simultaneous tail bound over all choices of the labels in the window.
Here `mean μ n S = n * μ.real S`. -/
theorem bad_le [IsProbabilityMeasure μ] (hS : MeasurableSet S)
    (hL : 1 ≤ L) (hm : 256 * log L ≤ mean μ n S) :
    (law μ n).real (bad μ n S L) ≤ 2 / L ^ 6 := by
  have hp : 0 < L := by linarith
  by_cases hs : log L ≤ 1 / 20
  · refine (measureReal_le_one).trans ((one_le_div (by positivity)).mpr ?_)
    have h2 := add_one_le_exp (-log 2)
    rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)] at h2
    apply (log_le_log_iff (pow_pos hp 6) (by norm_num : (0 : ℝ) < 2)).mp
    rw [log_pow]
    norm_num at *
    linarith
  have hl : 0 < log L := by linarith
  have hm' : 0 < mean μ n S := by linarith
  let b := √(24 * log L)
  have hb2 : b ^ 2 = 24 * log L := sq_sqrt (by positivity)
  have hb : 1 ≤ b := by
    have hh : 0 ≤ b := sqrt_nonneg _
    nlinarith
  have ha : b / √(mean μ n S) ≤ 1 / 2 := by
    apply (div_le_iff₀ (sqrt_pos.mpr hm')).mpr
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    nlinarith [sq_sqrt hm'.le]
  obtain ⟨hi, hu⟩ := single hS hm' hb (by norm_num) (by norm_num) ha
  have sub : bad μ n S L ⊆ {X : Fin n → ℝ | 2 ≤ excess μ b S X} := by
    rintro X ⟨A, hx, htail⟩
    have hz : 8 * √(log L) < |score μ S X| := by
      rw [score, count_eq_card hx, abs_div, abs_of_pos (sqrt_pos.mpr hm'),
        lt_div_iff₀ (sqrt_pos.mpr hm')]
      rw [sqrt_mul hm'.le] at htail
      exact lt_of_eq_of_lt (by ring) htail
    change 2 ≤ max (score μ S X ^ 2 - b ^ 2) 0
    refine le_trans ?_ (le_max_left _ _)
    have hz2 : (8 * √(log L)) ^ 2 < |score μ S X| ^ 2 :=
      (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mpr hz
    rw [sq_abs] at hz2
    nlinarith [sq_sqrt hl.le]
  refine (measureReal_mono sub).trans ?_
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  refine (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => le_max_right _ _) hi 2).trans (hu.trans ?_)
  rw [hb2, show -(1 - 1 / 2) * (24 * log L) / 2 = - log (L ^ 6) by
    rw [log_pow]; push_cast; ring, exp_neg, exp_log (pow_pos hp 6)]
  exact le_of_eq (by ring)

end OracleCount.Penalised.Extreme.Fast.ScanBinomial
