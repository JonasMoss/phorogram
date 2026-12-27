module

public import FixedBin.Basic
public import Count.ApproxGrid
import Mathlib.Tactic

/-! The empirical fit of oracle/note/fixed-bin/README.md, “First theorem to aim for”.
Round from the left so that repeated observations at a cut stay in the right bin. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

variable {n : ℕ}

def empirical (X : Fin n → ℝ) (t : ℝ) := score (leftCDF X t) t

def fittedHeights (X : Fin n → ℝ) (t : ℝ) := heights (leftCDF X t) t

/-- Near optimality over every real cut in the fixed interval. -/
def Fits (T : (Fin n → ℝ) → ℝ) : Prop :=
  Measurable T ∧ ∀ X, T X ∈ cuts ∧ ∀ t ∈ cuts, empirical X t ≤ empirical X (T X) + 1 / (n : ℝ)

theorem leftCDF_mem (X : Fin n → ℝ) (t : ℝ) : leftCDF X t ∈ Icc (0 : ℝ) 1 := by
  unfold leftCDF
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => by split <;> norm_num) (Nat.cast_nonneg _)
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)), one_mul]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split <;> norm_num
      _ = n := by simp

variable {T : (Fin n → ℝ) → ℝ}

theorem measurable_leftCDF (hT : Measurable T) :
    Measurable fun X => leftCDF X (T X) := by
  unfold leftCDF
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun i _ => ?_) _
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) hT)
    measurable_const measurable_const

theorem measurable_empirical (hT : Measurable T) :
    Measurable fun X => empirical X (T X) := by
  have := measurable_leftCDF hT
  unfold empirical score
  fun_prop

theorem measurable_fittedHeights (hT : Measurable T) :
    Measurable fun X => fittedHeights X (T X) := by
  have := measurable_leftCDF hT
  unfold fittedHeights heights
  fun_prop

variable {w : ℝ}

/-- Clamping includes both endpoints, even when the floor is irrational. -/
private def candidate (w : ℝ) (q : ℚ) := max w (min q (1-w))

private theorem candidate_mem (hw' : w ≤ 1/2) (q : ℚ) :
    candidate w q ∈ Icc w (1-w) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private def best (w : ℝ) (X : Fin n → ℝ) := ⨆ q : ℚ, empirical X (candidate w q)

private theorem best_meas : Measurable (best (n := n) w) :=
  Measurable.iSup fun q => measurable_empirical (measurable_const (a := candidate w q))

private theorem candidate_le_best (hw : 0 < w) (hw' : w ≤ 1/2) (X : Fin n → ℝ) (q : ℚ) :
    empirical X (candidate w q) ≤ best w X := by
  refine le_ciSup (f := fun p : ℚ => empirical X (candidate w p)) ?_ q
  refine ⟨1/w + 1/w, ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨hl, hr⟩ := candidate_mem hw' p
  obtain ⟨hu, hv⟩ := leftCDF_mem X (candidate w p)
  unfold empirical score
  exact add_le_add (div_le_div₀ zero_le_one (by nlinarith) hw hl)
    (div_le_div₀ zero_le_one (by nlinarith) hw (by linarith))

/-- Grid rounding from below eventually leaves every sample assignment unchanged.
The lower endpoint is included by clamping zero. -/
private theorem empirical_le_best (hw : 0 < w) (hw' : w ≤ 1/2)
    (X : Fin n → ℝ) {t : ℝ} (ht : t ∈ Icc w (1-w)) :
    empirical X t ≤ best w X := by
  rcases ht.1.eq_or_lt with rfl | hl
  · simpa only [candidate, Rat.cast_zero, max_eq_left ((min_le_left _ _).trans hw.le)]
      using candidate_le_best hw hw' X 0
  have h0 : 0 < t := hw.trans hl
  have h1 : 0 < 1-t := by linarith [ht.2]
  have ha := GridApprox.left_tendsto h0.le
  have hs : ContinuousAt (score (leftCDF X t)) t := by
    unfold score
    fun_prop (disch := positivity)
  apply le_of_tendsto (hs.tendsto.comp ha)
  filter_upwards [GridApprox.leftCDF_eventually X h0.le,
    ha.eventually_const_lt hl, eventually_gt_atTop 0] with G hG hu hpos
  change score (leftCDF X t) (GridApprox.left G t) ≤ best w X
  rw [← hG]
  let q : ℚ := (⌊t * G⌋₊ : ℚ) / G
  have hq : (q : ℝ) = GridApprox.left G t := by simp [q, GridApprox.left]
  have he : candidate w q = GridApprox.left G t := by
    rw [candidate, hq, min_eq_left ((GridApprox.left_le hpos h0.le).trans ht.2),
      max_eq_right hu.le]
  rw [← he]
  exact candidate_le_best hw hw' X q

/-- The full empirical supremum is measurable, even though the criterion jumps. -/
theorem measurable_supremum_on (hw : 0 < w) (hw' : w ≤ 1/2) :
    Measurable fun X : Fin n → ℝ => ⨆ t : Icc w (1-w), empirical X t := by
  have : Nonempty (Icc w (1-w)) := ⟨⟨w, le_rfl, by linarith⟩⟩
  have h (X : Fin n → ℝ) : (⨆ t : Icc w (1-w), empirical X t) = best w X := by
    have hb : BddAbove (range fun t : Icc w (1-w) => empirical X t) := by
      refine ⟨best w X, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact empirical_le_best hw hw' X t.property
    exact le_antisymm (ciSup_le fun t => empirical_le_best hw hw' X t.property)
      (ciSup_le fun q => le_ciSup hb ⟨_, candidate_mem hw' q⟩)
  simp_rw [h]
  exact best_meas

theorem measurable_supremum :
    Measurable fun X : Fin n → ℝ => ⨆ t : cuts, empirical X t := by
  rw [show cuts = Icc (1/10 : ℝ) (1 - 1/10) by norm_num [cuts]]
  exact measurable_supremum_on (by norm_num) (by norm_num)

/-- Take the first qualifying cut in an enumeration of the clamped rationals. -/
theorem exists_fit_interval (hw : 0 < w) (hw' : w ≤ 1/2) {δ : ℝ} (hd : 0 < δ) :
    ∃ T : (Fin n → ℝ) → ℝ, Measurable T ∧ ∀ X, T X ∈ Icc w (1-w) ∧
      ∀ t ∈ Icc w (1-w), empirical X t ≤ empirical X (T X) + δ := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let u (i : ℕ) : ℝ := candidate w (e i)
  let good (X : Fin n → ℝ) (i : ℕ) := best w X ≤ empirical X (u i) + δ
  have hp (X : Fin n → ℝ) : ∃ i, good X i := by
    by_contra! h
    have hh : best w X ≤ best w X - δ := by
      apply ciSup_le
      intro q
      obtain ⟨i, rfl⟩ := he q
      exact le_sub_iff_add_le.mpr (lt_of_not_ge (h i)).le
    linarith
  have hm : Measurable fun X => Nat.find (hp X) :=
    measurable_find hp fun i => measurableSet_le best_meas
      ((measurable_empirical (measurable_const (a := u i))).add_const _)
  exact ⟨fun X => u (Nat.find (hp X)), (measurable_of_countable u).comp hm,
    fun X => ⟨candidate_mem hw' _,
      fun _ ht => (empirical_le_best hw hw' X ht).trans (Nat.find_spec (hp X))⟩⟩

theorem exists_fit (hn : 1 ≤ n) : ∃ T : (Fin n → ℝ) → ℝ, Fits T := by
  simpa only [Fits, cuts, show 1 - (1/10:ℝ) = 9/10 by norm_num] using
    exists_fit_interval (n := n) (w := 1/10) (δ := 1/(n:ℝ))
      (by norm_num) (by norm_num) (by positivity)

end OracleCount.FixedBin
