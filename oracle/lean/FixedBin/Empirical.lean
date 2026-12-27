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

private abbrev Candidate := {q : ℚ // (q : ℝ) ∈ cuts}

private instance : Nonempty Candidate := ⟨⟨1/10, by norm_num [cuts]⟩⟩

private def best (X : Fin n → ℝ) := ⨆ q : Candidate, empirical X q.val

private theorem best_meas : Measurable (best (n := n)) :=
  Measurable.iSup fun q : Candidate => measurable_empirical (measurable_const (a := (q.val : ℝ)))

private theorem candidate_le_best (X : Fin n → ℝ) (q : Candidate) :
    empirical X q.val ≤ best X := by
  refine le_ciSup (f := fun p : Candidate => empirical X p.val) ?_ q
  refine ⟨20, ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨hl, hr⟩ := p.property
  obtain ⟨hu, hv⟩ := leftCDF_mem X p.val
  unfold empirical score
  have h1 : 0 < (p.val : ℝ) := by linarith
  have h2 : 0 < 1 - (p.val : ℝ) := by linarith
  refine le_trans (b := (10:ℝ) + 10) (add_le_add ?_ ?_) (by norm_num)
  · exact (div_le_iff₀ h1).mpr (by nlinarith)
  · exact (div_le_iff₀ h2).mpr (by nlinarith)

/-- Grid rounding from below eventually leaves every sample assignment unchanged.
The lower endpoint itself is already rational. -/
private theorem empirical_le_best (X : Fin n → ℝ) {t : ℝ} (ht : t ∈ cuts) :
    empirical X t ≤ best X := by
  rcases ht.1.eq_or_lt with rfl | hl
  · simpa using candidate_le_best X ⟨1/10, by norm_num [cuts]⟩
  have h0 : 0 < t := by linarith
  have h1 : 0 < 1-t := by linarith [ht.2]
  have ha := GridApprox.left_tendsto h0.le
  have hs : ContinuousAt (score (leftCDF X t)) t := by
    unfold score
    fun_prop (disch := positivity)
  apply le_of_tendsto (hs.tendsto.comp ha)
  filter_upwards [GridApprox.leftCDF_eventually X h0.le,
    ha.eventually_const_lt hl, eventually_gt_atTop 0] with G hG hu hpos
  change score (leftCDF X t) (GridApprox.left G t) ≤ best X
  rw [← hG]
  let q : ℚ := (⌊t * G⌋₊ : ℚ) / G
  have hq : (q : ℝ) = GridApprox.left G t := by simp [q, GridApprox.left]
  have hmem : (q : ℝ) ∈ cuts := hq.symm ▸
    (show GridApprox.left G t ∈ cuts from ⟨hu.le, (GridApprox.left_le hpos h0.le).trans ht.2⟩)
  rw [← hq]
  exact candidate_le_best X ⟨q, hmem⟩

/-- The full empirical supremum is measurable, even though the criterion jumps. -/
theorem measurable_supremum :
    Measurable fun X : Fin n → ℝ => ⨆ t : cuts, empirical X t := by
  have : Nonempty cuts := ⟨⟨1/10, by norm_num [cuts]⟩⟩
  have h (X : Fin n → ℝ) : (⨆ t : cuts, empirical X t) = best X := by
    have hb : BddAbove (range fun t : cuts => empirical X t) := by
      refine ⟨best X, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact empirical_le_best X t.property
    exact le_antisymm (ciSup_le fun t => empirical_le_best X t.property)
      (ciSup_le fun q => le_ciSup hb ⟨q.val, q.property⟩)
  simp_rw [h]
  exact best_meas

/-- Take the first qualifying cut in an enumeration of the rationals. -/
theorem exists_fit (hn : 1 ≤ n) : ∃ T : (Fin n → ℝ) → ℝ, Fits T := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat Candidate
  let u (i : ℕ) : ℝ := (e i).val
  let good (X : Fin n → ℝ) (i : ℕ) := best X ≤ empirical X (u i) + 1 / (n : ℝ)
  have hp (X : Fin n → ℝ) : ∃ i, good X i := by
    by_contra! h
    have hh : best X ≤ best X - 1 / (n : ℝ) := by
      apply ciSup_le
      intro q
      obtain ⟨i, rfl⟩ := he q
      exact le_sub_iff_add_le.mpr (lt_of_not_ge (h i)).le
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have hm : Measurable fun X => Nat.find (hp X) :=
    measurable_find hp fun i => measurableSet_le best_meas
      ((measurable_empirical (measurable_const (a := u i))).add_const _)
  exact ⟨fun X => u (Nat.find (hp X)), (measurable_of_countable u).comp hm,
    fun X => ⟨(e _).property, fun _ ht => (empirical_le_best X ht).trans (Nat.find_spec (hp X))⟩⟩

end OracleCount.FixedBin
