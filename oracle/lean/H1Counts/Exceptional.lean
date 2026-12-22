module

public import H1Counts.Weighted
public import H1Counts.Reverse
public import Count.Crossing

/-! Few jumps cross a small curve during a prescribed small set of times.
Let A and A' be the shifted sign tests before the jump, run forward and
backward. At a jump at most one of them is one, at a robust crossing both
vanish, and between jumps at least one of them is one. The compensated sum
of 1 - A - A' over the set therefore bounds the number of crossings there.
Each term is close to a test against a constant, which has small variance. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {ε β : ℝ} {s : Finset ℝ} {D : Set ℝ} {u v v' : ℝ → ℝ}

abbrev ind (D : Set ℝ) : ℝ → ℝ := D.indicator 1

theorem ind_nonneg (D : Set ℝ) (t : ℝ) : 0 ≤ ind D t := by
  by_cases h : t ∈ D <;> simp [ind, h]

theorem Weight.reflect {χ : ℝ → ℝ} (h : Weight χ) : Weight (fun t => χ (1-t)) := by
  refine ⟨fun t => h.bound _, ?_⟩
  refine (h.breaks.image (fun t => 1 - t)).mono ?_
  intro t ht
  refine ⟨1 - t, fun hc => ht ?_, by ring⟩
  exact ContinuousAt.comp (f := fun t : ℝ => 1 - t) hc (by fun_prop)

theorem realization_reflect (s : Finset ℝ) (H : ℝ → ℝ) :
    realization ε (reflect s) (fun t => H (1-t)) = realization ε s H := by
  unfold realization
  rw [reflect_sum, intervalIntegral.integral_comp_sub_left (fun x => H x) 1]
  simp

/-- The deterministic comparison behind the exceptional crossing bound. -/
theorem crossings_in_le (he : 0 < ε) (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) (hD : Weight (ind D))
    (hv : ∀ t ∈ Icc (0:ℝ) 1, |u t - v t| ≤ β*ε/4)
    (hv' : ∀ t ∈ Icc (0:ℝ) 1, |(preState ε s 1 - u (1-t)) - v' t| ≤ β*ε/4)
    (hi : IntervalIntegrable (fun t => if -(β*ε/2) < preState ε s t - v t then (1:ℝ) else 0)
      volume 0 1)
    (hi' : IntervalIntegrable (fun t => if -(β*ε/2) < preState ε (reflect s) t - v' t
      then (1:ℝ) else 0) volume 0 1) :
    ε * (((crossings ε β s u).filter (· ∈ D)).card : ℝ) ≤
      realization ε s (ind D) -
      realization ε s (fun t => ind D t * if -(β*ε/2) < preState ε s t - v t then 1 else 0) -
      realization ε (reflect s) (fun t => ind D (1-t) *
        if -(β*ε/2) < preState ε (reflect s) t - v' t then 1 else 0) := by
  let A (t : ℝ) : ℝ := if -(β*ε/2) < preState ε s t - v t then 1 else 0
  let A' (t : ℝ) : ℝ := if -(β*ε/2) < preState ε (reflect s) (1-t) - v' (1-t) then 1 else 0
  have hbe : 0 < β*ε := by positivity
  have hbe' : β*ε ≤ ε/2 := by nlinarith
  have hA' : realization ε (reflect s) (fun t => ind D (1-t) *
        if -(β*ε/2) < preState ε (reflect s) t - v' t then 1 else 0) =
      realization ε s (fun t => ind D t * A' t) := by
    rw [← realization_reflect s]
    simp [A']
  have hiA' : IntervalIntegrable A' volume 0 1 := by
    have := hi'.comp_sub_left 1
    simpa [A'] using this.symm
  have hi1 : IntervalIntegrable (ind D) volume 0 1 := by
    simpa using hD.integrable (H := fun _ => 1) intervalIntegrable_const
  have hs1 : realization ε s (ind D) - realization ε s (fun t => ind D t * A t) -
      realization ε s (fun t => ind D t * A' t) =
      realization ε s (fun t => ind D t * (1 - A t - A' t)) := by
    rw [← realization_sub hi1 (hD.integrable hi),
      ← realization_sub (hi1.sub (hD.integrable hi)) (hD.integrable hiA')]
    congr 1; funext t; ring
  change _ ≤ realization ε s (ind D) - realization ε s (fun t => ind D t * A t) - _
  rw [hA', hs1]
  have hback (t : ℝ) : preState ε (reflect s) (1-t) = preState ε s 1 - postState ε s t :=
    preState_reflect hs t
  have hint : (∫ t in (0:ℝ)..1, ind D t * (1 - A t - A' t)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_nonpos_of_ae_restrict
    have hn : ∀ᵐ t ∂volume, t ∉ (s : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp ((Finset.finite_toSet s).measure_zero volume)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with t ht hts
    change ind D t * (1 - A t - A' t) ≤ 0
    refine mul_nonpos_of_nonneg_of_nonpos (ind_nonneg D t) ?_
    have hp : postState ε s t = preState ε s t := by
      rw [postState_eq, ite_eq_right (by simpa using hts), add_zero]
    have h1 := abs_le.mp (hv t ⟨ht.1.le, ht.2⟩)
    have h2 := abs_le.mp (hv' (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    rw [show 1 - (1-t) = t by ring] at h2
    simp only [A, A', hback, hp]
    split_ifs with h3 h4 h4
    · norm_num
    · norm_num
    · norm_num
    · exfalso; linarith [h1.1, h1.2, h2.1, h2.2]
  have hsum : ε * (((crossings ε β s u).filter (· ∈ D)).card : ℝ) ≤
      ε * ∑ t ∈ s, ind D t * (1 - A t - A' t) := by
    refine mul_le_mul_of_nonneg_left ?_ he.le
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    have hsub : (crossings ε β s u).filter (· ∈ D) ⊆ s :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have key (t : ℝ) (ht : t ∈ s) := abs_le.mp (hv t (Ico_subset_Icc_self (hs t ht)))
    have key' (t : ℝ) (ht : t ∈ s) := abs_le.mp (hv' (1-t)
      ⟨by linarith [(hs t ht).2], by linarith [(hs t ht).1]⟩)
    have hpo (t : ℝ) (ht : t ∈ s) : postState ε s t = preState ε s t + ε := by
      rw [postState_eq, ite_eq_left ht]
    refine (Finset.sum_le_sum fun t ht => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t ht _ => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
      obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.mp h1
      have k1 := key t h3
      have k2 := key' t h3
      rw [show 1 - (1-t) = t by ring] at k2
      simp only [A, A', hback]
      rw [ite_eq_right (by linarith [k1.1, k1.2]), ite_eq_right (by linarith [k2.1, k2.2])]
      simp [ind, h2]
    · refine mul_nonneg (ind_nonneg D t) ?_
      have k1 := key t ht
      have k2 := key' t ht
      rw [show 1 - (1-t) = t by ring] at k2
      simp only [A, A', hback, hpo t ht]
      split_ifs with h3 h4 h4
      · exfalso; linarith [k1.1, k1.2, k2.1, k2.2]
      · norm_num
      · norm_num
      · norm_num
  unfold realization
  have : (∫ t in (0:ℝ)..1, ind D t * (1 - A t - A' t)) / ε ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hint he.le
  linarith

end OracleCount
