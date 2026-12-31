module

public import VarLower.Window
import Mathlib.Tactic

/-!
# The part of a density that is twice differentiable with a slope

`slopeSet f` is the set of all points near which `f` has two continuous derivatives, and at which
`f' ≠ 0`. It is open. Finitely many disjoint windows carry almost all of its probability
(`exists_windows`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
namespace VarLower
open TameBins

variable {f : ℝ → ℝ}

/-- The points with `f'(x) ≠ 0` near which `f` has two continuous derivatives. -/
def slopeSet (f : ℝ → ℝ) : Set ℝ := {x | ContDiffAt ℝ 2 f x ∧ deriv f x ≠ 0}

theorem slopeSet_open (f : ℝ → ℝ) : IsOpen (slopeSet f) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have h1 := hx.1.eventually (by simp)
  have h2 : ContinuousAt (deriv f) x := by
    change ContinuousAt (fun y => fderiv ℝ f y 1) x
    exact (hx.1.continuousAt_fderiv two_ne_zero).clm_apply continuousAt_const
  exact h1.and (h2.eventually_ne hx.2)

/-- The density is positive where it has a slope. -/
theorem slope_pos (hf : Density f) {x : ℝ} (h : deriv f x ≠ 0) : 0 < f x := by
  refine lt_of_le_of_ne (hf.nonneg x) fun e => h ?_
  exact IsLocalMin.deriv_eq_zero (.of_forall fun y => by rw [← e]; exact hf.nonneg y)

theorem window_of_subset (hf : Density f) {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (h : Icc (a - δ) (b + δ) ⊆ slopeSet f) : IsWindow f a b := by
  have hs : Ioo (a - δ) (b + δ) ⊆ slopeSet f := Ioo_subset_Icc_self.trans h
  exact ⟨hab, δ, hδ, fun x hx => (hs hx).1.contDiffWithinAt, fun x hx =>
    ⟨slope_pos hf (hs hx).2, (hs hx).2⟩⟩

/-- **Finitely many windows carry almost all of the probability** of an open set. -/
theorem exists_windows (hf : Density f) {ε : ℝ} (hε : 0 < ε) : ∃ (M : ℕ) (u w : Fin M → ℝ),
    (∀ j, IsWindow f (u j) (w j)) ∧
    (Pairwise fun i j => Disjoint (Ico (u i) (w i)) (Ico (u j) (w j))) ∧
    (law f).real (slopeSet f) - ε ≤ ∑ j, (law f).real (Ico (u j) (w j)) := by
  classical
  have := hf.prob
  obtain ⟨K, hK, hc, hKm⟩ := (slopeSet_open f).measurableSet.exists_isCompact_lt_add
    (μ := law f) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open (slopeSet_open f) hK
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  set η := δ / 3 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * |R| + 1) / η)
  rw [div_lt_iff₀ hη0] at hN
  -- the cells that meet the compact set
  let c (i : ℕ) : ℝ := -(|R|) + i * η
  let S : Finset ℕ := (Finset.range N).filter fun i => (Ico (c i) (c (i + 1)) ∩ K).Nonempty
  let e := S.equivFin.symm
  have hcell (i : ℕ) : c (i + 1) = c i + η := by simp only [c]; push_cast; ring
  have hdis {i j : ℕ} (h : i < j) : c (i + 1) ≤ c j := by
    simp only [c]
    have : ((i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    nlinarith
  refine ⟨S.card, fun k => c (e k), fun k => c (e k + 1), fun k => ?_, fun k l hkl => ?_, ?_⟩
  · obtain ⟨x, hx, hxK⟩ := (Finset.mem_filter.1 (e k).2).2
    refine window_of_subset hf (by have := hcell (e k); simp only; linarith) hη0 fun y hy => hsub ?_
    refine Metric.mem_cthickening_of_dist_le y x δ K hxK ?_
    have hy' : y ∈ Icc (c (e k) - η) (c (e k + 1) + η) := hy
    rw [hcell] at hy' hx
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hy'.1, hy'.2, hx.1, hx.2]
  · have hne : (e k : ℕ) ≠ e l := fun h => hkl (e.injective (Subtype.ext h))
    change Disjoint (Ico (c (e k)) (c (e k + 1))) (Ico (c (e l)) (c (e l + 1)))
    rw [Ico_disjoint_Ico]
    rcases lt_or_gt_of_ne hne with h | h
    · exact (min_le_left _ _).trans ((hdis h).trans (le_max_right _ _))
    · exact (min_le_right _ _).trans ((hdis h).trans (le_max_left _ _))
  · have hcov : K ⊆ ⋃ i ∈ S, Ico (c i) (c (i + 1)) := by
      intro x hx
      have h1 := hR hx
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      have h2 := abs_le.1 (h1.trans (le_abs_self R))
      set i := ⌊(x + |R|) / η⌋₊ with hi
      have h3 : 0 ≤ (x + |R|) / η := div_nonneg (by linarith) hη0.le
      have h4 := Nat.floor_le h3
      have h5 := Nat.lt_floor_add_one ((x + |R|) / η)
      rw [← hi] at h4 h5
      rw [le_div_iff₀ hη0] at h4
      rw [div_lt_iff₀ hη0] at h5
      have h6 : x ∈ Ico (c i) (c (i + 1)) := ⟨by simp only [c]; linarith, by simp only [c]; push_cast; linarith⟩
      have h7 : i < N := by
        have : (i : ℝ) < N := by
          by_contra! h
          have : (N : ℝ) * η ≤ i * η := by gcongr
          linarith
        exact_mod_cast this
      exact mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_range.2 h7, x, h6, hx⟩) h6
    have h1 : (law f).real K ≤ ∑ i ∈ S, (law f).real (Ico (c i) (c (i + 1))) :=
      (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    have h2 : ∑ k : Fin S.card, (law f).real (Ico (c (e k)) (c (e k + 1))) =
        ∑ i ∈ S, (law f).real (Ico (c i) (c (i + 1))) := by
      rw [e.sum_comp fun i : S => (law f).real (Ico (c i) (c (i + 1))),
        Finset.sum_coe_sort S fun i => (law f).real (Ico (c i) (c (i + 1)))]
    have h3 : (law f).real (slopeSet f) ≤ (law f).real K + ε := by
      have := ENNReal.toReal_mono (by finiteness) hKm.le
      rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε.le] at this
    rw [h2]; linarith

end VarLower
