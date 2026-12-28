module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # Local interpolation through finite prescribed sites

For oracle/notes/ratio-one-general.md, §3, Lemma 1, step 1. Add a finite
net to the tested times and average nearby values. A distance factor for
each other site makes the average exact at every net point. Measurability
only uses evaluations, so this applies to the discontinuous count path.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "T" => unitInterval

private theorem local_average_bounds {s : Finset T} {w : T → ℝ} {δ : ℝ} {t : T}
    (hw : ∀ z, 0 ≤ w z) (hs : 0 < ∑ z ∈ s, w z)
    (hloc : ∀ z, 0 < w z → dist z t ≤ δ) (y : T → ℝ) :
    ∃ v w' : T, dist v t ≤ δ ∧ dist w' t ≤ δ ∧
      y v ≤ (∑ z ∈ s, y z * w z) / (∑ z ∈ s, w z) ∧
      (∑ z ∈ s, y z * w z) / (∑ z ∈ s, w z) ≤ y w' := by
  let A := s.filter (fun z => 0 < w z)
  have ha : A.Nonempty := by
    by_contra h
    refine hs.not_ge (Finset.sum_nonpos fun z hz => le_of_not_gt fun hp => ?_)
    exact h ⟨z,Finset.mem_filter.mpr ⟨hz,hp⟩⟩
  obtain ⟨v,hv,hmin⟩ := A.exists_min_image y ha
  obtain ⟨u,hu,hmax⟩ := A.exists_max_image y ha
  refine ⟨v,u,hloc v (Finset.mem_filter.mp hv).2,hloc u (Finset.mem_filter.mp hu).2,
    (le_div_iff₀ hs).mpr ?_,(div_le_iff₀ hs).mpr ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rcases (hw z).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_right (hmin z (Finset.mem_filter.mpr ⟨hz,h⟩)) h.le
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rcases (hw z).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_right (hmax z (Finset.mem_filter.mpr ⟨hz,h⟩)) h.le

/-- A measurable interpolation operator matching arbitrary data on K.
Each interpolated value lies between two data values within distance δ,
including when the prescribed sites are irregular or K is empty. -/
theorem exists_local_interpolation (K : Set T) (hK : K.Finite) {δ : ℝ} (hd : 0 < δ) :
    ∃ I : (T → ℝ) → C(T, ℝ), Measurable I ∧ (∀ y, Set.EqOn (I y) y K) ∧
      ∀ y t, ∃ v w : T, dist v t ≤ δ ∧ dist w t ≤ δ ∧ y v ≤ I y t ∧ I y t ≤ y w := by
  classical
  obtain ⟨N,hn⟩ := isCompact_univ.elim_finite_subcover (fun z : T => Metric.ball z δ)
    (fun _ => Metric.isOpen_ball) (fun t _ => mem_iUnion.mpr ⟨t,Metric.mem_ball_self hd⟩)
  let s := N ∪ hK.toFinset
  let w (z t : T) := max (δ-dist z t) 0 * ∏ j ∈ s.erase z, dist j t
  have hw (z t) : 0 ≤ w z t := by unfold w; positivity
  have hc (z) : Continuous (w z) := by unfold w; fun_prop
  have hsum (t : T) : 0 < ∑ z ∈ s, w z t := by
    refine Finset.sum_pos' (fun z _ => hw z t) ?_
    have pick : ∃ z ∈ s, dist z t < δ ∧ t ∉ s.erase z := by
      by_cases ht : t ∈ s
      · exact ⟨t,ht,by simpa,Finset.notMem_erase _ _⟩
      obtain ⟨z,hz,he⟩ := mem_iUnion₂.mp (hn (mem_univ t))
      exact ⟨z,Finset.mem_union_left _ hz,(dist_comm z t).trans_lt he,
        fun hm => ht (Finset.mem_erase.mp hm).2⟩
    obtain ⟨z,hz,ht,hne⟩ := pick
    refine ⟨z,hz,mul_pos ((sub_pos.mpr ht).trans_le (le_max_left _ _)) ?_⟩
    exact Finset.prod_pos fun j hj => dist_pos.mpr (fun he => hne (he ▸ hj))
  let I := fun y : T → ℝ => (⟨fun t => (∑ z ∈ s, y z * w z t) / (∑ z ∈ s, w z t),
    (continuous_finsetSum _ fun z _ => continuous_const.mul (hc z)).div
      (continuous_finsetSum _ fun z _ => hc z) (fun t => (hsum t).ne')⟩ : C(T, ℝ))
  refine ⟨I,?_,?_,?_⟩
  · refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    dsimp only [I,ContinuousMap.coe_mk]
    fun_prop
  · intro y t ht
    have ht' : t ∈ s := Finset.mem_union_right _ (hK.mem_toFinset.mpr ht)
    have hz (z) (h : z ≠ t) : w z t = 0 := by
      unfold w
      rw [Finset.prod_eq_zero (f := fun i => dist i t)
        (Finset.mem_erase.mpr ⟨h.symm,ht'⟩) (dist_self t),mul_zero]
    dsimp only [I,ContinuousMap.coe_mk]
    apply (div_eq_iff (hsum t).ne').mpr
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : z = t
    · rw [h]
    simp [hz z h]
  · intro y t
    refine local_average_bounds (w := fun z => w z t) (fun z => hw z t) (hsum t) ?_ y
    intro z h
    by_contra! hlt
    simp [w,max_eq_right (sub_nonpos.mpr hlt.le)] at h

end OracleCount.GridCone
