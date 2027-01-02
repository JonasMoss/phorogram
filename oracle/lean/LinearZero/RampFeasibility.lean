module

public import LinearZero.RampReduction

/-!
# Closed cone constraints and a posteriori loss certificates

The positive price and a strict loss threshold each need just one more
rotated cone. A lower certificate can also verify the error of any
proposed partition, independently of how its knots were computed.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Cone.Graph
open FreeCuts

/-- A rotated cone with the third coordinate fixed to one. -/
def Positive (p : ℝ) : Prop := ∃ t : ℝ, 0 ≤ p ∧ 0 ≤ t ∧ 1^2 ≤ p*t

theorem positive_iff {p : ℝ} : Positive p ↔ 0 < p := by
  constructor
  · rintro ⟨t,_,ht,h⟩
    exact pos_of_mul_pos_left (by linarith : 0 < p*t) ht
  · intro hp
    exact ⟨p⁻¹,hp.le,by positivity,by simp [hp.ne']⟩

namespace Table
variable {n : ℕ} {X : Fin n → ℝ} (hn : 0 < n) (distinct : Function.Injective X)
  (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)

include hn distinct inside

theorem closed_tests (k : ℕ) :
    let G := oracle X
    (k ≤ mMin ramp X ↔ ∃ z p f, G.Upper z f ∧ Positive p ∧
      G.Lower p (z+p*k) ∧ G.Lower (-p) (z-p*n)) ∧
    (mMax ramp X ≤ k ↔ ∃ z p f, G.Upper z f ∧ Positive p ∧
      G.Lower p z ∧ G.Lower (-p) (z-p*k)) ∧
    (mMin ramp X = mMax ramp X ↔ ∃ z p d f, G.Upper z f ∧ Positive p ∧
      G.Lower p (z+d) ∧ G.Lower (-p) (z-d)) := by
  obtain ⟨_,_,one,_,lo,hi⟩ := reduction hn distinct inside k
  simp only [Outer,Nat.cast_zero,mul_zero,add_zero,OneCount] at one lo hi
  simp only [positive_iff]
  exact ⟨lo.symm,hi.symm,one.symm⟩

theorem lower_iff (z : ℝ) :
    (oracle X).Lower 0 z ↔ ∀ s, IsPartition X s → z ≤ loss ramp n s := by
  obtain ⟨w,rep⟩ := represents hn distinct inside
  obtain ⟨s,ho⟩ := exists_optimal ramp_density hn (fun i => Set.Ioo_subset_Icc_self (inside i))
  constructor
  · intro hl t ht
    obtain ⟨_,hu,_⟩ := (oracle X).upper_optimum rep ho
    exact le_trans (by simpa using (oracle X).compare rep hl hu : z ≤ loss ramp n s) (ho.2 t ht)
  · intro h
    apply ((oracle X).lower_iff rep.ready rep.costs _ _).mpr
    intro r hr
    obtain ⟨t,ht,_,le⟩ := rep.sound r hr
    simpa using (h t ht).trans le

theorem value_gt_iff (z : ℝ) :
    (∀ s, IsPartition X s → z < loss ramp n s) ↔
      ∃ y, (oracle X).Lower 0 y ∧ Positive (y-z) := by
  constructor
  · intro h
    obtain ⟨s,ho⟩ := exists_optimal ramp_density hn (fun i => Set.Ioo_subset_Icc_self (inside i))
    exact ⟨_,(lower_iff hn distinct inside _).mpr ho.2,positive_iff.mpr (sub_pos.mpr (h _ ho.1))⟩
  · rintro ⟨y,hl,hp⟩ t ht
    exact (sub_pos.mp (positive_iff.mp hp)).trans_le ((lower_iff hn distinct inside y).mp hl t ht)

/-- Exact a posteriori test for excess loss at most ε. -/
theorem certified_iff {s : List Knot} (ho : IsOptimal ramp X s)
    (Q : List Knot) (hq : IsPartition X Q) (ε : ℝ) :
    (oracle X).Lower 0 (loss ramp n Q - ε) ↔
      0 ≤ loss ramp n Q - loss ramp n s ∧ loss ramp n Q - loss ramp n s ≤ ε := by
  rw [lower_iff hn distinct inside]
  constructor
  · intro h
    exact ⟨sub_nonneg.mpr (ho.2 Q hq),by linarith [h s ho.1]⟩
  · intro h t ht
    linarith [h.2,ho.2 t ht]

end Table
end LinearZero.Cone.Graph
