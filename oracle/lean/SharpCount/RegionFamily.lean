module

public import SharpCount.Basic

/-! # Finite families of closed intervals

A family is a finite set of pairs (l,r) with 0 ≤ l < r ≤ 1. Two members share at most an end. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {s : Finset (ℝ × ℝ)} {h : ℝ → ℝ} {w : ℝ}

/-- The union of the closed intervals. -/
def cover (s : Finset (ℝ × ℝ)) : Set ℝ := ⋃ p ∈ s, Icc p.1 p.2

/-- Intervals in [0,1] that share at most ends. -/
structure Family (s : Finset (ℝ × ℝ)) : Prop where
  mem : ∀ p ∈ s, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1
  sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1

theorem mem_cover {x : ℝ} : x ∈ cover s ↔ ∃ p ∈ s, x ∈ Icc p.1 p.2 := by
  simp only [cover, mem_iUnion, exists_prop]

theorem cover_compact (s : Finset (ℝ × ℝ)) : IsCompact (cover s) :=
  s.finite_toSet.isCompact_biUnion fun _ _ => isCompact_Icc

theorem cover_closed (s : Finset (ℝ × ℝ)) : IsClosed (cover s) := (cover_compact s).isClosed

theorem Family.sub (hs : Family s) : cover s ⊆ Icc 0 1 := by
  intro x hx
  obtain ⟨p, hp, h⟩ := mem_cover.mp hx
  exact ⟨(hs.mem p hp).1.trans h.1, h.2.trans (hs.mem p hp).2.2⟩

theorem Family.filter (hs : Family s) (P : ℝ × ℝ → Prop) [DecidablePred P] :
    Family (s.filter P) :=
  ⟨fun p hp => hs.mem p (Finset.mem_filter.mp hp).1, fun p hp q hq =>
    hs.sep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1⟩

/-- Integrals over the members add up. -/
theorem Family.sum_integral_eq (hs : Family s) (hh : IntegrableOn h (Icc 0 1)) :
    ∑ p ∈ s, ∫ x in p.1..p.2, h x = ∫ x in cover s, h x := by
  have hc : IntegrableOn h (cover s) := hh.mono_set hs.sub
  have hsub (p) (hp : p ∈ s) : Ioc p.1 p.2 ⊆ cover s := fun x hx =>
    mem_cover.mpr ⟨p, hp, Ioc_subset_Icc_self hx⟩
  have hdis : Set.PairwiseDisjoint (↑s : Set (ℝ × ℝ)) fun p => Ioc p.1 p.2 := by
    intro p hp q hq hpq
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases hs.sep p hp q hq hpq with h1 | h1
    · exact hy.1.not_ge (hx.2.trans h1)
    · exact hx.1.not_ge (hy.2.trans h1)
  calc _ = ∑ p ∈ s, ∫ x in Ioc p.1 p.2, h x := Finset.sum_congr rfl fun p hp =>
        intervalIntegral.integral_of_le (hs.mem p hp).2.1.le
    _ = ∫ x in ⋃ p ∈ s, Ioc p.1 p.2, h x :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdis
          fun p hp => hc.mono_set (hsub p hp)).symm
    _ = _ := by
        refine setIntegral_congr_set ?_
        filter_upwards [s.eventually_all.mpr fun p _ => Measure.ae_ne volume p.1] with x hx
        refine ⟨fun h => iUnion₂_subset hsub h, fun h => ?_⟩
        obtain ⟨p, hp, h1⟩ := mem_cover.mp h
        exact mem_iUnion₂.mpr ⟨p, hp, h1.1.lt_of_ne (hx p hp).symm, h1.2⟩

theorem Family.sum_integral (hs : Family s) (hh : IntegrableOn h (Icc 0 1)) (_h0 : ∀ x, 0 ≤ h x) :
    ∑ p ∈ s, ∫ x in p.1..p.2, h x ≤ ∫ x in cover s, h x := (hs.sum_integral_eq hh).le

/-- The total length is at most one. -/
theorem Family.sum_length (hs : Family s) : ∑ p ∈ s, (p.2 - p.1) ≤ 1 := by
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc 0 1) := integrableOn_const (by simp)
  have h2 := hs.sum_integral h1 fun _ => zero_le_one
  have h3 : (∫ _ in cover s, (1:ℝ)) ≤ ∫ _ in Icc (0:ℝ) 1, (1:ℝ) :=
    setIntegral_mono_set h1 (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun x hx => hs.sub hx)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  simp at h3
  refine h2.trans (h3.trans' ?_)
  simp

/-- A compact interval is the union of equal closed cells. -/
theorem icc_cells (l : ℝ) {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : x ∈ Icc l (l+M*w)) :
    ∃ j < M, x ∈ Icc (l+j*w) (l+j*w+w) := by
  induction M with
  | zero => omega
  | succ M ih =>
    push_cast at hx
    by_cases h1 : l+M*w ≤ x
    · exact ⟨M, by omega, h1, by linarith [hx.2]⟩
    · rcases Nat.eq_zero_or_pos M with rfl | h2
      · simp only [Nat.cast_zero, zero_mul, add_zero] at h1; exact (h1 hx.1).elim
      · obtain ⟨j, hj, h3⟩ := ih h2 ⟨hx.1, (not_le.mp h1).le⟩
        exact ⟨j, by omega, h3⟩

end OracleCount.SharpCount
