module
public import AllowedBins.Cover
public import AllowedBins.Rate
import Mathlib.Tactic

/-! The dyadic partition that belongs to a partition B. Halve a cell when it is longer than τ or
longer than some bin that it meets. The number of cells is at most 1 + 4(1/τ + 3D + 2V). -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins

/-- The cell [l,l+h) is longer than τ, or longer than a bin of B that it meets. -/
def TooLong (B : Bins) (τ l h : ℝ) : Prop :=
  τ < h ∨ ∃ e ∈ B, (l < e.2 ∧ e.1 < l+h) ∧ e.2-e.1 < h

variable {B : Bins} {τ l h : ℝ} {d : ℕ}

theorem rate_lower (hB : FreePartition B) (hτ : 0 < τ) (hl : 0 ≤ l) (hr : l+h ≤ 1)
    (hp : TooLong B τ l h) {x : ℝ} (hx : x ∈ Ico l (l+h)) : 1/(2*h) ≤ rate B τ x := by
  obtain ⟨c, hc, hxc⟩ := hB.covers x ⟨hl.trans hx.1, hx.2.trans_le hr⟩
  have hnn := local_nonneg hB hc (Ico_subset_Icc_self hxc)
  rw [rate_eq hB hc hxc]
  have hτ' : 0 < 1/τ := by positivity
  rcases hp with hp | ⟨e, he, ⟨h1, h2⟩, h3⟩
  · have : 1/(2*h) ≤ 1/τ := one_div_le_one_div_of_le hτ (by linarith)
    linarith
  suffices 1/(2*h) ≤ local_ B c x by linarith
  have p0 := sub_pos.2 (hB.proper c hc).2.1
  have n1 (g) (hg : g ∈ before B c) : 0 ≤ 1/((g.2-g.1)+(x-c.1)) := by
    have := (hB.proper g (Finset.mem_filter.1 hg).1).2.1
    exact div_nonneg zero_le_one (by linarith [hxc.1])
  have n2 (g) (hg : g ∈ after B c) : 0 ≤ 1/((g.2-g.1)+(c.2-x)) := by
    have := (hB.proper g (Finset.mem_filter.1 hg).1).2.1
    exact div_nonneg zero_le_one (by linarith [hxc.2])
  have s1 := Finset.sum_nonneg n1
  have s2 := Finset.sum_nonneg n2
  have s0 : 0 < 1/(c.2-c.1) := by positivity
  have pe := (hB.proper e he).2.1
  rcases hB.sep e he c hc with rfl | h4 | h4
  · have : 1/(2*h) ≤ 1/(e.2-e.1) := one_div_le_one_div_of_le p0 (by linarith)
    unfold local_; linarith
  · obtain ⟨g, hg, hg1, hg2⟩ : ∃ g ∈ B, g.2 = c.1 ∧ (g = e ∨ e.2 ≤ g.1) := by
      have hc0 : 0 < c.1 := lt_of_lt_of_le (((hB.proper e he).1).trans_lt pe) h4
      -- take the bin of largest right end among those left of c
      obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image (B.filter fun g => g.2 ≤ c.1) (fun g => g.2)
        ⟨e, Finset.mem_filter.2 ⟨he, h4⟩⟩
      obtain ⟨hgB, hgc⟩ := Finset.mem_filter.1 hg
      have h5 : g.2 = c.1 := by
        by_contra hne
        have hlt := lt_of_le_of_ne hgc hne
        have pg := hB.proper g hgB
        obtain ⟨k, hk, hk'⟩ := hB.covers g.2 ⟨pg.1.trans pg.2.1.le, by linarith [(hB.proper c hc).2.2]⟩
        have h6 : k.2 ≤ c.1 := by
          rcases hB.sep k hk c hc with rfl | h | h
          · linarith [hk'.1]
          · exact h
          · linarith [hk'.1]
        have := hmax k (Finset.mem_filter.2 ⟨hk, h6⟩)
        exact absurd hk'.2 (not_lt.2 this)
      refine ⟨g, hgB, h5, ?_⟩
      rcases hB.sep g hgB e he with h | h | h
      · exact .inl h
      · have := hmax e (Finset.mem_filter.2 ⟨he, h4⟩)
        linarith
      · exact .inr h
    have h5 : 1/(2*h) ≤ 1/((g.2-g.1)+(x-c.1)) := by
      have pg := (hB.proper g hg).2.1
      refine one_div_le_one_div_of_le (by linarith [hxc.1]) ?_
      rcases hg2 with rfl | hg2
      · linarith [hx.2, hx.1]
      · linarith [hx.2, hx.1]
    have h6 := Finset.single_le_sum n1 (Finset.mem_filter.2 ⟨hg, hg1⟩)
    unfold local_; linarith
  · obtain ⟨g, hg, hg1⟩ := hB.next hc (by linarith [(hB.proper e he).2.2])
    have pg := (hB.proper g hg).2.1
    have hg2 : g = e ∨ g.2 ≤ e.1 := by
      rcases hB.sep g hg e he with h | h | h
      · exact .inl h
      · exact .inr h
      · linarith
    have h5 : 1/(2*h) ≤ 1/((g.2-g.1)+(c.2-x)) := by
      refine one_div_le_one_div_of_le (by linarith [hxc.2]) ?_
      rcases hg2 with rfl | hg2
      · linarith [hx.2, hx.1]
      · linarith [hx.2, hx.1]
    have h6 := Finset.single_le_sum n2 (Finset.mem_filter.2 ⟨hg, hg1⟩)
    unfold local_; linarith

theorem build_card (hB : FreePartition B) (hτ : 0 < τ) (hl : 0 ≤ l) (hh : 0 < h) (hr : l+h ≤ 1) :
    (build (TooLong B τ) d l h).card = 1 ∨
      ((build (TooLong B τ) d l h).card : ℝ) ≤ 4*∫ x in l..l+h, rate B τ x := by
  induction d generalizing l h with
  | zero => exact .inl (Finset.card_singleton _)
  | succ d ih =>
    by_cases hp : TooLong B τ l h
    swap
    · rw [build_stop hp]; exact .inl (Finset.card_singleton _)
    right
    have h2 := half_pos hh
    have hi (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
        IntervalIntegrable (rate B τ) volume a b := (rate_integral hB τ).1.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)
    have hlow (a : ℝ) (ha : l ≤ a) (hb : a+h/2 ≤ l+h) : 1 ≤ 4*∫ x in a..a+h/2, rate B τ x := by
      have h3 := intervalIntegral.integral_mono_on_of_le_Ioo (a := a) (b := a+h/2) (μ := volume)
        (f := fun _ => 1/(2*h)) (by linarith) intervalIntegrable_const
        (hi a (a+h/2) (by linarith) (by linarith) (by linarith))
        fun x hx => rate_lower hB hτ hl hr hp ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at h3
      have : (a+h/2-a)*(1/(2*h)) = 1/4 := by field_simp; ring
      linarith
    have step (a : ℝ) (ha : l ≤ a) (hb : a+h/2 ≤ l+h) :
        ((build (TooLong B τ) d a (h/2)).card : ℝ) ≤ 4*∫ x in a..a+h/2, rate B τ x := by
      rcases ih (hl.trans ha) h2 (hb.trans hr) with h3 | h3
      · rw [h3]; exact_mod_cast hlow a ha hb
      · exact h3
    have a1 := step l le_rfl (by linarith)
    have a2 := step (l+h/2) (by linarith) (by linarith)
    rw [show build (TooLong B τ) (d+1) l h =
        build (TooLong B τ) d l (h/2) ∪ build (TooLong B τ) d (l+h/2) (h/2) by
      rw [build, ite_eq_left hp], Finset.card_union_of_disjoint (build_disjoint hh), Nat.cast_add]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi l (l+h/2) hl (by linarith) (by linarith)) (hi (l+h/2) (l+h) (by linarith) (by linarith) hr)]
    rw [show l+h/2+h/2 = l+h by ring] at a2
    linarith

/-- **The dyadic partition of B.** Its cells are no longer than τ and than the bins of B that they
meet, and there are at most 1 + 4(1/τ + 3D + 2V) of them. -/
theorem dyadic (hB : FreePartition B) {s : ℝ} (hs : ∀ e ∈ B, s ≤ e.2-e.1) (hsτ : s ≤ τ)
    (hτ : 0 < τ) (hd : 1/2^d ≤ s) :
    ((build (TooLong B τ) d 0 1).card : ℝ) ≤ 1 + 4*(1/τ + 3*B.card + 2*variation B) ∧
    ∀ w ∈ build (TooLong B τ) d 0 1, w.2-w.1 ≤ τ ∧ ∀ e ∈ B, w.1 < e.2 → e.1 < w.2 →
      w.2-w.1 ≤ e.2-e.1 := by
  constructor
  · have h1 := rate_integral hB τ
    have h2 : 0 ≤ 1/τ + 3*B.card + 2*variation B := by
      have := variation_nonneg B
      positivity
    rcases build_card (d := d) hB hτ le_rfl zero_lt_one (zero_add (1:ℝ)).le with h | h
    · rw [h, Nat.cast_one]; linarith
    · rw [zero_add] at h; linarith
  · intro w hw
    have h1 := build_final (p := TooLong B τ) (s := s) (fun l h hh hp => by
      rcases hp with hp | ⟨e, he, -, h3⟩
      · linarith
      · linarith [hs e he]) hd w hw
    refine ⟨not_lt.1 fun h => h1 (.inl h), fun e he h2 h3 => not_lt.1 fun h => h1 (.inr ⟨e, he, ⟨h2, ?_⟩, h⟩)⟩
    rwa [add_sub_cancel]

end OracleCount.AllowedBins
