module

public import AlmostSure.Cut
import Mathlib.Tactic

/-! # Trimming a state at the ends of its block

First step of Lemma 5. A state on [a,b) becomes a partition of an interval [p,r) into bins, where
p and r are near a and b. There are at most two new bins, and the cost goes up by at most 2q. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {w : Batch} {a b c d p r v q : ℝ} {P : Bins} {f : ℝ → ℝ} {n : ℕ} {L R : Prop}
  {s : Cells}

/-- Free cells of length at least v become bins, shorter free cells are dropped. -/
theorem IsState.fill (hf : Continuous f) (hn : 0 < n) (hv : 0 < v) (hR : RegAt f n v q w)
    (hq : 0 ≤ q) (h0 : 0 ≤ c) (h1 : d ≤ 1) (hs : IsState w c d L R s) :
    ∃ p r P, PartOn p r P ∧ c ≤ p ∧ p < c + v ∧ d - v < r ∧ r ≤ d ∧ (¬L → p = c) ∧ (¬R → r = d) ∧
      s.bins ⊆ P ∧ (∃ D : Bins, D.card ≤ 2 ∧ ∀ e ∈ P, e ∈ s.bins ∨ e ∈ D) ∧
      ∑ e ∈ P, binCost f n w e ≤ stateCost f n w c d s + 2 * q := by
  classical
  obtain ⟨x, y, Q⟩ := s
  obtain ⟨c1, c2, c3, c4, c5, hQ, -⟩ := hs
  simp only at c1 c2 c3 c4 c5 hQ
  -- the left cell
  have left : ∃ p P, PartOn p y P ∧ c ≤ p ∧ p < c + v ∧ p ≤ y ∧ (¬L → p = c) ∧ Q ⊆ P ∧
      (∃ D : Bins, D.card ≤ 1 ∧ ∀ e ∈ P, e ∈ Q ∨ e ∈ D) ∧
      ∑ e ∈ P, binCost f n w e ≤ freeCost f n c x + ∑ e ∈ Q, binCost f n w e + q := by
    by_cases hx : v ≤ x - c
    · have h2 : c < x := by linarith
      refine ⟨c, {(c,x)} ∪ Q, (PartOn.single h2).union hQ h2.le c2, le_rfl, by linarith,
        h2.le.trans c2, fun _ => rfl, Finset.subset_union_right, ⟨{(c,x)}, by simp, fun e he => ?_⟩,
        ?_⟩
      · exact (Finset.mem_union.mp he).symm
      · rw [Finset.sum_union ((PartOn.single h2).disjoint hQ), Finset.sum_singleton]
        linarith [binCost_le hf hn hv hR h0 (c2.trans (c3.trans h1)) hx]
    · refine ⟨x, Q, hQ, c1, by linarith, c2, c4, subset_rfl,
        ⟨∅, by simp, fun e he => Or.inl he⟩, ?_⟩
      linarith [freeCost_nonneg f n c1]
  obtain ⟨p, P, k1, k2, k3, k4, k5, k6, ⟨D, k7, k8⟩, k9⟩ := left
  simp only [stateCost]
  by_cases hy : v ≤ d - y
  · have h2 : y < d := by linarith
    refine ⟨p, d, P ∪ {(y,d)}, k1.union (PartOn.single h2) k4 h2.le, k2, k3, by linarith, le_rfl,
      k5, fun _ => rfl, k6.trans Finset.subset_union_left, ⟨D ∪ {(y,d)}, ?_, fun e he => ?_⟩, ?_⟩
    · exact (Finset.card_union_le _ _).trans (by simpa using k7)
    · rcases Finset.mem_union.mp he with he | he
      · exact (k8 e he).imp_right fun h => Finset.mem_union_left _ h
      · exact Or.inr (Finset.mem_union_right _ he)
    · rw [Finset.sum_union (k1.disjoint (PartOn.single h2)), Finset.sum_singleton]
      linarith [binCost_le hf hn hv hR (h0.trans (k2.trans k4)) h1 hy]
  · refine ⟨p, y, P, k1, k2, k3, by linarith, c3, k5, c5, k6, ⟨D, by omega, k8⟩, ?_⟩
    linarith [freeCost_nonneg f n c3]

/-- The bins that contain a point in the interior. -/
theorem PartOn.card_over (h : PartOn a b P) (m : ℝ) :
    (P.filter fun e => e.1 < m ∧ m < e.2).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun e he d hd => ?_
  obtain ⟨he, h1⟩ := Finset.mem_filter.mp he
  obtain ⟨hd, h2⟩ := Finset.mem_filter.mp hd
  rcases h.sep e he d hd with h3 | h3 | h3
  · exact h3
  · linarith [h1.2, h2.1]
  · linarith [h1.1, h2.2]

/-- The result of trimming. If `keep` holds, no bin of the state is changed. Otherwise p and r have
distance at least v from the inner block ends. -/
structure Trimmed (f : ℝ → ℝ) (n : ℕ) (v q : ℝ) (w : Batch) (a b : ℝ) (L R keep : Prop) (s : Cells)
    (p r : ℝ) (P : Bins) : Prop where
  part : PartOn p r P
  left : a ≤ p ∧ p ≤ a + 2*v
  right : b - 2*v ≤ r ∧ r ≤ b
  eq_left : ¬L → p = a
  eq_right : ¬R → r = b
  far_left : L → ¬keep → a + v ≤ p
  far_right : R → ¬keep → r ≤ b - v
  keeps : keep → s.bins ⊆ P
  cost : ∑ e ∈ P, binCost f n w e ≤ stateCost f n w a b s + 2*q
  old : ∃ D : Bins, D.card ≤ 2 ∧ ∀ e ∈ s.bins,
    e ∈ P ∨ (L ∧ e.2 ≤ a + v) ∨ (R ∧ b - v ≤ e.1) ∨ e ∈ D
  new : ∃ D : Bins, D.card ≤ 2 ∧ ∀ e ∈ P, e ∈ s.bins ∨ e ∈ D

theorem IsState.trim (hf : Continuous f) (hn : 0 < n) (hv : 0 < v) (hR : RegAt f n v q w)
    (hq : 0 ≤ q) (h0 : 0 ≤ a) (h1 : b ≤ 1) (hab : 4*v ≤ b - a) (hs : IsState w a b L R s)
    (keep : Prop) : ∃ p r P, Trimmed f n v q w a b L R keep s p r P := by
  classical
  have hin (e) (he : e ∈ s.bins) : s.left ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ s.right := hs.part.proper e he
  -- cut on the left
  have hl : ∃ c s₁, IsState w c b L R s₁ ∧ (c = a ∨ L ∧ c = a + v) ∧ (L → ¬keep → c = a + v) ∧
      (keep → ∀ e ∈ s.bins, c ≤ e.1) ∧ s₁.bins = s.bins.filter (fun e => c ≤ e.1) ∧
      stateCost f n w c b s₁ ≤ stateCost f n w a b s := by
    by_cases h : L ∧ ¬(keep ∧ s.left < a + v)
    · obtain ⟨s₁, s₂, k1, k2, -, k4, k5⟩ := hs.cut hf n (m := a+v) (by linarith) (by linarith)
      refine ⟨a+v, s₂, k2.weaken (fun _ => h.1) id, Or.inr ⟨h.1, rfl⟩, fun _ _ => rfl,
        fun hk e he => ?_, k4, by linarith [stateCost_nonneg f n k1]⟩
      exact (not_lt.mp fun h' => h.2 ⟨hk, h'⟩).trans (hin e he).1
    · refine ⟨a, s, hs, Or.inl rfl, fun hL hk => (h ⟨hL, fun h' => hk h'.1⟩).elim,
        fun _ e he => hs.le_left.trans (hin e he).1, ?_, le_rfl⟩
      exact (Finset.filter_eq_self.mpr fun e he => hs.le_left.trans (hin e he).1).symm
  obtain ⟨c, s₁, l1, l2, l3, l4, l5, l6⟩ := hl
  have hca : a ≤ c ∧ c ≤ a + v := by rcases l2 with rfl | ⟨-, rfl⟩ <;> constructor <;> linarith
  -- cut on the right
  have hr : ∃ d s₂, IsState w c d L R s₂ ∧ (d = b ∨ R ∧ d = b - v) ∧ (R → ¬keep → d = b - v) ∧
      (keep → ∀ e ∈ s.bins, e.2 ≤ d) ∧ s₂.bins = s₁.bins.filter (fun e => e.2 ≤ d) ∧
      stateCost f n w c d s₂ ≤ stateCost f n w c b s₁ := by
    have hin' (e) (he : e ∈ s₁.bins) : e.2 ≤ b := (l1.part.proper e he).2.2.trans l1.le_right
    by_cases h : R ∧ ¬(keep ∧ b - v < s.right)
    · obtain ⟨t₁, t₂, k1, k2, k3, -, k5⟩ := l1.cut hf n (m := b-v) (by linarith) (by linarith)
      refine ⟨b-v, t₁, k1.weaken id (fun _ => h.1), Or.inr ⟨h.1, rfl⟩, fun _ _ => rfl,
        fun hk e he => ?_, k3, by linarith [stateCost_nonneg f n k2]⟩
      exact (hin e he).2.2.trans (not_lt.mp fun h' => h.2 ⟨hk, h'⟩)
    · refine ⟨b, s₁, l1, Or.inl rfl, fun hL hk => (h ⟨hL, fun h' => hk h'.1⟩).elim,
        fun _ e he => (hin e he).2.2.trans hs.le_right, ?_, le_rfl⟩
      exact (Finset.filter_eq_self.mpr hin').symm
  obtain ⟨d, s₂, r1, r2, r3, r4, r5, r6⟩ := hr
  have hdb : b - v ≤ d ∧ d ≤ b := by rcases r2 with rfl | ⟨-, rfl⟩ <;> constructor <;> linarith
  obtain ⟨p, r, P, k1, k2, k3, k4, k5, k6, k7, k8, ⟨D, k9, k10⟩, k11⟩ :=
    r1.fill hf hn hv hR hq (h0.trans hca.1) (hdb.2.trans h1)
  have hsub : s₂.bins ⊆ s.bins := by
    rw [r5, l5]; exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hmem (e) (he : e ∈ s.bins) (h2 : c ≤ e.1) (h3 : e.2 ≤ d) : e ∈ P := by
    refine k8 ?_
    rw [r5, l5]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he, h2⟩, h3⟩
  refine ⟨p, r, P, k1, ⟨hca.1.trans k2, by linarith⟩, ⟨by linarith, k5.trans hdb.2⟩, fun h => ?_,
    fun h => ?_, fun h h' => l3 h h' ▸ k2, fun h h' => r3 h h' ▸ k5,
    fun h e he => hmem e he (l4 h e he) (r4 h e he), by linarith,
    ⟨(s.bins.filter fun e => e.1 < c ∧ c < e.2) ∪ (s.bins.filter fun e => e.1 < d ∧ d < e.2),
      ?_, fun e he => ?_⟩, D, k9, fun e he => (k10 e he).imp_left fun h => hsub h⟩
  · rw [k6 h]; exact l2.resolve_right fun h' => h h'.1
  · rw [k7 h]; exact r2.resolve_right fun h' => h h'.1
  · exact (Finset.card_union_le _ _).trans
      (add_le_add (hs.part.card_over c) (hs.part.card_over d))
  · have he' := hin e he
    rcases le_or_gt c e.1 with h2 | h2
    · rcases le_or_gt e.2 d with h3 | h3
      · exact Or.inl (hmem e he h2 h3)
      · rcases le_or_gt d e.1 with h4 | h4
        · rcases r2 with rfl | ⟨hR', rfl⟩
          · linarith [hs.le_right]
          · exact Or.inr (Or.inr (Or.inl ⟨hR', h4⟩))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, h4, h3⟩))))
    · rcases le_or_gt e.2 c with h3 | h3
      · rcases l2 with rfl | ⟨hL', rfl⟩
        · linarith [hs.le_left]
        · exact Or.inr (Or.inl ⟨hL', h3⟩)
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨he, h2, h3⟩))))

end OracleCount.AlmostSure
