module

public import AlmostSure.Costs
import Mathlib.Tactic

/-! # Cutting a state at a point, and Lemma 1

A state on [a,b) can be cut at a point m. A bin that contains m is lost, and its two parts become
free cells. The cost does not go up. Cutting a full partition of [0,1] at all block ends gives a
state on each block, so its priced cost is at least the sum of the block values. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {w : Batch} {a b l m r x v q t : ℝ} {P Q : Bins} {f g : ℝ → ℝ} {n K : ℕ} {L R : Prop}
  {s : Cells} {z : ℕ → ℝ}

/-! ### A partition to the left and to the right of a bin -/

theorem PartOn.le (h : PartOn a b P) {e : ℝ × ℝ} (he : e ∈ P) : a ≤ b := by
  have := h.proper e he; linarith

theorem PartOn.left_of (h : PartOn a b P) {e : ℝ × ℝ} (he : e ∈ P) :
    PartOn a e.1 (P.filter fun d => d.2 ≤ e.1) := by
  have hp := h.proper e he
  refine ⟨fun d hd => ?_, fun d hd c hc => ?_, fun t ht => ?_⟩
  · obtain ⟨hd, h1⟩ := Finset.mem_filter.mp hd
    exact ⟨(h.proper d hd).1, (h.proper d hd).2.1, h1⟩
  · exact h.sep d (Finset.mem_filter.mp hd).1 c (Finset.mem_filter.mp hc).1
  · obtain ⟨d, hd, h1⟩ := h.covers t ⟨ht.1, ht.2.trans (hp.2.1.trans_le hp.2.2)⟩
    refine ⟨d, Finset.mem_filter.mpr ⟨hd, ?_⟩, h1⟩
    rcases h.sep d hd e he with h2 | h2 | h2
    · subst h2; exact (ht.2.not_ge h1.1).elim
    · exact h2
    · exact (((ht.2.trans hp.2.1).trans_le h2).not_ge h1.1).elim

theorem PartOn.right_of (h : PartOn a b P) {e : ℝ × ℝ} (he : e ∈ P) :
    PartOn e.2 b (P.filter fun d => e.2 ≤ d.1) := by
  have hp := h.proper e he
  refine ⟨fun d hd => ?_, fun d hd c hc => ?_, fun t ht => ?_⟩
  · obtain ⟨hd, h1⟩ := Finset.mem_filter.mp hd
    exact ⟨h1, (h.proper d hd).2.1, (h.proper d hd).2.2⟩
  · exact h.sep d (Finset.mem_filter.mp hd).1 c (Finset.mem_filter.mp hc).1
  · obtain ⟨d, hd, h1⟩ := h.covers t ⟨(hp.1.trans hp.2.1.le).trans ht.1, ht.2⟩
    refine ⟨d, Finset.mem_filter.mpr ⟨hd, ?_⟩, h1⟩
    rcases h.sep d hd e he with h2 | h2 | h2
    · subst h2; exact (h1.2.not_ge ht.1).elim
    · exact ((h1.2.trans_le h2).not_ge (hp.2.1.le.trans ht.1)).elim
    · exact h2

/-- A sum over a partition is the sum over the bins on the left, the bin itself, and the bins on the
right. -/
theorem PartOn.sum_three (h : PartOn a b P) {e : ℝ × ℝ} (he : e ∈ P) (φ : ℝ × ℝ → ℝ) :
    ∑ d ∈ P, φ d = ∑ d ∈ P.filter (fun d => d.2 ≤ e.1), φ d + φ e +
      ∑ d ∈ P.filter (fun d => e.2 ≤ d.1), φ d := by
  classical
  have h1 : P = (P.filter fun d => d.2 ≤ e.1) ∪ ({e} ∪ P.filter fun d => e.2 ≤ d.1) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hd
      rcases h.sep d hd e he with h2 | h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inl ⟨hd, h2⟩
      · exact Or.inr (Or.inr ⟨hd, h2⟩)
    · rintro (h2 | rfl | h2)
      · exact h2.1
      · exact he
      · exact h2.1
  have hp := (h.proper e he).2.1
  have h2 : Disjoint ({e} : Bins) (P.filter fun d => e.2 ≤ d.1) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    exact fun h' => h'.2.not_gt hp
  have h3 : Disjoint (P.filter fun d => d.2 ≤ e.1) ({e} ∪ P.filter fun d => e.2 ≤ d.1) := by
    refine Finset.disjoint_left.mpr fun d hd hd' => ?_
    obtain ⟨hd, h4⟩ := Finset.mem_filter.mp hd
    have h5 := (h.proper d hd).2.1
    rcases Finset.mem_union.mp hd' with h6 | h6
    · rw [Finset.mem_singleton] at h6; subst h6; linarith
    · have := (Finset.mem_filter.mp h6).2; linarith
  conv_lhs => rw [h1]
  rw [Finset.sum_union h3, Finset.sum_union h2, Finset.sum_singleton, add_assoc]

/-! ### Cutting a state -/

theorem stateCost_nonneg (f : ℝ → ℝ) (n : ℕ) (hs : IsState w a b L R s) :
    0 ≤ stateCost f n w a b s :=
  add_nonneg (add_nonneg (freeCost_nonneg f n hs.le_left) (freeCost_nonneg f n hs.le_right))
    (Finset.sum_nonneg fun e he => binCost_nonneg f n w (hs.part.proper e he).2.1.le)

/-- Two adjacent free cells cost at most as much as one. -/
theorem freeCost_add (hf : Continuous f) (n : ℕ) (h1 : l ≤ m) (h2 : m ≤ r) (c : ℝ) :
    freeCost f n l m + freeCost f n m r ≤ n * ∫ x in l..r, (f x - c)^2 := by
  have hi (u v : ℝ) : IntervalIntegrable (fun x => (f x - c)^2) volume u v :=
    ((hf.sub continuous_const).pow 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi l m) (hi m r), mul_add]
  exact add_le_add (freeCost_le_const hf n le_rfl h1 le_rfl c)
    (freeCost_le_const hf n le_rfl h2 le_rfl c)

theorem IsState.weaken {L' R' : Prop} (hs : IsState w a b L R s) (hL : L → L') (hR : R → R') :
    IsState w a b L' R' s :=
  ⟨hs.le_left, hs.le_mid, hs.le_right, fun h => hs.eq_left fun h' => h (hL h'),
    fun h => hs.eq_right fun h' => h (hR h'), hs.part, hs.full⟩

/-- **Cut a state at m.** -/
theorem IsState.cut (hf : Continuous f) (n : ℕ) (hs : IsState w a b L R s) (h1 : a < m)
    (h2 : m < b) : ∃ s₁ s₂, IsState w a m L True s₁ ∧ IsState w m b True R s₂ ∧
      s₁.bins = s.bins.filter (fun e => e.2 ≤ m) ∧ s₂.bins = s.bins.filter (fun e => m ≤ e.1) ∧
      stateCost f n w a m s₁ + stateCost f n w m b s₂ ≤ stateCost f n w a b s := by
  obtain ⟨l, r, P⟩ := s
  obtain ⟨c1, c2, c3, c4, c5, hP, hF⟩ := hs
  simp only at c1 c2 c3 c4 c5 hP hF
  rcases le_or_gt m l with hml | hlm
  · -- the point lies in the left free cell
    have hL : L := by by_contra h; linarith [c4 h]
    refine ⟨⟨m, m, ∅⟩, ⟨l, r, P⟩, ⟨h1.le, le_rfl, le_rfl, fun h => (h hL).elim, fun _ => rfl,
      PartOn.empty m, by simp⟩, ⟨hml, c2, c3, fun h => (h trivial).elim, c5, hP, hF⟩, ?_, ?_, ?_⟩
    · refine (Finset.filter_eq_empty_iff.mpr fun e he => ?_).symm
      have := hP.proper e he; linarith
    · refine (Finset.filter_eq_self.mpr fun e he => ?_).symm
      have := hP.proper e he; linarith
    · have h3 := freeCost_add hf n h1.le hml ((prim f l - prim f a)/(l-a))
      simp only [stateCost, freeCost_self, Finset.sum_empty]
      change _ ≤ freeCost f n a l + _ + _
      change _ ≤ freeCost f n a l at h3
      linarith
  rcases le_or_gt r m with hrm | hmr
  · -- the point lies in the right free cell
    have hR : R := by by_contra h; linarith [c5 h]
    refine ⟨⟨l, r, P⟩, ⟨m, m, ∅⟩, ⟨c1, c2, hrm, c4, fun h => (h trivial).elim, hP, hF⟩,
      ⟨le_rfl, le_rfl, h2.le, fun _ => rfl, fun h => (h hR).elim, PartOn.empty m, by simp⟩,
      ?_, ?_, ?_⟩
    · refine (Finset.filter_eq_self.mpr fun e he => ?_).symm
      have := hP.proper e he; linarith
    · refine (Finset.filter_eq_empty_iff.mpr fun e he => ?_).symm
      have := hP.proper e he; linarith
    · have h3 := freeCost_add hf n hrm h2.le ((prim f b - prim f r)/(b-r))
      simp only [stateCost, freeCost_self, Finset.sum_empty]
      change _ ≤ freeCost f n r b at h3
      linarith
  -- the point lies in a bin
  obtain ⟨⟨x, y⟩, he, hxm, hmy⟩ := hP.covers m ⟨hlm.le, hmr⟩
  simp only at hxm hmy
  have hp := hP.proper _ he
  simp only at hp
  have hsum := hP.sum_three he fun e => binCost f n w e
  simp only at hsum
  have hl : P.filter (fun e => e.2 ≤ m) = P.filter (fun e => e.2 ≤ x) := by
    refine Finset.filter_congr fun e hm => ⟨fun h => ?_, fun h => h.trans hxm⟩
    rcases hP.sep e hm _ he with h' | h' | h'
    · subst h'; exact (h.not_gt hmy).elim
    · exact h'
    · have := (hP.proper e hm).2.1; simp only at h'; linarith
  have s1 : IsState w a m L True ⟨l, x, P.filter fun e => e.2 ≤ x⟩ :=
    ⟨c1, hp.1, hxm, c4, fun h => (h trivial).elim, hP.left_of he,
      fun e h => hF e (Finset.mem_filter.mp h).1⟩
  rcases hxm.eq_or_lt with rfl | hxm'
  · refine ⟨⟨l, x, P.filter fun e => e.2 ≤ x⟩, ⟨x, r, P.filter fun e => x ≤ e.1⟩, s1,
      ⟨le_rfl, hmr.le, c3, fun _ => rfl, c5, ?_, fun e h => hF e (Finset.mem_filter.mp h).1⟩,
      rfl, rfl, ?_⟩
    · refine ⟨fun e h => ?_, fun d hd c hc => hP.sep d (Finset.mem_filter.mp hd).1 c
        (Finset.mem_filter.mp hc).1, fun t ht => ?_⟩
      · obtain ⟨h, h'⟩ := Finset.mem_filter.mp h
        exact ⟨h', (hP.proper e h).2⟩
      · obtain ⟨d, hd, h6⟩ := hP.covers t ⟨hp.1.trans ht.1, ht.2⟩
        refine ⟨d, Finset.mem_filter.mpr ⟨hd, ?_⟩, h6⟩
        rcases hP.sep d hd _ he with h' | h' | h'
        · subst h'; exact le_rfl
        · exact ((h6.2.trans_le h').not_ge ht.1).elim
        · exact hp.2.1.le.trans h'
    · have h7 : ∑ e ∈ P, binCost f n w e = ∑ e ∈ P.filter (fun e => e.2 ≤ x), binCost f n w e +
          ∑ e ∈ P.filter (fun e => x ≤ e.1), binCost f n w e := by
        rw [← Finset.sum_filter_add_sum_filter_not P fun e => e.2 ≤ x]
        congr 1
        refine Finset.sum_congr (Finset.filter_congr fun e hm => ?_) fun _ _ => rfl
        have := (hP.proper e hm).2.1
        rcases hP.sep e hm _ he with h' | h' | h'
        · subst h'; simp [this]
        · simp only at h'; constructor <;> intro <;> linarith
        · simp only at h'; constructor <;> intro <;> linarith
      simp only [stateCost, freeCost_self]
      linarith
  · have hr : P.filter (fun e => m ≤ e.1) = P.filter (fun e => y ≤ e.1) := by
      refine Finset.filter_congr fun e hm => ⟨fun h => ?_, fun h => hmy.le.trans h⟩
      rcases hP.sep e hm _ he with h' | h' | h'
      · subst h'; exact (h.not_gt hxm').elim
      · have := (hP.proper e hm).2.1; simp only at h'; linarith
      · exact h'
    refine ⟨⟨l, x, P.filter fun e => e.2 ≤ x⟩, ⟨y, r, P.filter fun e => y ≤ e.1⟩, s1,
      ⟨hmy.le, hp.2.2, c3, fun h => (h trivial).elim, c5, hP.right_of he,
        fun e h => hF e (Finset.mem_filter.mp h).1⟩, hl.symm, hr.symm, ?_⟩
    have h8 := freeCost_add hf n hxm hmy.le (cnt w x y/(n*(y-x)))
    change _ ≤ binCost f n w (x,y) at h8
    simp only [stateCost]
    linarith

/-! ### Values -/

theorem IsState.good (hs : IsState w a b L R s) : Good w a b (occ w s.bins) := by
  refine ⟨fun e he => ?_, fun e he d hd => ?_, fun e he => ?_, fun e he => ?_⟩
  · have := hs.part.proper e (Finset.mem_filter.mp he).1
    exact ⟨hs.le_left.trans this.1, this.2.1, this.2.2.trans hs.le_right⟩
  · exact hs.part.sep e (Finset.mem_filter.mp he).1 d (Finset.mem_filter.mp hd).1
  · exact hs.full e (Finset.mem_filter.mp he).1
  · exact (Finset.mem_filter.mp he).2

theorem Good.nil (w : Batch) (a b : ℝ) : Good w a b ∅ := by constructor <;> simp

/-- A count is at most the number of bins. -/
theorem IsCount.le_card {A : Batch → Bins → ℝ} (hA : IsCount a b A) (hP : Good w a b P) :
    |A w P| ≤ P.card := by
  have := hA.lip w P ∅ hP (.nil w a b)
  simpa [hA.empty, symmDiff] using this

theorem IsCount.zero (a b : ℝ) : IsCount a b (noCount 0) := by
  refine ⟨fun _ => rfl, fun _ _ _ _ _ => by simp [noCount], fun _ _ _ => ⟨1, one_pos,
    fun _ _ => rfl⟩, fun _ _ => measurable_const⟩

theorem IsState.count_le {A : Batch → Bins → ℝ} (hA : IsCount a b A) (hs : IsState w a b L R s) :
    |A w (occ w s.bins)| ≤ w.1 :=
  (hA.le_card hs.good).trans (by exact_mod_cast card_occ_le hs.part.sep w)

theorem blockVal_bdd {A : Batch → Bins → ℝ} (hA : IsCount a b A) (ht : 0 ≤ t) (f : ℝ → ℝ) (n : ℕ)
    (w : Batch) (L R : Prop) :
    BddBelow (range fun s : {s // IsState w a b L R s} => stateVal f n t A w a b s.1) := by
  refine ⟨-(t*w.1), ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 := stateCost_nonneg f n s.2
  have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (s.2.count_le hA)) ht
  simp only [stateVal]
  linarith

theorem blockVal_le {A : Batch → Bins → ℝ} (hA : IsCount a b A) (ht : 0 ≤ t)
    (hs : IsState w a b L R s) : blockVal f n t A a b L R w ≤ stateVal f n t A w a b s :=
  ciInf_le (blockVal_bdd hA ht f n w L R) ⟨s, hs⟩

/-! ### Lemma 1 -/

theorem IsBlocks.lt (hz : IsBlocks K z v) (hv : 0 < v) {J : ℕ} (hJ : J < K) : z J < z (J+1) := by
  linarith [hz.gap J hJ]

theorem IsBlocks.mono (hz : IsBlocks K z v) (hv : 0 < v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    z i ≤ z j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hz.lt hv (by omega)).le

theorem IsBlocks.mem (hz : IsBlocks K z v) (hv : 0 < v) {j : ℕ} (hj : j ≤ K) : z j ∈ Icc (0:ℝ) 1 :=
  ⟨hz.zero ▸ hz.mono hv (Nat.zero_le j) hj, hz.one ▸ hz.mono hv hj le_rfl⟩

/-- **Lemma 1.** The priced cost of a full partition is at least the sum of the block values. -/
theorem cut (hf : Continuous f) (n : ℕ) (hz : IsBlocks K z v) (hv : 0 < v) (ht : 0 ≤ t)
    {A : ℕ → Batch → Bins → ℝ} (hA : ∀ J < K, IsCount (z J) (z (J+1)) (A J)) {B : Bins}
    (hB : FreePartition B) (hF : ∀ e ∈ B, Full w e.1 e.2) :
    ∑ J ∈ Finset.range K, val f n t A K z J w ≤
      ∑ e ∈ B, binCost f n w e - t * total A K z w B := by
  let C (J : ℕ) := A J w (occ w (within (z J) (z (J+1)) B))
  -- cut off the first j blocks
  have key : ∀ j < K, ∃ s, IsState w (z j) 1 (j ≠ 0) False s ∧
      s.bins = B.filter (fun e => z j ≤ e.1) ∧
      ∑ J ∈ Finset.range j, val f n t A K z J w + stateCost f n w (z j) 1 s ≤
        ∑ e ∈ B, binCost f n w e - t * ∑ J ∈ Finset.range j, C J := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⟨0, 1, B⟩, ⟨hz.zero.le, zero_le_one, le_rfl, fun _ => hz.zero.symm, fun _ => rfl,
        PartOn.free.mpr hB, hF⟩, ?_, ?_⟩
      · refine (Finset.filter_eq_self.mpr fun e he => ?_).symm
        rw [hz.zero]; exact (hB.proper e he).1
      · simp [stateCost, hz.zero, freeCost_self]
    | succ j ih =>
      intro hj
      obtain ⟨s, h1, h2, h3⟩ := ih (by omega)
      have h4 := hz.lt hv (J := j) (by omega)
      have h5 : z (j+1) < 1 := (hz.lt hv hj).trans_le (hz.mem hv (by omega)).2
      obtain ⟨s₁, s₂, k1, k2, k3, k4, k5⟩ := h1.cut hf n h4 h5
      refine ⟨s₂, k2.weaken (fun _ => j.succ_ne_zero) id, ?_, ?_⟩
      · rw [k4, h2, Finset.filter_filter]
        exact Finset.filter_congr fun e _ => ⟨fun h => h.2, fun h => ⟨h4.le.trans h, h⟩⟩
      · have h6 : s₁.bins = within (z j) (z (j+1)) B := by
          rw [k3, h2, Finset.filter_filter]; rfl
        have h7 : val f n t A K z j w ≤ stateVal f n t (A j) w (z j) (z (j+1)) s₁ :=
          blockVal_le (hA j (by omega)) ht (k1.weaken id fun _ => by omega)
        rw [stateVal, h6] at h7
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
        change _ ≤ _ - t * C j at h7
        linarith
  obtain ⟨j, rfl⟩ : ∃ j, K = j+1 := ⟨K-1, by have := hz.pos; omega⟩
  obtain ⟨s, h1, h2, h3⟩ := key j (by omega)
  rw [← hz.one] at h1 h3
  have h6 : s.bins = within (z j) (z (j+1)) B := by
    rw [h2]
    refine Finset.filter_congr fun e he => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    rw [hz.one]; exact (hB.proper e he).2.2
  have h7 : val f n t A (j+1) z j w ≤ stateVal f n t (A j) w (z j) (z (j+1)) s :=
    blockVal_le (hA j (by omega)) ht (h1.weaken id (by simp))
  rw [stateVal, h6] at h7
  rw [Finset.sum_range_succ, total, Finset.sum_range_succ, mul_add]
  change _ ≤ _ - t * C j at h7
  change _ ≤ _ - (t * (∑ J ∈ Finset.range j, C J) + t * C j)
  linarith

end OracleCount.AlmostSure
