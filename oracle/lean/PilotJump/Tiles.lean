import PilotJump.Drop

/-! # Partitions with bins of nearly equal length

If the points of a finite set S are at least L apart, [a,c] can be cut into bins of lengths between
L/2 and L such that every point of S is a cut (`tile_exists`). -/

open MeasureTheory Set Filter
noncomputable section
namespace OracleCount.PilotJump
open KernelSlope GeneralPilot

variable {a c d L : ℝ} {S : Finset ℝ} {B B' : Bins} {g : ℝ → ℝ} {C : ℝ}

/-- B cuts [a,c] into bins of lengths between L/2 and L, and no point of S is inside a bin. -/
structure Tile (a c L : ℝ) (S : Finset ℝ) (B : Bins) : Prop where
  proper : ∀ e ∈ B, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ c
  len : ∀ e ∈ B, L/2 ≤ e.2 - e.1 ∧ e.2 - e.1 ≤ L
  free : ∀ e ∈ B, ∀ s ∈ S, s ∉ Ioo e.1 e.2
  sep : ∀ e ∈ B, ∀ e' ∈ B, e = e' ∨ e.2 ≤ e'.1 ∨ e'.2 ≤ e.1
  covers : ∀ t ∈ Ico a c, ∃ e ∈ B, t ∈ Ico e.1 e.2

theorem Tile.union (h : Tile a d L S B) (h' : Tile d c L S B') (had : a ≤ d) (hdc : d ≤ c) :
    Tile a c L S (B ∪ B') where
  proper e he := by
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨h1, h2, h3⟩ := h.proper e he; exact ⟨h1, h2, h3.trans hdc⟩
    · obtain ⟨h1, h2, h3⟩ := h'.proper e he; exact ⟨had.trans h1, h2, h3⟩
  len e he := (Finset.mem_union.1 he).elim (h.len e) (h'.len e)
  free e he := (Finset.mem_union.1 he).elim (h.free e) (h'.free e)
  sep e he e' he' := by
    rcases Finset.mem_union.1 he with he | he <;> rcases Finset.mem_union.1 he' with he' | he'
    · exact h.sep e he e' he'
    · exact Or.inr (Or.inl ((h.proper e he).2.2.trans (h'.proper e' he').1))
    · exact Or.inr (Or.inr ((h.proper e' he').2.2.trans (h'.proper e he).1))
    · exact h'.sep e he e' he'
  covers t ht := by
    rcases lt_or_ge t d with h1 | h1
    · obtain ⟨e, he, h2⟩ := h.covers t ⟨ht.1, h1⟩
      exact ⟨e, Finset.mem_union_left _ he, h2⟩
    · obtain ⟨e, he, h2⟩ := h'.covers t ⟨h1, ht.2⟩
      exact ⟨e, Finset.mem_union_right _ he, h2⟩

theorem Tile.one (hac : a < c) (hL : c - a = L) (hS : ∀ s ∈ S, s ∉ Ioo a c) : Tile a c L S {(a,c)} where
  proper e he := by rw [Finset.mem_singleton.1 he]; exact ⟨le_rfl, hac, le_rfl⟩
  len e he := by rw [Finset.mem_singleton.1 he]; constructor <;> simp only <;> linarith
  free e he := by rw [Finset.mem_singleton.1 he]; exact hS
  sep e he e' he' := Or.inl ((Finset.mem_singleton.1 he).trans (Finset.mem_singleton.1 he').symm)
  covers t ht := ⟨_, Finset.mem_singleton_self _, ht⟩

theorem tile_equal (hL : 0 < L) (hac : L ≤ c - a) (hS : ∀ s ∈ S, s ∉ Ioo a c) : ∃ B, Tile a c L S B := by
  set m := ⌈(c-a)/L⌉₊ with hm
  have h1 : 1 ≤ (c-a)/L := by rwa [le_div_iff₀ hL, one_mul]
  have m1 : (c-a)/L ≤ m := Nat.le_ceil _
  have m2 : (m:ℝ) < (c-a)/L + 1 := Nat.ceil_lt_add_one (by linarith)
  have m0 : (0:ℝ) < m := by linarith
  set w := (c-a)/m with hw
  have hwm : m*w = c-a := by rw [hw]; field_simp
  have e1 : (c-a)/L*L = c-a := div_mul_cancel₀ _ hL.ne'
  have w0 : 0 < w := div_pos (by linarith) m0
  have w1 : w ≤ L := by
    rw [hw, div_le_iff₀ m0]; nlinarith
  have w2 : L/2 ≤ w := by
    rw [hw, le_div_iff₀ m0]; nlinarith
  let x (i : ℕ) : ℝ := a + i*w
  have xs (i : ℕ) : x (i+1) - x i = w := by simp only [x]; push_cast; ring
  have xm {i j : ℕ} (h : i ≤ j) : x i ≤ x j := by
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    simp only [x]; nlinarith
  have x0 : x 0 = a := by simp [x]
  have xe : x m = c := by simp only [x]; linarith
  refine ⟨(Finset.range m).image fun i => (x i, x (i+1)), ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Finset.mem_image, Finset.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  · intro i hi
    exact ⟨x0 ▸ xm (Nat.zero_le i), by linarith [xs i], xe ▸ xm (by omega)⟩
  · intro i hi; rw [xs]; exact ⟨w2, w1⟩
  · intro i hi s hs h2
    refine hS s hs ⟨lt_of_le_of_lt (x0 ▸ xm (Nat.zero_le i)) h2.1, lt_of_lt_of_le h2.2 (xe ▸ xm (by omega))⟩
  · intro i hi j hj
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inr (Or.inl (xm h))
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inr (xm h))
  · intro t ht
    have h3 : 0 ≤ (t-a)/w := div_nonneg (by linarith [ht.1]) w0.le
    have h4 : (t-a)/w*w = t-a := div_mul_cancel₀ _ w0.ne'
    have h5 := Nat.floor_le h3
    have h6 := Nat.lt_floor_add_one ((t-a)/w)
    refine ⟨_, ⟨⌊(t-a)/w⌋₊, ?_, rfl⟩, ?_, ?_⟩
    · rw [Nat.floor_lt h3, div_lt_iff₀ w0, hwm]; linarith [ht.2]
    · simp only [x]; nlinarith
    · simp only [x]; push_cast; nlinarith

/-- **Bins of nearly equal length.** -/
theorem tile_exists (hL : 0 < L) (hS : ∀ p ∈ S, ∀ q ∈ S, p < q → L ≤ q - p) (ha : a ∈ S) (hc : c ∈ S)
    (hac : a < c) : ∃ B, Tile a c L S B := by
  suffices H : ∀ k : ℕ, ∀ a c : ℝ, a ∈ S → c ∈ S → a < c → (S.filter (· ∈ Ioo a c)).card ≤ k →
      ∃ B, Tile a c L S B from H _ a c ha hc hac le_rfl
  clear ha hc hac
  intro k
  induction k with
  | zero =>
    intro a c ha hc hac hk
    refine tile_equal hL (hS a ha c hc hac) fun s hs h => ?_
    exact absurd ((Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩).trans_le hk) (lt_irrefl 0)
  | succ k ih =>
    intro a c ha hc hac hk
    by_cases h : ∃ s ∈ S, s ∈ Ioo a c
    · obtain ⟨s, hs, h1⟩ := h
      have sub (u v : ℝ) (hu : a ≤ u) (hv : v ≤ c) (hns : s ∉ Ioo u v) :
          (S.filter (· ∈ Ioo u v)).card ≤ k := by
        have : (S.filter (· ∈ Ioo u v)).card < (S.filter (· ∈ Ioo a c)).card := by
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2
            ⟨s, Finset.mem_filter.2 ⟨hs, h1⟩, fun h2 => hns (Finset.mem_filter.1 h2).2⟩)
          obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
          exact Finset.mem_filter.2 ⟨q1, hu.trans_lt q2.1, q2.2.trans_le hv⟩
        omega
      obtain ⟨B, hB⟩ := ih a s ha hs h1.1 (sub a s le_rfl h1.2.le fun h => lt_irrefl _ h.2)
      obtain ⟨B', hB'⟩ := ih s c hs hc h1.2 (sub s c h1.1.le le_rfl fun h => lt_irrefl _ h.1)
      exact ⟨_, hB.union hB' h1.1.le h1.2.le⟩
    · push Not at h
      exact tile_equal hL (hS a ha c hc hac) h

theorem Tile.partition (h : Tile 0 1 L S B) : FreePartition B where
  proper := h.proper
  knots _ _ := ⟨trivial, trivial⟩
  sep := h.sep
  covers := h.covers

/-- An integral over [0,1] is the sum over the bins. -/
theorem int_bins (hB : FreePartition B) (hg : Integrable g unitVol) :
    ∑ e ∈ B, ∫ x, ind e x * g x ∂unitVol = ∫ x, g x ∂unitVol := by
  rw [← integral_finsetSum _ fun e _ => ?_]
  · have h1 : ∀ᵐ t ∂unitVol, t ≠ 1 := ae_restrict_of_ae (Measure.ae_ne volume 1)
    refine integral_congr_ae ?_
    filter_upwards [unit_ae, h1] with t ht ht1
    obtain ⟨e, he, hte⟩ := hB.covers t ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩
    exact sum_bins hB he hte fun _ => g t
  · exact hg.bdd_mul (c := 1) (ind_meas e).aestronglyMeasurable (ae_of_all _ fun x => ind_abs e x)

theorem Tile.card (h : Tile 0 1 L S B) (hL : 0 < L) : (B.card : ℝ) ≤ 2/L := by
  have := unitVol_isProb
  have h1 := int_bins (g := fun _ => 1) h.partition (integrable_const _)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h1
  have h2 : B.card * (L/2) ≤ ∑ e ∈ B, ∫ x, ind e x ∂unitVol := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun e he => ?_
    obtain ⟨p0, p1, p2⟩ := h.proper e he
    rw [unit_Ico p0 p1.le p2]; exact (h.len e he).1
  rw [le_div_iff₀ hL]; linarith

end OracleCount.PilotJump
