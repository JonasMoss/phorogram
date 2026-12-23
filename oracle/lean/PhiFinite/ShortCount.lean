module

public import PhiFinite.KinkDefs
import Mathlib.Tactic

/-! # Where the short bins lie, for one path

The deterministic part of Lemma 8(a) of `oracle/notes/phi-law-finite.md`. The range from 0 to M is
cut into intervals of H cells. An interval that meets a short bin is of one of three kinds: it
contains an end of a long bin, or the path makes a small step over it, or the bins inside it cost
much. The third claim follows from the squares alone (`mid_sq`), so Lemma 1 is not needed. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open scoped Classical
variable {c : ℕ → ℕ → ℝ} {P : Finset ℕ} {δ ρ Y : ℝ} {g : ℕ → ℝ} {H M : ℕ}

/-! ### Bins and cells -/

/-- A cell is in one bin only. -/
theorem next_unique {a b a' b' k : ℕ} (h : Next P a b) (h' : Next P a' b') (h1 : a ≤ k)
    (h2 : k < b) (h3 : a' ≤ k) (h4 : k < b') : a = a' ∧ b = b' := by
  have e1 := h.2.2.2 a' h'.1
  have e2 := h'.2.2.2 a h.1
  have e3 := h.2.2.2 b' h'.2.1
  have e4 := h'.2.2.2 b h.2.1
  omega

/-- Every cell is in a bin. -/
theorem next_cover {m k : ℕ} (hk : k < m) : ∃ a b, Next (pts c m) a b ∧ a ≤ k ∧ k < b := by
  induction m using chain_ind c with
  | h0 => omega
  | hs m hm ih =>
    have h1 := prev_lt c hm
    rw [pts_pos c hm]
    rcases lt_or_ge k (prev c m) with h | h
    · obtain ⟨a, b, h2, h3, h4⟩ := ih h
      refine ⟨a, b, ⟨Finset.mem_insert_of_mem h2.1, Finset.mem_insert_of_mem h2.2.1, h2.2.2.1,
        fun x hx => ?_⟩, h3, h4⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact .inr ((pts_le h2.2.1).trans h1.le)
      · exact h2.2.2.2 x hx
    · refine ⟨prev c m, m, ⟨Finset.mem_insert_of_mem (pts_self c _), Finset.mem_insert_self _ _, h1,
        fun x hx => ?_⟩, h, hk⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact .inr le_rfl
      · exact .inl (pts_le hx)

/-- The bins shorter than ρ. -/
def shortBins (δ ρ : ℝ) (P : Finset ℕ) : Finset (ℕ × ℕ) :=
  (P ×ˢ P).filter fun x => Next P x.1 x.2 ∧ δ * ((x.2:ℝ) - x.1) < ρ

/-- The other bins. -/
def longBins (δ ρ : ℝ) (P : Finset ℕ) : Finset (ℕ × ℕ) :=
  (P ×ˢ P).filter fun x => Next P x.1 x.2 ∧ ρ ≤ δ * ((x.2:ℝ) - x.1)

theorem mem_short {x : ℕ × ℕ} :
    x ∈ shortBins δ ρ P ↔ Next P x.1 x.2 ∧ δ * ((x.2:ℝ) - x.1) < ρ := by
  rw [shortBins, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩

theorem mem_long {x : ℕ × ℕ} :
    x ∈ longBins δ ρ P ↔ Next P x.1 x.2 ∧ ρ ≤ δ * ((x.2:ℝ) - x.1) := by
  rw [longBins, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩

/-- The cells of a set of bins. -/
theorem bins_card (B : Finset (ℕ × ℕ)) (hB : ∀ x ∈ B, Next P x.1 x.2) :
    ∑ x ∈ B, δ * ((x.2:ℝ) - x.1) = δ * (B.biUnion fun x => Finset.Ico x.1 x.2).card := by
  rw [Finset.card_biUnion, Nat.cast_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.card_Ico, Nat.cast_sub (hB x hx).2.2.1.le]
  · intro x hx y hy hxy
    refine Finset.disjoint_left.2 fun k h1 h2 => ?_
    rw [Finset.mem_Ico] at h1 h2
    have := next_unique (hB x hx) (hB y hy) h1.1 h1.2 h2.1 h2.2
    exact hxy (Prod.ext this.1 this.2)

/-- All bins together. -/
theorem bins_le (hδ : 0 ≤ δ) (B : Finset (ℕ × ℕ)) (hB : ∀ x ∈ B, Next P x.1 x.2)
    (hP : ∀ k ∈ P, k ≤ M) : ∑ x ∈ B, δ * ((x.2:ℝ) - x.1) ≤ δ * M := by
  rw [bins_card B hB]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) hδ
  calc _ ≤ (Finset.range M).card := Finset.card_le_card fun k hk => by
        obtain ⟨x, hx, h⟩ := Finset.mem_biUnion.1 hk
        have := hP _ (hB x hx).2.1
        rw [Finset.mem_Ico] at h; rw [Finset.mem_range]; omega
    _ = M := Finset.card_range M

theorem shortLen_nonneg (hδ : 0 ≤ δ) : 0 ≤ shortLen δ ρ P :=
  Finset.sum_nonneg fun x hx => by
    have h1 : (x.1:ℝ) ≤ x.2 := Nat.cast_le.2 (mem_short.1 hx).1.2.2.1.le
    exact mul_nonneg hδ (by linarith)

theorem shortLen_le (hδ : 0 ≤ δ) (hP : ∀ k ∈ P, k ≤ M) : shortLen δ ρ P ≤ δ * M :=
  bins_le hδ (shortBins δ ρ P) (fun _ hx => (mem_short.1 hx).1) hP

theorem shortLen_mono (hδ : 0 ≤ δ) {ρ' : ℝ} (h : ρ ≤ ρ') : shortLen δ ρ P ≤ shortLen δ ρ' P := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (s := shortBins δ ρ P) (t := shortBins δ ρ' P)
    (fun x hx => ?_) fun x hx _ => ?_
  · have := mem_short.1 hx
    exact mem_short.2 ⟨this.1, this.2.trans_le h⟩
  · have h1 : (x.1:ℝ) ≤ x.2 := Nat.cast_le.2 (mem_short.1 hx).1.2.2.1.le
    exact mul_nonneg hδ (by linarith)

/-- The number of long bins, with a second threshold ρ' ≥ ρ. The bins between the two thresholds
are counted by their length. -/
theorem long_card (hδ : 0 ≤ δ) (hρ : 0 < ρ) {ρ' : ℝ} (hρ' : ρ ≤ ρ') (hP : ∀ k ∈ P, k ≤ M) :
    ((longBins δ ρ P).card : ℝ) ≤
      δ * M / ρ' + (shortLen δ ρ' P - shortLen δ ρ P) / ρ := by
  set mid := (P ×ˢ P).filter fun x : ℕ × ℕ => Next P x.1 x.2 ∧ ρ ≤ δ * ((x.2:ℝ) - x.1) ∧
    δ * ((x.2:ℝ) - x.1) < ρ' with hm
  have h1 : longBins δ ρ P ⊆ longBins δ ρ' P ∪ mid := by
    intro x hx
    have h := mem_long.1 hx
    rcases le_or_gt ρ' (δ * ((x.2:ℝ) - x.1)) with h2 | h2
    · exact Finset.mem_union_left _ (mem_long.2 ⟨h.1, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hx).1, h.1, h.2, h2⟩)
  have h2 : ((longBins δ ρ' P).card : ℝ) ≤ δ * M / ρ' := by
    rw [le_div_iff₀ (hρ.trans_le hρ'), ← nsmul_eq_mul]
    exact (Finset.card_nsmul_le_sum _ _ _ fun x hx => (mem_long.1 hx).2).trans
      (bins_le hδ _ (fun x hx => (mem_long.1 hx).1) hP)
  have h3 : shortLen δ ρ' P = shortLen δ ρ P + ∑ x ∈ mid, δ * ((x.2:ℝ) - x.1) := by
    change ∑ x ∈ shortBins δ ρ' P, _ = ∑ x ∈ shortBins δ ρ P, _ + _
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [shortBins, hm, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨h4, h5, h6⟩
        rcases lt_or_ge (δ * ((x.2:ℝ) - x.1)) ρ with h7 | h7
        · exact .inl ⟨h4, h5, h7⟩
        · exact .inr ⟨h4, h5, h7, h6⟩
      · rintro (⟨h4, h5, h6⟩ | ⟨h4, h5, -, h6⟩)
        · exact ⟨h4, h5, h6.trans_le hρ'⟩
        · exact ⟨h4, h5, h6⟩
    · rw [Finset.disjoint_left]
      intro x h4 h5
      exact absurd (mem_short.1 h4).2 (not_lt.2 (Finset.mem_filter.1 h5).2.2.1)
  have h4 : (mid.card : ℝ) ≤ (shortLen δ ρ' P - shortLen δ ρ P) / ρ := by
    rw [le_div_iff₀ hρ, h3, add_sub_cancel_left, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x hx => (Finset.mem_filter.1 hx).2.2.1
  have h5 : ((longBins δ ρ P).card : ℝ) ≤ (longBins δ ρ' P).card + mid.card := by
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  linarith

/-! ### Dear intervals -/

/-- The bins between two points in the r-th interval cost at least κ. -/
def DearIn (c : ℕ → ℕ → ℝ) (κ : ℝ) (H M r : ℕ) : Prop :=
  ∃ u ∈ pts c M, ∃ v ∈ pts c M, H * r ≤ u ∧ u ≤ v ∧ v ≤ H * (r+1) ∧ κ ≤ opt c v - opt c u

theorem short_zero (c : ℕ → ℕ → ℝ) (m : ℕ) : 0 ∈ pts c m := by
  induction m using chain_ind c with
  | h0 => rw [pts_zero]; exact Finset.mem_singleton_self 0
  | hs m hm ih => rw [pts_pos c hm]; exact Finset.mem_insert_of_mem ih

theorem opt_le_of_pts (hc : ∀ i j, i < j → j ≤ M → 0 ≤ c i j) {u v : ℕ} (hu : u ∈ pts c M)
    (hv : v ∈ pts c M) (h : u ≤ v) : opt c u ≤ opt c v :=
  (pts_cost (fun i j h1 h2 => hc i j h1 (h2.trans (pts_le hv))) (pts_sub hv hu h)).2

theorem dear_count (hc : ∀ i j, i < j → j ≤ M → 0 ≤ c i j) (κ : ℝ) (N : ℕ) :
    ∀ w ∈ pts c M, H * N ≤ w →
      (((Finset.range N).filter (DearIn c κ H M)).card : ℝ) * κ ≤ opt c w := by
  induction N with
  | zero =>
    intro w hw _
    have := (pts_cost (fun i j h1 h2 => hc i j h1 (h2.trans (pts_le hw)))
      (pts_sub hw (short_zero c M) (Nat.zero_le w))).2
    rw [opt_zero] at this
    simpa using this
  | succ N ih =>
    intro w hw hN
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · obtain ⟨u, hu, v, hv, h1, h2, h3, h4⟩ := h
      rw [Finset.card_insert_of_notMem (by simp)]
      have h5 := ih u hu h1
      have h6 := opt_le_of_pts hc hv hw (h3.trans hN)
      push_cast; linarith
    · exact ih w hw ((Nat.mul_le_mul_left H N.le_succ).trans hN)

/-! ### The count -/

/-- The path makes a small step from the first to the last piece of length ρ of an interval. -/
def flatStep (δ ρ Y : ℝ) (H x : ℕ) : Set (ℕ → ℝ) :=
  {g | ∃ u v : ℕ, x ≤ u ∧ δ * ((u:ℝ) - x) ≤ ρ ∧ v ≤ x + H ∧
    δ * ((x:ℝ) + H - v) ≤ ρ ∧ √δ * |psum g v - psum g u| ≤ Y * (δ * H)}

/-- **Short bins of one path.** -/
theorem short_le (hδ : 0 < δ) (hY : 0 < Y) (hH : 0 < H) (hρ : 2 * ρ ≤ δ * H)
    (hc : ∀ a b, a < b → b ≤ M → (psum g b - psum g a)^2 / ((b:ℝ) - a) ≤ c a b) :
    shortLen δ ρ (pts c M) ≤
      δ * H * (((Finset.range (M/H)).filter fun r => g ∈ flatStep δ ρ Y H (H*r)).card + 1 +
        2 * (longBins δ ρ (pts c M)).card) + opt c M / Y^2 := by
  have hc0 : ∀ i j, i < j → j ≤ M → 0 ≤ c i j := fun i j h1 h2 => by
    have : (i:ℝ) < j := Nat.cast_lt.2 h1
    exact (div_nonneg (sq_nonneg _) (by linarith)).trans (hc i j h1 h2)
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  set P := pts c M with hP
  set κ := Y^2 * (δ * H) with hκ
  have hκ0 : 0 < κ := by positivity
  set F := (Finset.range (M/H)).filter fun r => g ∈ flatStep δ ρ Y H (H*r)
  set D := (Finset.range (M/H)).filter (DearIn c κ H M)
  set L := longBins δ ρ P
  set E := (L.image fun x => x.1/H) ∪ L.image fun x => x.2/H
  set K := (shortBins δ ρ P).biUnion fun x => Finset.Ico x.1 x.2
  have h1 : shortLen δ ρ P = δ * K.card :=
    bins_card (shortBins δ ρ P) fun x hx => (mem_short.1 hx).1
  have h2 : K ⊆ (insert (M/H) (F ∪ D ∪ E)).biUnion fun r => Finset.Ico (H*r) (H*r+H) := by
    intro k hk
    obtain ⟨⟨a, b⟩, hx, hk⟩ := Finset.mem_biUnion.1 hk
    obtain ⟨hab, -⟩ := mem_short.1 hx
    rw [Finset.mem_Ico] at hk
    simp only at hab hk
    have hbM := pts_le hab.2.1
    have e1 := Nat.div_add_mod k H
    have e2 := Nat.mod_lt k hH
    refine Finset.mem_biUnion.2 ⟨k/H, ?_, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
    have h3 : k/H ≤ M/H := Nat.div_le_div_right (by omega)
    rcases h3.eq_or_lt with h3 | h3
    · rw [h3]; exact Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem ?_
    set r := k/H
    have hrM : H*r + H ≤ M := by
      have := (Nat.mul_le_mul_left H (Nat.succ_le_of_lt h3)).trans (Nat.mul_div_le M H)
      rwa [Nat.mul_succ] at this
    by_cases hE : r ∈ E
    · exact Finset.mem_union_right _ hE
    refine Finset.mem_union_left _ ?_
    -- all cells are in short bins
    have key {l : ℕ} (h4 : H*r ≤ l) (h5 : l < H*r+H) : ∃ a b, Next P a b ∧ a ≤ l ∧ l < b ∧
        δ * ((b:ℝ) - a) < ρ := by
      obtain ⟨a', b', h6, h7, h8⟩ := next_cover (c := c) (m := M) (k := l) (by omega)
      refine ⟨a', b', h6, h7, h8, ?_⟩
      by_contra! h9
      have hL : (a', b') ∈ L := mem_long.2 ⟨h6, h9⟩
      have f1 := hab.2.2.2 a' h6.1
      have f2 := h6.2.2.2 a hab.1
      by_cases h10 : b ≤ a'
      · refine hE (Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, hL, ?_⟩))
        exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [mul_comm, Nat.mul_succ]; omega)
      by_cases h11 : b' ≤ a
      · refine hE (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hL, ?_⟩))
        exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [mul_comm, Nat.mul_succ]; omega)
      have h12 : a = a' := by omega
      subst h12
      have f3 := hab.2.2.2 b' h6.2.1
      have f4 := h6.2.2.2 b hab.2.1
      have h13 := hab.2.2.1
      have h14 : b = b' := by omega
      subst h14
      exact absurd (mem_short.1 hx).2 (not_lt.2 h9)
    obtain ⟨a₀, u, hu, h4, h5, h6⟩ := key (l := H*r) le_rfl (by omega)
    obtain ⟨v, b₁, hv, h7, h8, h9⟩ := key (l := H*r+H-1) (by omega) (by omega)
    have r1 : ((H*r:ℕ):ℝ) = H*r := by push_cast; ring
    have c1 : δ * ((u:ℝ) - (H*r:ℕ)) < ρ := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hδ.le) h6
      have : (a₀:ℝ) ≤ (H*r:ℕ) := Nat.cast_le.2 h4
      linarith
    have c2 : δ * (((H*r:ℕ):ℝ) + H - v) < ρ := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hδ.le) h9
      have : ((H*r+H:ℕ):ℝ) ≤ b₁ := Nat.cast_le.2 (by omega)
      push_cast at this ⊢; linarith
    have c3 : u < v := by
      have h10 : 0 < δ * ((v:ℝ) - u) := by nlinarith
      have := pos_of_mul_pos_right h10 hδ.le
      exact_mod_cast sub_pos.1 this
    have hr : r ∈ Finset.range (M/H) := Finset.mem_range.2 h3
    by_cases hg : g ∈ flatStep δ ρ Y H (H*r)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hr, hg⟩)
    refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hr, u, hu.2.1, v, hv.1, by omega, c3.le,
      by rw [Nat.mul_succ]; omega, ?_⟩)
    have h10 : Y * (δ * H) < √δ * |psum g v - psum g u| := by
      by_contra! h
      exact hg ⟨u, v, by omega, c1.le, by omega, c2.le, h⟩
    refine le_trans ?_ (mid_sq hc hv.1 hu.2.1 c3)
    have c4 : (0:ℝ) < (v:ℝ) - u := sub_pos.2 (Nat.cast_lt.2 c3)
    have c5 : (v:ℝ) - u ≤ H := by
      have : ((v:ℕ):ℝ) ≤ ((u + H : ℕ):ℝ) := Nat.cast_le.2 (by omega)
      push_cast at this; linarith
    rw [le_div_iff₀ c4]
    have h11 := mul_self_le_mul_self (by positivity) h10.le
    have h12 : √δ * |psum g v - psum g u| * (√δ * |psum g v - psum g u|) =
        δ * (psum g v - psum g u)^2 := by
      rw [← sq_abs (psum g v - psum g u)]
      linear_combination |psum g v - psum g u|^2 * Real.mul_self_sqrt hδ.le
    rw [h12] at h11
    refine le_of_mul_le_mul_left ?_ hδ
    calc δ * (κ * ((v:ℝ) - u)) ≤ δ * (κ * H) := by gcongr
      _ = Y * (δ * H) * (Y * (δ * H)) := by rw [hκ]; ring
      _ ≤ _ := h11
  have h3 : K.card ≤ (F.card + D.card + 2 * L.card + 1) * H := by
    refine (Finset.card_le_card h2).trans
      ((Finset.card_biUnion_le_card_mul _ _ H fun r _ => ?_).trans (Nat.mul_le_mul_right H ?_))
    · rw [Nat.card_Ico]; omega
    · refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      have g1 := Finset.card_union_le (F ∪ D) E
      have g2 := Finset.card_union_le F D
      have g3 := Finset.card_union_le (L.image fun x => x.1/H) (L.image fun x => x.2/H)
      have g4 := Finset.card_image_le (s := L) (f := fun x => x.1/H)
      have g5 := Finset.card_image_le (s := L) (f := fun x => x.2/H)
      change E.card ≤ _ at g3
      omega
  have h4 : (D.card:ℝ) * κ ≤ opt c M := dear_count hc0 κ (M/H) M (pts_self c M) (Nat.mul_div_le M H)
  have h5 : δ * H * D.card ≤ opt c M / Y^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = (D.card:ℝ) * κ := by rw [hκ]; ring
      _ ≤ _ := h4
  have h6 : (K.card:ℝ) ≤ (F.card + D.card + 2 * L.card + 1) * H := by exact_mod_cast h3
  rw [h1]
  calc δ * K.card ≤ δ * ((F.card + D.card + 2 * L.card + 1) * H) := by gcongr
    _ = δ * H * (F.card + 1 + 2 * L.card) + δ * H * D.card := by ring
    _ ≤ _ := by linarith

end OracleCount.PhiFinite
