module

public import TameBins.SparseInterface
import Mathlib.Tactic

/-!
# The sparse law, deterministic part: greedy points

Facts about the greedy rule for a finite set of points: S4 and D5(2) of
`oracle/notes/sparse-lean.md`, and the number of greedy bins with `k` points as a number of last
points.
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Det
open TameBins.Greedy (IsBin Fits count sizeCount)

variable {Ξ I J : Set ℝ} {s t u p q x τ ξ : ℝ} {c k : ℕ} {l m : List (ℝ × ℕ)}

theorem num_mono (hΞ : Ξ.Finite) (h : ∀ ξ ∈ Ξ, ξ ∈ I → ξ ∈ J) : num Ξ I ≤ num Ξ J :=
  ncard_le_ncard (fun ξ hξ => ⟨hξ.1, h ξ hξ.1 hξ.2⟩) (hΞ.subset inter_subset_left)

theorem num_congr (h : ∀ ξ ∈ Ξ, ξ ∈ I ↔ ξ ∈ J) : num Ξ I = num Ξ J := by
  rw [num, num]; congr 1; ext ξ
  exact ⟨fun hξ => ⟨hξ.1, (h ξ hξ.1).1 hξ.2⟩, fun hξ => ⟨hξ.1, (h ξ hξ.1).2 hξ.2⟩⟩

theorem num_pos (hΞ : Ξ.Finite) : 1 ≤ num Ξ I ↔ ∃ ξ ∈ Ξ, ξ ∈ I := by
  rw [num, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, ncard_pos (hΞ.subset inter_subset_left)]
  exact ⟨fun ⟨ξ, h⟩ => ⟨ξ, h.1, h.2⟩, fun ⟨ξ, h1, h2⟩ => ⟨ξ, h1, h2⟩⟩

theorem num_lt (hΞ : Ξ.Finite) (h : ∀ ξ ∈ Ξ, ξ ∈ I → ξ ∈ J) (hξ : ξ ∈ Ξ) (h1 : ξ ∉ I)
    (h2 : ξ ∈ J) : num Ξ I < num Ξ J :=
  ncard_lt_ncard ⟨fun ξ hξ => ⟨hξ.1, h ξ hξ.1 hξ.2⟩, fun h3 => h1 (h3 ⟨hξ, h2⟩).2⟩
    (hΞ.subset inter_subset_left)

theorem num_single (hξ : ξ ∈ Ξ) : num Ξ {ξ} = 1 := by
  rw [num, inter_eq_right.2 (singleton_subset_iff.2 hξ), ncard_singleton]

theorem count_pos (hΞ : Ξ.Finite) : 1 ≤ count Ξ s t ↔ ∃ ξ ∈ Ξ, s < ξ ∧ ξ ≤ t := num_pos hΞ

/-! ### One greedy bin -/

/-- **S4(2).** The end is `c / 2` after the start, or a point. -/
theorem isBin_end (hΞ : Ξ.Finite) (h : IsBin Ξ s t c) : t = s + c / 2 ∨ t ∈ Ξ := by
  by_contra! hn
  have h1 : s + c / 2 < t := lt_of_le_of_ne (by linarith [h.half_le]) hn.1.symm
  obtain ⟨m, hm, hmax⟩ := exists_max_image (insert (s + c / 2) (Ξ ∩ Iio t)) id
    ((hΞ.subset inter_subset_left).insert _) (insert_nonempty _ _)
  have h2 : s + c / 2 ≤ m := hmax _ (mem_insert _ _)
  have h3 : m < t := by
    rcases hm with rfl | hm
    · exact h1
    · exact hm.2
  have h4 : count Ξ s m = c := by
    rw [← h.count_eq]
    refine num_congr fun ξ hξ => ⟨fun h5 => ⟨h5.1, h5.2.trans h3.le⟩, fun h5 => ⟨h5.1, ?_⟩⟩
    exact hmax ξ (mem_insert_of_mem _ ⟨hξ, lt_of_le_of_ne h5.2 fun h6 => hn.2 (h6 ▸ hξ)⟩)
  exact h.first m h3 ⟨by rw [h4]; exact h.pos, by rw [h4]; linarith⟩

/-- **S4(1).** Before the end there are too many points. -/
theorem isBin_inner (hΞ : Ξ.Finite) (h : IsBin Ξ s t c) (hk : 1 ≤ k) (hkc : k < c) :
    k + 1 ≤ count Ξ s (s + k / 2) := by
  have hkc' : (k : ℝ) < c := by exact_mod_cast hkc
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := h.first (s + k / 2) (by linarith [h.half_le])
  by_contra h2
  have h3 : count Ξ s (s + k / 2) = 0 := by
    by_contra h4
    refine h1 ⟨Nat.one_le_iff_ne_zero.2 h4, ?_⟩
    have : (count Ξ s (s + k / 2) : ℝ) ≤ k := by exact_mod_cast (by omega)
    linarith
  -- the first point after `s`
  have h4 : 1 ≤ count Ξ s t := h.fits.1
  obtain ⟨ξ₀, h5, h6, h7⟩ := (count_pos hΞ).1 h4
  obtain ⟨ξ, hξ, hmin⟩ := exists_min_image (Ξ ∩ Ioi s) id (hΞ.subset inter_subset_left)
    ⟨ξ₀, h5, h6⟩
  have h8 : s + k / 2 < ξ := by
    by_contra h9
    have := (count_pos hΞ).2 ⟨ξ, hξ.1, hξ.2, not_lt.1 h9⟩
    omega
  have h9 : count Ξ s ξ = 1 := by
    rw [← num_single hξ.1]
    exact num_congr fun η hη => ⟨fun h => le_antisymm h.2 (hmin η ⟨hη, h.1⟩),
      fun h => by rw [mem_singleton_iff.1 h]; exact ⟨hξ.2, le_rfl⟩⟩
  have h10 : t ≤ ξ := not_lt.1 fun h => h.not_ge (not_lt.1 fun h' =>
    (‹IsBin Ξ s t c›).first ξ h ⟨h9.ge, by rw [h9]; push_cast; linarith⟩)
  have h11 : count Ξ s t ≤ count Ξ s ξ := num_mono hΞ fun η _ h => ⟨h.1, h.2.trans h10⟩
  rw [h.count_eq, h9] at h11
  omega

/-! ### Greedy points -/

/-- `u` is a greedy point. -/
def Reach (Ξ : Set ℝ) (u : ℝ) : Prop := ∃ l, Greedy.Bins Ξ 0 l u

theorem Reach.step (h : Reach Ξ s) (h' : IsBin Ξ s t c) : Reach Ξ t :=
  h.elim fun _ hl => ⟨_, hl.append (.cons h' (.nil _))⟩

/-- Of two places that are reached from `s` the left one comes first. -/
theorem bins_between (h : Greedy.Bins Ξ s l p) (h' : Greedy.Bins Ξ s m q) (hpq : p ≤ q) :
    ∃ m', Greedy.Bins Ξ p m' q := by
  induction h generalizing m with
  | nil => exact ⟨_, h'⟩
  | cons h1 h2 ih =>
    cases h' with
    | nil => exact absurd (h1.lt.trans_le (h2.le.trans hpq)) (lt_irrefl _)
    | cons g1 g2 =>
      obtain ⟨rfl, -⟩ := h1.unique g1
      exact ih g2 hpq

theorem Reach.next (h : Reach Ξ p) (h' : Reach Ξ q) (hpq : p < q) (hb : IsBin Ξ p t c) :
    t ≤ q := by
  obtain ⟨l, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  obtain ⟨m', h1⟩ := bins_between h h' hpq.le
  cases h1 with
  | nil => exact absurd hpq (lt_irrefl _)
  | cons g1 g2 => exact (hb.unique g1).1 ▸ g2.le

/-- Greedy points after a point differ from an earlier point by a multiple of `1 / 2`. -/
theorem bins_half (hΞ : Ξ.Finite) (h : Greedy.Bins Ξ p l q) {p₀ : ℝ}
    (hp : ∃ ξ ∈ Ξ, p₀ ≤ ξ ∧ ξ ≤ p ∧ ∃ m : ℤ, p = ξ + m / 2) :
    ∃ ξ ∈ Ξ, p₀ ≤ ξ ∧ ξ ≤ q ∧ ∃ m : ℤ, q = ξ + m / 2 := by
  induction h with
  | nil => exact hp
  | @cons s t u c l h1 h2 ih =>
    obtain ⟨ξ, hξ, h3, h4, m, h5⟩ := hp
    refine ih ?_
    rcases isBin_end hΞ h1 with h6 | h6
    · exact ⟨ξ, hξ, h3, h4.trans h1.lt.le, m + c, by rw [h6, h5]; push_cast; ring⟩
    · exact ⟨t, h6, h3.trans (h4.trans h1.lt.le), le_rfl, 0, by simp⟩

/-- The last greedy point up to `x`. -/
theorem exists_last (hΞ : Ξ.Finite) (hx : 0 ≤ x) (hτ : τ ∈ Ξ) (hxτ : x < τ) :
    ∃ s ≤ x, Reach Ξ s ∧ ∃ t c, IsBin Ξ s t c ∧ x < t := by
  have key : ∀ N : ℕ, ∀ s ≤ x, Reach Ξ s → num Ξ (Ioi s) ≤ N →
      ∃ s ≤ x, Reach Ξ s ∧ ∃ t c, IsBin Ξ s t c ∧ x < t := by
    intro N
    induction N with
    | zero =>
      intro s hs _ hN
      have := (num_pos hΞ).2 ⟨τ, hτ, mem_Ioi.2 (hs.trans_lt hxτ)⟩
      omega
    | succ N ih =>
      intro s hs hr hN
      obtain ⟨t, c, hb⟩ := Greedy.exists_isBin hΞ ⟨τ, hτ, hs.trans_lt hxτ⟩
      rcases lt_or_ge x t with h1 | h1
      · exact ⟨s, hs, hr, t, c, hb, h1⟩
      · obtain ⟨ξ, h2, h3, h4⟩ := (count_pos hΞ).1 hb.fits.1
        have : num Ξ (Ioi t) < num Ξ (Ioi s) := num_lt hΞ
          (fun η _ h => hb.lt.trans h) h2 (not_lt.2 h4) h3
        exact ih t h1 (hr.step hb) (by omega)
  exact key _ 0 hx ⟨[], .nil _⟩ le_rfl

/-! ### A long gap after a place with few points before it -/

/-- The gap `(x, τ)` of (G1): it is long, `τ` is a point, and there are few points before `x`. -/
structure Site (Ξ : Set ℝ) (B : ℕ) (x τ : ℝ) : Prop where
  mem : τ ∈ Ξ
  far : x + (B + 3) ≤ τ
  empty : ∀ ξ ∈ Ξ, x < ξ → τ ≤ ξ
  guard : ∀ a, 0 ≤ a → a ≤ x → (num Ξ (Icc a x) : ℝ) ≤ 3 / 2 * (x - a) + B

/-- **Lemma D5(2).** The end of the gap is a greedy point. -/
theorem Site.reach {B : ℕ} (hΞ : Ξ.Finite) (h : Site Ξ B x τ) (hx : 0 ≤ x) : Reach Ξ τ := by
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  have hf := h.far
  have one : ∀ s, s < τ → (∀ ξ ∈ Ξ, s < ξ → τ ≤ ξ) → count Ξ s τ = 1 := fun s hs h1 => by
    rw [← num_single h.mem]
    exact num_congr fun η hη => ⟨fun h => le_antisymm h.2 (h1 η hη h.1),
      fun h => by rw [mem_singleton_iff.1 h]; exact ⟨hs, le_rfl⟩⟩
  -- the bin that ends at `τ`
  have last : ∀ s, 1 / 2 ≤ τ - s → (∀ ξ ∈ Ξ, s < ξ → τ ≤ ξ) → IsBin Ξ s τ 1 := fun s hs h1 => by
    have h2 := one s (by linarith) h1
    refine ⟨h2, ⟨h2.ge, by rw [h2]; push_cast; linarith⟩, fun t' ht hf => ?_⟩
    obtain ⟨ξ, h3, h4, h5⟩ := (count_pos hΞ).1 hf.1
    linarith [h1 ξ h3 h4]
  obtain ⟨s, hs, hr, t, c, hb, hxt⟩ := exists_last hΞ hx h.mem (by linarith)
  have hs0 : 0 ≤ s := hr.elim fun _ h => h.le
  by_cases h0 : ∀ ξ ∈ Ξ, s < ξ → x < ξ
  · exact hr.step (last s (by linarith) fun ξ hξ h1 => h.empty ξ hξ (h0 ξ hξ h1))
  push Not at h0
  obtain ⟨ξ, hξ, h1, h2⟩ := h0
  set k : ℕ := ⌈2 * (x - s)⌉₊ + B with hk
  have h3 : (k : ℝ) = ⌈2 * (x - s)⌉₊ + B := by rw [hk]; push_cast; rfl
  have h4 := Nat.le_ceil (2 * (x - s))
  have h5 := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * (x - s))
  have h6 : count Ξ s (s + k / 2) ≤ num Ξ (Icc s x) := num_mono hΞ fun η hη h7 =>
    ⟨h7.1.le, not_lt.1 fun h8 => by linarith [h.empty η hη h8, h7.2]⟩
  have h7 : (count Ξ s (s + k / 2) : ℝ) ≤ 3 / 2 * (x - s) + B :=
    (Nat.cast_le.2 h6).trans (h.guard s hs0 hs)
  have h8 : Fits Ξ s (s + k / 2) :=
    ⟨(count_pos hΞ).2 ⟨ξ, hξ, h1, by linarith⟩, by linarith⟩
  have h9 : t ≤ s + k / 2 := not_lt.1 fun h => hb.first _ h h8
  exact (hr.step hb).step (last t (by linarith) fun η hη h10 => h.empty η hη (hxt.trans h10))

/-! ### Greedy bins and their last points -/

/-- `ξ` is the last point of `(s, t]`. -/
def LastPt (Ξ : Set ℝ) (s t ξ : ℝ) : Prop := ξ ∈ Ξ ∧ s < ξ ∧ ξ ≤ t ∧ ∀ η ∈ Ξ, η ≤ t → η ≤ ξ

/-- `ξ` is the last point of a greedy bin with `k` points that is reached from `s` and ends in
`(s, u]`. -/
def GreedyAt (Ξ : Set ℝ) (s u : ℝ) (k : ℕ) (ξ : ℝ) : Prop :=
  ∃ p t, (∃ m, Greedy.Bins Ξ s m p) ∧ IsBin Ξ p t k ∧ t ≤ u ∧ LastPt Ξ p t ξ

theorem exists_lastPt (hΞ : Ξ.Finite) (h : IsBin Ξ s t c) : ∃ ξ, LastPt Ξ s t ξ := by
  obtain ⟨ξ₀, h5, h6, h7⟩ := (count_pos hΞ).1 h.fits.1
  obtain ⟨ξ, hξ, hmax⟩ := exists_max_image (Ξ ∩ Iic t) id (hΞ.subset inter_subset_left)
    ⟨ξ₀, h5, h7⟩
  exact ⟨ξ, hξ.1, h6.trans_le (hmax ξ₀ ⟨h5, h7⟩), hξ.2, fun η h1 h2 => hmax η ⟨h1, h2⟩⟩

/-- The number of greedy bins with `k` points is the number of their last points. -/
theorem sizeCount_eq (hΞ : Ξ.Finite) (h : Greedy.Bins Ξ s l u) (k : ℕ) :
    sizeCount l k = {ξ | GreedyAt Ξ s u k ξ}.ncard := by
  induction h with
  | nil s =>
    have : {ξ | GreedyAt Ξ s s k ξ} = ∅ := by
      ext ξ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨p, t, ⟨m, h1⟩, h2, h3, -⟩
      linarith [h1.le, h2.lt]
    rw [this, ncard_empty]; rfl
  | @cons s t u c l h1 h2 ih =>
    obtain ⟨ξ₀, h3⟩ := exists_lastPt hΞ h1
    have hs : {ξ | GreedyAt Ξ s u k ξ} =
        {ξ | ξ = ξ₀ ∧ c = k} ∪ {ξ | GreedyAt Ξ t u k ξ} := by
      ext ξ
      simp only [mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨p, t', ⟨m, g1⟩, g2, g3, g4⟩
        cases g1 with
        | nil =>
          obtain ⟨rfl, rfl⟩ := h1.unique g2
          exact .inl ⟨le_antisymm (h3.2.2.2 ξ g4.1 g4.2.2.1) (g4.2.2.2 ξ₀ h3.1 h3.2.2.1), rfl⟩
        | cons g5 g6 =>
          obtain ⟨rfl, -⟩ := h1.unique g5
          exact .inr ⟨p, t', ⟨_, g6⟩, g2, g3, g4⟩
      · rintro (⟨rfl, rfl⟩ | ⟨p, t', ⟨m, g1⟩, g2, g3, g4⟩)
        · exact ⟨s, t, ⟨_, .nil _⟩, h1, h2.le, h3⟩
        · exact ⟨p, t', ⟨_, .cons h1 g1⟩, g2, g3, g4⟩
    have hfin : {ξ | GreedyAt Ξ t u k ξ}.Finite :=
      hΞ.subset fun ξ ⟨p, t', _, _, _, g4⟩ => g4.1
    have hfin' : {ξ | ξ = ξ₀ ∧ c = k}.Finite := (finite_singleton ξ₀).subset fun ξ h => h.1
    rw [hs, ncard_union_eq ?_ hfin' hfin, ← ih, sizeCount, List.countP_cons, add_comm]
    · congr 1
      by_cases hck : c = k <;> simp [hck]
    · refine disjoint_left.2 ?_
      rintro ξ ⟨rfl, -⟩ ⟨p, t', ⟨m, g1⟩, g2, g3, g4⟩
      linarith [g1.le, g4.2.1, h3.2.2.1]

/-- The bins of the list `Upto` are all greedy bins that end up to `T`. -/
theorem greedyAt_upto {T : ℝ} (hu : u ≤ T) (h : Greedy.Bins Ξ 0 l u)
    (hT : ∀ t c, IsBin Ξ u t c → T < t) (k : ℕ) (ξ : ℝ) :
    GreedyAt Ξ 0 u k ξ ↔ GreedyAt Ξ 0 T k ξ := by
  refine ⟨fun ⟨p, t, h1, h2, h3, h4⟩ => ⟨p, t, h1, h2, h3.trans hu, h4⟩,
    fun ⟨p, t, h1, h2, h3, h4⟩ => ⟨p, t, h1, h2, ?_, h4⟩⟩
  rcases lt_trichotomy p u with h5 | h5 | h5
  · exact Reach.next h1 ⟨_, h⟩ h5 h2
  · subst h5; exact absurd (hT t k h2) h3.not_gt
  · obtain ⟨m, h1⟩ := h1
    obtain ⟨m', h6⟩ := bins_between h h1 h5.le
    cases h6 with
    | nil => exact absurd h5 (lt_irrefl _)
    | cons g1 g2 => linarith [hT _ _ g1, g2.le, h2.lt]

end TameBins.Sparse.Det
