module

public import PhiFinite.RoundDefs
public import PhiFinite.FirmPath
import Mathlib.Tactic

/-! # Sums over the interior knots

`knotSum_pts`: for the points of the optimal chain, `knotSum` is `MeshExcess.knotSum`. The other
statements are the usual rules for sums. -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {P Q : Finset ℕ} {f f' : ℕ → ℕ → ℕ → ℝ} {c : ℕ → ℕ → ℝ} {m n x y : ℕ}

theorem knotSum_le (h : ∀ i p j, Next P i p → Next P p j → f i p j ≤ f' i p j) :
    knotSum P f ≤ knotSum P f' := by
  classical
  unfold knotSum
  exact Finset.sum_le_sum fun x hx => h _ _ _ (Finset.mem_filter.1 hx).2.1
    (Finset.mem_filter.1 hx).2.2

theorem knotSum_eq (h : ∀ i p j, Next P i p → Next P p j → f i p j = f' i p j) :
    knotSum P f = knotSum P f' :=
  le_antisymm (knotSum_le fun i p j h1 h2 => (h i p j h1 h2).le)
    (knotSum_le fun i p j h1 h2 => (h i p j h1 h2).ge)

theorem knotSum_nonneg (h : ∀ i p j, Next P i p → Next P p j → 0 ≤ f i p j) : 0 ≤ knotSum P f := by
  classical
  unfold knotSum
  exact Finset.sum_nonneg fun x hx => h _ _ _ (Finset.mem_filter.1 hx).2.1
    (Finset.mem_filter.1 hx).2.2

theorem knotSum_add (P : Finset ℕ) (f f' : ℕ → ℕ → ℕ → ℝ) :
    knotSum P (fun i p j => f i p j + f' i p j) = knotSum P f + knotSum P f' := by
  classical
  unfold knotSum
  exact Finset.sum_add_distrib

theorem knotSum_mul (P : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) (r : ℝ) :
    knotSum P (fun i p j => r * f i p j) = r * knotSum P f := by
  classical
  unfold knotSum
  exact (Finset.mul_sum _ _ _).symm

/-- A new last point. -/
theorem next_insert (hm : m ∈ Q) (hQ : ∀ k ∈ Q, k ≤ m) (h : m < n) :
    Next (insert n Q) x y ↔ (x = m ∧ y = n) ∨ Next Q x y := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [Finset.mem_insert] at h1 h2
    rcases h2 with rfl | h2
    · have hx : x ∈ Q := h1.resolve_left (by omega)
      have := hQ x hx
      rcases h4 m (Finset.mem_insert_of_mem hm) with h5 | h5
      · exact .inl ⟨by omega, rfl⟩
      · omega
    · have := hQ y h2
      exact .inr ⟨h1.resolve_left (by omega), h2, h3, fun k hk =>
        h4 k (Finset.mem_insert_of_mem hk)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩)
    · refine ⟨Finset.mem_insert_of_mem hm, Finset.mem_insert_self _ _, h, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact .inr le_rfl
      · exact .inl (hQ k hk)
    · refine ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact .inr ((hQ y h2).trans h.le)
      · exact h4 k hk

theorem knotSum_single (f : ℕ → ℕ → ℕ → ℝ) (k : ℕ) : knotSum {k} f = 0 := by
  classical
  unfold knotSum
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨-, ⟨h1, h2, h3, -⟩, -⟩ := Finset.mem_filter.1 hy
  rw [Finset.mem_singleton] at h1 h2
  omega

/-- The bin before the last point of the optimal chain. -/
theorem next_last (c : ℕ → ℕ → ℝ) (hm : 0 < m) : Next (pts c m) (prev c m) m := by
  rw [pts_pos c hm]
  exact (next_insert (pts_self c _) (fun k hk => pts_le hk) (prev_lt c hm)).2 (.inl ⟨rfl, rfl⟩)

/-- Both sums over the interior knots agree. -/
theorem knotSum_pts (c : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) (m : ℕ) :
    knotSum (pts c m) f = MeshExcess.knotSum c f m := by
  classical
  induction m using chain_ind c with
  | h0 => rw [pts_zero, knotSum_single, MeshExcess.knotSum_zero]
  | hs m hm ih =>
    set q := prev c m with hq
    have hqm : q < m := prev_lt c hm
    have hn (x y : ℕ) : Next (pts c m) x y ↔ (x = q ∧ y = m) ∨ Next (pts c q) x y := by
      rw [pts_pos c hm]
      exact next_insert (pts_self c _) (fun k hk => pts_le hk) hqm
    have hle {x y : ℕ} (h : Next (pts c q) x y) : y ≤ q := pts_le h.2.1
    rw [MeshExcess.knotSum_pos c f hm, ← hq, ← ih]
    unfold knotSum
    split_ifs with h0
    · have e : ((pts c m ×ˢ pts c m ×ˢ pts c m).filter fun x =>
          Next (pts c m) x.1 x.2.1 ∧ Next (pts c m) x.2.1 x.2.2) =
          insert (prev c q, q, m) ((pts c q ×ˢ pts c q ×ˢ pts c q).filter fun x =>
            Next (pts c q) x.1 x.2.1 ∧ Next (pts c q) x.2.1 x.2.2) := by
        ext ⟨x, y, z⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Prod.mk.injEq]
        constructor
        · rintro ⟨-, h1, h2⟩
          rcases (hn y z).1 h2 with ⟨rfl, rfl⟩ | h2'
          · rcases (hn x _).1 h1 with ⟨-, h3⟩ | h1
            · omega
            · exact .inl ⟨next_prev h1, rfl, rfl⟩
          · rcases (hn x y).1 h1 with ⟨-, h3⟩ | h1
            · have := hle h2'; have := h2'.2.2.1; omega
            · exact .inr ⟨⟨h1.1, h1.2.1, h2'.2.1⟩, h1, h2'⟩
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨-, h1, h2⟩)
          · have h1 := (hn _ _).2 (.inr (next_last c h0))
            have h2 := (hn _ _).2 (.inl ⟨rfl, rfl⟩)
            exact ⟨⟨h1.1, h1.2.1, h2.2.1⟩, h1, h2⟩
          · have h1 := (hn _ _).2 (.inr h1)
            have h2 := (hn _ _).2 (.inr h2)
            exact ⟨⟨h1.1, h1.2.1, h2.2.1⟩, h1, h2⟩
      rw [e, Finset.sum_insert, add_comm]
      intro h
      have := hle (Finset.mem_filter.1 h).2.2
      exact absurd this (not_le.2 hqm)
    · rw [add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      have h0 : q = 0 := by omega
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨-, h1, h2⟩
        rcases (hn y z).1 h2 with ⟨rfl, rfl⟩ | h2'
        · have := h1.2.2.1; omega
        · have := hle h2'; have := h2'.2.2.1; omega
      · rintro ⟨-, h1, h2⟩
        have := hle h2; have := h2.2.2.1; omega

/-- The sum is measurable if the terms are. -/
theorem knotSum_chain_measurable (δ e : ℝ) (S : Set ℕ) (M : ℕ) {f : (ℕ → ℝ) → ℕ → ℕ → ℕ → ℝ}
    (hf : ∀ i p j, Measurable fun g => f g i p j) :
    Measurable fun g => knotSum (chain δ e S M g) (f g) := by
  simp only [chain, knotSum_pts]
  exact MeshExcess.knotSum_measurable (finCost_measurable δ e (wall_measurable δ e S M)) hf M

end OracleCount.PhiFinite
