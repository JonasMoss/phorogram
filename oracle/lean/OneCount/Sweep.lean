module

public import OneCount.Bin
public import TameBins.EdgeMove

/-!
# From a shared knot to the left end

Let two best cores share the knot `z`. Suppose that `edge` is positive at the right end of each
occupied bin on the left of `z`, and that no empty bin there follows an occupied one (`LeftOk`).
Then the two cores have the same number of occupied bins on the left of `z` (`left_count`). For if
the bins next to `z` are occupied, then they are equal (`same_bin`), and their left end is a shared
knot, where the values of `edge` on the left are the same (`Edges`). If one of them is empty or
infinite, then both are, and nothing but empty bins can follow.
-/

open MeasureTheory Set TameBins
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (Knot below upto loss binLoss height mean)
open Rigid (edge)
open Gap (IsBest IsCore knots)
open TameBins.Edge.Move (pairs occ pairs_append)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {p q z : Knot} {s u v u' v' : List Knot}
  {b : ℝ}

/-- The bins of the best cores up to the place `b`: at the right end of an occupied bin `edge` is
positive, and in front of an empty bin all bins are empty. -/
structure LeftOk (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (b : ℝ) : Prop where
  pos : ∀ u p z v, IsBest f D X (u ++ p :: z :: v) → z.1 ≤ b → p.2 < z.2 → 0 < edge f n p z z.1
  empty : ∀ u a p z v, IsBest f D X (u ++ a :: p :: z :: v) → z.1 ≤ b → p.2 = z.2 → a.2 = p.2

/-- The number of occupied bins on the left of `z`, the infinite bin included. -/
def leftCount (u : List Knot) (z : Knot) : ℝ := pairs occ ((0, 0) :: (u ++ [z]))

theorem leftCount_append (w : List Knot) (p z : Knot) :
    leftCount (w ++ [p]) z = leftCount w p + occ p z := by
  have := pairs_append occ p [z] ((0, 0) :: w)
  simpa [leftCount, pairs] using this

theorem leftCount_empty (h : LeftOk f D X b) (w : List Knot) : ∀ (p z : Knot) (v : List Knot),
    IsBest f D X (w ++ p :: z :: v) → z.1 ≤ b → p.2 = z.2 →
      leftCount (w ++ [p]) z = leftCount [] z := by
  induction w using List.reverseRecOn with
  | nil => intro p z v _ _ e; simp [leftCount, pairs, occ, e]
  | append_singleton w a ih =>
    intro p z v hs hz e
    have hs : IsBest f D X (w ++ a :: p :: z :: v) := by simpa using hs
    have := ih a p (z :: v) hs ((step (u := w ++ [a]) (by simpa using hs.1)).1.le.trans hz)
      (h.empty _ _ _ _ _ hs hz e)
    rw [leftCount_append, this]
    simp [leftCount, pairs, occ, e]

/-- **Two best cores have the same number of bins on the left of a shared knot.** -/
theorem left_count (hf : Integrable f) (hDo : D.OrdConnected) (hn : 0 < n) (hE : Edges f D X)
    (hN : NoFree f D X) (hO : LeftOk f D X b) (u : List Knot) : ∀ (z : Knot) (v u' v' : List Knot),
    IsBest f D X (u ++ z :: v) → IsBest f D X (u' ++ z :: v') → z.1 ≤ b →
      ledge f n u z = ledge f n u' z → leftCount u z = leftCount u' z := by
  induction u using List.reverseRecOn with
  | nil =>
    intro z v u' v' _ h' hz e
    rcases List.eq_nil_or_concat u' with rfl | ⟨w, q, rfl⟩
    · rfl
    · rw [List.concat_eq_append] at h' e ⊢
      have h' : IsBest f D X (w ++ q :: z :: v') := by simpa using h'
      rw [ledge_nil, ledge_append] at e
      refine (leftCount_empty hO w q z v' h' hz ?_).symm
      by_contra hne
      exact (hO.pos _ _ _ _ h' hz (lt_of_le_of_ne (step h'.1).2 hne)).ne e
  | append_singleton w p ih =>
    intro z v u' v' h h' hz e
    have h : IsBest f D X (w ++ p :: z :: v) := by simpa using h
    rw [ledge_append] at e
    rcases (step h.1).2.eq_or_lt with hp | hp
    · -- an empty bin
      rw [leftCount_empty hO w p z v h hz hp]
      rw [edge_empty hp] at e
      rcases List.eq_nil_or_concat u' with rfl | ⟨w', q, rfl⟩
      · rfl
      · rw [List.concat_eq_append] at h' e ⊢
        have h' : IsBest f D X (w' ++ q :: z :: v') := by simpa using h'
        rw [ledge_append] at e
        refine (leftCount_empty hO w' q z v' h' hz ?_).symm
        by_contra hne
        exact (hO.pos _ _ _ _ h' hz (lt_of_le_of_ne (step h'.1).2 hne)).ne e
    · have h0 := hO.pos _ _ _ _ h hz hp
      rcases List.eq_nil_or_concat u' with rfl | ⟨w', q, rfl⟩
      · rw [ledge_nil] at e; exact absurd e h0.ne'
      · rw [List.concat_eq_append] at h' e ⊢
        have h' : IsBest f D X (w' ++ q :: z :: v') := by simpa using h'
        rw [ledge_append] at e
        obtain rfl := same_bin hf hn hN h h' e h0
        rw [leftCount_append, leftCount_append]
        congr 1
        refine ih p (z :: v) w' (z :: v') h h' ((step h.1).1.le.trans hz) ?_
        by_cases hD : p.1 ∈ interior D
        · exact hE _ _ _ _ _ hD h h'
        · -- the left end of the domain
          have first {w v : List Knot} (h : IsBest f D X (w ++ p :: z :: v)) : w = [] := by
            rcases List.eq_nil_or_concat w with rfl | ⟨t, a, rfl⟩
            · rfl
            · exfalso
              rw [List.concat_eq_append] at h
              have h : IsBest f D X (t ++ a :: p :: z :: v) := by simpa using h
              have hz : z.1 ∈ D := (Gap.IsCore.place h.1) z (by simp)
              have ha : a.1 ∈ D := (Gap.IsCore.place h.1) a (by simp)
              have h1 := (step h.1).1
              have h2 := (step (u := t ++ [a]) (v := v) (by simpa using h.1)).1
              exact hD (mem_interior.2 ⟨Ioo a.1 z.1, Ioo_subset_Icc_self.trans (hDo.out ha hz),
                isOpen_Ioo, h1, h2⟩)
          rw [first h, first h']

end OneCount
