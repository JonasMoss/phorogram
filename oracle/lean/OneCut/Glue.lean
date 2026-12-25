module
public import OneCut.Renewal
public import Patterns.Prune
import Mathlib.Tactic

/-! # Trees on top of a fixed tree

Fix a tree V. A tree whose bins are all narrower than the bins of V starts with the cuts of V, so it
consists of one tree for each bin of V (`split_over`). Conversely one tree for each bin of V
glues to one tree (`graft_fold`). -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns

variable {Q : Pattern} {l r b : ℝ}

theorem graft_fold (V : PTree (one Q)) (G : ℝ → ℝ → PTree (one Q)) (d : ℝ → ℝ → ℝ) (l r : ℝ) :
    (V.graft G l r).fold d l r = V.fold (fun x y => (G x y).fold d x y) l r := by
  induction V generalizing l r with
  | leaf => rfl
  | node i c ih => exact Finset.sum_congr rfl fun j _ => ih j _ _

theorem fold_congr (V : PTree (one Q)) (h : l < r) {d d' : ℝ → ℝ → ℝ}
    (hd : ∀ x y, l ≤ x → x < y → y ≤ r → d x y = d' x y) : V.fold d l r = V.fold d' l r :=
  le_antisymm (V.fold_mono h fun x y h1 h2 h3 => (hd x y h1 h2 h3).le)
    (V.fold_mono h fun x y h1 h2 h3 => (hd x y h1 h2 h3).ge)

theorem knot_mono (Q : Pattern) (h : l < r) {i j : ℕ} (hij : i ≤ j) : Q.knot l r i ≤ Q.knot l r j :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (Q.cut_mono hij) (sub_pos.mpr h).le)

theorem split_over (V : PTree (one Q)) : ∀ {l r : ℝ}, l < r →
    (∀ e ∈ V.bins l r, b < e.2-e.1) → ∀ T : PTree (one Q), T.Narrow b l r →
    ∃ c : ℝ → ℝ → PTree (one Q), ∀ d, T.fold d l r = V.fold (fun x y => (c x y).fold d x y) l r := by
  classical
  induction V with
  | leaf => exact fun _ _ T _ => ⟨fun _ _ => T,fun d => rfl⟩
  | node i c ih =>
    intro l r h hV T hT
    cases T with
    | leaf =>
      exfalso
      have h1 : r-l ≤ b := hT (l,r) (by simp [PTree.bins])
      obtain ⟨e,he⟩ : ((PTree.node i c).bins l r).Nonempty := by
        by_contra h0
        have h2 := (PTree.node i c).fold_diff (fun x => x) l r
        rw [PTree.fold_bins _ h,Finset.not_nonempty_iff_eq_empty.mp h0,Finset.sum_empty] at h2
        linarith
      have h3 := ((PTree.node i c).part h).proper e he
      linarith [hV e he,h3.1,h3.2.2]
    | node i' t =>
      choose g hg using fun j : Fin Q.k => ih j (Q.knot_lt h j)
        (fun e he => hV e (PTree.mem_node (S := one Q) (i := i) j he)) (t j)
        fun e he => hT e (PTree.mem_node (S := one Q) (i := i') j he)
      let G := fun x y => if hx : ∃ j : Fin Q.k, Q.knot l r j ≤ x ∧ x < Q.knot l r (j+1) then
        g hx.choose x y else .leaf
      refine ⟨G,fun d => Finset.sum_congr rfl fun j _ => ?_⟩
      refine (hg j d).trans (fold_congr _ (Q.knot_lt h j) fun x y h1 h2 h3 => ?_)
      have hx : ∃ j : Fin Q.k, Q.knot l r j ≤ x ∧ x < Q.knot l r (j+1) := ⟨j,h1,h2.trans_le h3⟩
      have e : hx.choose = j := by
        have hs := hx.choose_spec
        rcases lt_trichotomy hx.choose j with h4|h4|h4
        · exact absurd (hs.2.trans_le (knot_mono Q h (show hx.choose.val+1 ≤ j.val from h4)))
            (not_lt.mpr h1)
        · exact h4
        · exact absurd (h2.trans_le (h3.trans (knot_mono Q h
            (show j.val+1 ≤ hx.choose.val from h4)))) (not_lt.mpr hs.1)
      simp only [G,dite_eq_left hx,e]

/-- There is a tree with narrow bins. -/
theorem exists_narrow (Q : Pattern) {γ : ℝ} (hγ : 0 < γ) :
    ∃ V : PTree (one Q), V.Narrow γ 0 1 := by
  obtain ⟨η,_,hS⟩ := exists_fine (one Q)
  have hη := hS.pos
  obtain ⟨U,-,-,h,-⟩ := hS.refine (a := min (η*γ) 1) () hγ (min_le_left _ _) le_rfl le_rfl
    .leaf zero_lt_one (PTree.leaf_wide.mpr (by simp))
  exact ⟨U,h⟩

end OracleCount.OneCut
