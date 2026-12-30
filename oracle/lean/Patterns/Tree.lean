module
public import Patterns.Basic
public import HaarRisk.EmpiricalFold
import Mathlib.Tactic

/-! # Trees that cut into several pieces at once

A pattern is a vector of positive pieces with sum one. A menu is a family S of patterns. A tree is
a leaf, or a pattern of the menu with one subtree for each piece. Fractions are relative, so every
tree fits every interval.

`PTree.embed` turns a tree into a binary tree with the same bins, by making the cuts of a pattern
one after the other. So all facts about one fixed binary tree hold here too. The binary tree
does not know that the oracle must finish a pattern. That enters only through the class of trees. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.Patterns
open HaarRisk AlmostSure

variable {ι : Type*}

namespace PTree
variable {S : ι → Pattern}

def bins : PTree S → ℝ → ℝ → Bins
  | .leaf, l, r => {(l,r)}
  | .node i c, l, r => Finset.univ.biUnion fun j =>
      (c j).bins ((S i).knot l r j) ((S i).knot l r (j+1))

/-- T starts with all cuts of the first tree. -/
inductive Pre : PTree S → PTree S → Prop where
  | leaf (T : PTree S) : Pre .leaf T
  | node (i : ι) {c d : Fin (S i).k → PTree S} (h : ∀ j, Pre (c j) (d j)) :
      Pre (.node i c) (.node i d)

private theorem comb (x : ℕ → ℝ) (U : ℕ → Tree) (n : ℕ)
    (hx : ∀ j ≤ n, x j < x (j+1)) (hU : ∀ j ≤ n, (U j).Valid 0 (x j) (x (j+1))) :
    x 0 < x (n+1) ∧ ∃ V : Tree, V.Valid 0 (x 0) (x (n+1)) ∧
      V.bins (x 0) (x (n+1)) = (Finset.range (n+1)).biUnion (fun j => (U j).bins (x j) (x (j+1))) ∧
      (∀ d, V.fold (fun _ _ _ => 0) d (x 0) (x (n+1)) =
        ∑ j ∈ Finset.range (n+1), (U j).fold (fun _ _ _ => 0) d (x j) (x (j+1))) ∧
      ∀ D : ℝ → ℝ → Finset ℝ, (∀ j < n, x (j+1) ∈ D (x 0) (x (j+2))) →
        (∀ j ≤ n, (U j).Allowed D (x j) (x (j+1))) → V.Allowed D (x 0) (x (n+1)) := by
  induction n with
  | zero => exact ⟨hx 0 le_rfl,U 0,hU 0 le_rfl,by simp,by simp,fun _ _ h => h 0 le_rfl⟩
  | succ n ih =>
    obtain ⟨hlt,V,hv,hb,hf,ha⟩ := ih (fun j hj => hx j (by omega)) (fun j hj => hU j (by omega))
    have h := hx (n+1) le_rfl
    refine ⟨hlt.trans h,.split (x (n+1)) V (U (n+1)),
      ⟨hlt,h,by linarith,by linarith,hv,hU _ le_rfl⟩,?_,fun d => ?_,
      fun D h1 h2 => ⟨h1 n (by omega),ha D (fun j hj => h1 j (by omega))
        (fun j hj => h2 j (by omega)),h2 _ le_rfl⟩⟩
    · rw [Tree.bins,hb,Finset.range_add_one (n := n+1),Finset.biUnion_insert,Finset.union_comm]
    · rw [Tree.fold,zero_add,hf,Finset.sum_range_succ _ (n+1)]

/-- A binary tree with the same bins. It cuts off the pieces of a pattern from the right. -/
theorem embed_in (T : PTree S) {l r : ℝ} (hlr : l < r) :
    ∃ U : Tree, U.Valid 0 l r ∧ U.bins l r = T.bins l r ∧
      (∀ d, U.fold (fun _ _ _ => 0) d l r = T.fold d l r) ∧
      ∀ D : ℝ → ℝ → Finset ℝ, (∀ i l r, l < r → ∀ j, j+1 < (S i).k →
        (S i).knot l r (j+1) ∈ D l ((S i).knot l r (j+2))) → U.Allowed D l r := by
  induction T generalizing l r with
  | leaf => exact ⟨.leaf,hlr,rfl,fun _ => rfl,fun _ _ => trivial⟩
  | node i c ih =>
    choose U hv hb hf ha using fun j => ih j ((S i).knot_lt hlr j)
    let V := fun j : ℕ => if h : j < (S i).k then U ⟨j,h⟩ else .leaf
    have hV (j : Fin (S i).k) : V j = U j := by simp [V]
    have hk : (S i).k-1+1 = (S i).k := Nat.sub_add_cancel (S i).kpos
    obtain ⟨-,W,h1,h2,h3,h4⟩ := comb ((S i).knot l r) V ((S i).k-1)
      (fun j hj => (S i).knot_lt hlr ⟨j,by omega⟩)
      (fun j hj => by rw [show V j = U ⟨j,by omega⟩ from hV ⟨j,by omega⟩]; exact hv ⟨j,by omega⟩)
    rw [hk,(S i).knot_top,(S i).knot_zero] at h1 h2 h3 h4
    refine ⟨W,h1,?_,fun d => ?_,fun D hD => h4 D (fun j hj => hD i l r hlr j (by omega))
      fun j hj => by
        rw [show V j = U ⟨j,by omega⟩ from hV ⟨j,by omega⟩]
        exact ha ⟨j,by omega⟩ D hD⟩
    · rw [h2,bins]
      ext e
      simp only [Finset.mem_biUnion,Finset.mem_range,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,hj,he⟩
        exact ⟨⟨j,hj⟩,by rw [← hb,← hV]; exact he⟩
      · rintro ⟨j,he⟩
        exact ⟨j,j.isLt,by rw [hV,hb]; exact he⟩
    · rw [h3,fold,← Fin.sum_univ_eq_sum_range
        (fun j => (V j).fold (fun _ _ _ => 0) d ((S i).knot l r j) ((S i).knot l r (j+1)))]
      exact Finset.sum_congr rfl fun j _ => by rw [hV,hf]

theorem embed (T : PTree S) {l r : ℝ} (hlr : l < r) :
    ∃ U : Tree, U.Valid 0 l r ∧ U.bins l r = T.bins l r ∧
      ∀ d, U.fold (fun _ _ _ => 0) d l r = T.fold d l r := by
  obtain ⟨U,h1,h2,h3,-⟩ := T.embed_in hlr
  exact ⟨U,h1,h2,h3⟩

variable (T : PTree S) {l r : ℝ}

theorem fold_bins (h : l < r) (d : ℝ → ℝ → ℝ) : T.fold d l r = ∑ e ∈ T.bins l r, d e.1 e.2 := by
  obtain ⟨U,hv,hb,hf⟩ := T.embed h
  rw [← hf,hv.fold_bins,hb]

theorem part (h : l < r) : PartOn l r (T.bins l r) := by
  obtain ⟨U,hv,hb,-⟩ := T.embed h
  exact hb ▸ hv.bins_part

theorem free : FreePartition (T.bins 0 1) := PartOn.free.mp (T.part zero_lt_one)

theorem proper {e : ℝ × ℝ} (he : e ∈ T.bins 0 1) : 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 :=
  T.free.proper e he

theorem fold_mono {d d' : ℝ → ℝ → ℝ} (h : l < r)
    (hd : ∀ x y, l ≤ x → x < y → y ≤ r → d x y ≤ d' x y) : T.fold d l r ≤ T.fold d' l r := by
  rw [T.fold_bins h,T.fold_bins h]
  exact Finset.sum_le_sum fun e he =>
    hd _ _ ((T.part h).proper e he).1 ((T.part h).proper e he).2.1 ((T.part h).proper e he).2.2

theorem fold_add (d d' : ℝ → ℝ → ℝ) (h : l < r) :
    T.fold (fun x y => d x y + d' x y) l r = T.fold d l r + T.fold d' l r := by
  rw [T.fold_bins h,T.fold_bins h,T.fold_bins h,Finset.sum_add_distrib]

theorem fold_le (h : l < r) (A : ℝ → ℝ → ℝ)
    (hA : ∀ x t y, l ≤ x → x < t → t < y → y ≤ r → A x t + A t y ≤ A x y) :
    T.fold A l r ≤ A l r := by
  induction T generalizing l r with
  | leaf => exact le_rfl
  | node i c ih =>
    refine (Finset.sum_le_sum fun j _ => ih j ((S i).knot_lt h j) fun x t y hx h1 h2 hy =>
      hA x t y (((S i).le_knot h.le _).trans hx) h1 h2
        (hy.trans ((S i).knot_le h.le j.isLt))).trans ((S i).sum_le h A hA)

theorem fold_diff (F : ℝ → ℝ) (l r : ℝ) : T.fold (fun x y => F y - F x) l r = F r - F l := by
  induction T generalizing l r with
  | leaf => rfl
  | node i c ih =>
    simp only [fold,ih]
    exact (S i).telescope F l r

/-- The bin of a piece inside the bins of the node. -/
theorem mem_node {i : ι} {c : Fin (S i).k → PTree S} (j : Fin (S i).k) {e : ℝ × ℝ}
    (he : e ∈ (c j).bins ((S i).knot l r j) ((S i).knot l r (j+1))) :
    e ∈ (PTree.node i c).bins l r := by
  rw [bins]
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,he⟩

end PTree
end OracleCount.Patterns
