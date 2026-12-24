module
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

/-- Cut into k ≥ 2 pieces of positive relative lengths. -/
structure Pattern where
  k : ℕ
  p : Fin k → ℝ
  two : 2 ≤ k
  pos : ∀ j, 0 < p j
  sum : ∑ j, p j = 1

namespace Pattern
variable (π : Pattern) {l r : ℝ}

/-- Total length of the first i pieces. -/
def cut (i : ℕ) : ℝ := ∑ j : Fin π.k with j.val < i, π.p j

/-- Right end of piece number i in the interval from l to r. -/
def knot (l r : ℝ) (i : ℕ) : ℝ := l + π.cut i * (r-l)

theorem cut_zero : π.cut 0 = 0 := by simp [cut]

theorem cut_top : π.cut π.k = 1 := by simp [cut,π.sum]

theorem cut_succ (j : Fin π.k) : π.cut (j+1) = π.cut j + π.p j := by
  have h : (Finset.univ.filter fun i : Fin π.k => i.val < j.val+1) =
      insert j (Finset.univ.filter fun i : Fin π.k => i.val < j.val) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [cut,h,Finset.sum_insert (by simp),cut,add_comm]

theorem cut_mono : Monotone π.cut := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ hi => lt_of_lt_of_le hi h) fun j _ _ => (π.pos j).le

theorem cut_nonneg (i : ℕ) : 0 ≤ π.cut i := π.cut_zero.symm.trans_le (π.cut_mono i.zero_le)

theorem cut_le {i : ℕ} (h : i ≤ π.k) : π.cut i ≤ 1 := (π.cut_mono h).trans_eq π.cut_top

theorem cut_lt (j : Fin π.k) : π.cut j < π.cut (j+1) := by
  rw [π.cut_succ]
  exact lt_add_of_pos_right _ (π.pos j)

theorem knot_zero : π.knot l r 0 = l := by simp [knot,π.cut_zero]

theorem knot_top : π.knot l r π.k = r := by simp [knot,π.cut_top]

theorem knot_diff (j : Fin π.k) : π.knot l r (j+1) - π.knot l r j = π.p j*(r-l) := by
  rw [knot,knot,π.cut_succ]
  ring

theorem knot_lt (h : l < r) (j : Fin π.k) : π.knot l r j < π.knot l r (j+1) := by
  rw [← sub_pos,π.knot_diff]
  exact mul_pos (π.pos j) (sub_pos.mpr h)

theorem le_knot (h : l ≤ r) (i : ℕ) : l ≤ π.knot l r i :=
  le_add_of_nonneg_right (mul_nonneg (π.cut_nonneg i) (sub_nonneg.mpr h))

theorem knot_le (h : l ≤ r) {i : ℕ} (hi : i ≤ π.k) : π.knot l r i ≤ r := by
  have := mul_le_mul_of_nonneg_right (π.cut_le hi) (sub_nonneg.mpr h)
  unfold knot
  linarith

theorem kpos : 0 < π.k := lt_of_lt_of_le two_pos π.two

/-- Another piece next to the given one. -/
theorem other (j : Fin π.k) : ∃ i : Fin π.k, i ≠ j ∧ π.p i + π.p j ≤ 1 := by
  have : Nontrivial (Fin π.k) := Fin.nontrivial_iff_two_le.mpr π.two
  obtain ⟨i,hi⟩ := exists_ne j
  refine ⟨i,hi,?_⟩
  rw [← π.sum,← Finset.sum_pair hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => (π.pos j).le

theorem p_lt (j : Fin π.k) : π.p j < 1 := by
  obtain ⟨i,_,h⟩ := π.other j
  linarith [π.pos i]

theorem telescope (F : ℝ → ℝ) (l r : ℝ) :
    ∑ j : Fin π.k, (F (π.knot l r (j+1)) - F (π.knot l r j)) = F r - F l := by
  rw [Fin.sum_univ_eq_sum_range (fun j => F (π.knot l r (j+1)) - F (π.knot l r j)),
    Finset.sum_range_sub (fun j => F (π.knot l r j)),π.knot_top,π.knot_zero]

/-- A superadditive function of intervals does not grow when the interval is cut. -/
theorem sum_le (h : l < r) (A : ℝ → ℝ → ℝ)
    (hA : ∀ x t y, l ≤ x → x < t → t < y → y ≤ r → A x t + A t y ≤ A x y) :
    ∑ j : Fin π.k, A (π.knot l r j) (π.knot l r (j+1)) ≤ A l r := by
  have aux (n : ℕ) (hn : n < π.k) : ∑ j ∈ Finset.range (n+1),
      A (π.knot l r j) (π.knot l r (j+1)) ≤ A l (π.knot l r (n+1)) := by
    induction n with
    | zero => simp [π.knot_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : l < π.knot l r (n+1) := (π.le_knot h.le n).trans_lt (π.knot_lt h ⟨n,by omega⟩)
      exact (add_le_add_left (ih (by omega)) _).trans
        (hA _ _ _ le_rfl h1 (π.knot_lt h ⟨n+1,hn⟩) (π.knot_le h.le hn))
  have := aux (π.k-1) (by have := π.two; omega)
  rwa [Nat.sub_add_cancel π.kpos,π.knot_top,← Fin.sum_univ_eq_sum_range
    (fun j => A (π.knot l r j) (π.knot l r (j+1)))] at this

end Pattern

variable {ι : Type*}

inductive PTree (S : ι → Pattern) where
  | leaf
  | node (i : ι) (c : Fin (S i).k → PTree S)

namespace PTree
variable {S : ι → Pattern}

instance : Nonempty (PTree S) := ⟨.leaf⟩

/-- Sum of d over the bins of the tree on the interval from l to r. -/
def fold (d : ℝ → ℝ → ℝ) : PTree S → ℝ → ℝ → ℝ
  | .leaf, l, r => d l r
  | .node i c, l, r => ∑ j, (c j).fold d ((S i).knot l r j) ((S i).knot l r (j+1))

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
