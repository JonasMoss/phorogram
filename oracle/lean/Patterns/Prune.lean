module
public import Patterns.Tree
public import HaarRisk.TreeBias
import Mathlib.Tactic

/-! # Lower and upper bounds for the widths of bins

`cutoff` stops at the first nodes of width at most d. `graft` continues a tree at its leaves, and
`fill` cuts wide intervals by one fixed pattern. For a menu of finitely many patterns there are
finitely many trees whose bins all have width at least a. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.Patterns
open HaarRisk AlmostSure SharpRisk

variable {ι : Type*} {S : ι → Pattern} {η a b d l r : ℝ}

/-- All pieces of all patterns have length at least η. -/
structure Fine (S : ι → Pattern) (η : ℝ) : Prop where
  pos : 0 < η
  le : ∀ i j, η ≤ (S i).p j

theorem exists_fine [Finite ι] [Nonempty ι] (S : ι → Pattern) : ∃ η, η ≤ 1 ∧ Fine S η := by
  have : Nonempty (Σ i, Fin (S i).k) := ⟨⟨Classical.arbitrary ι,⟨0,(S _).kpos⟩⟩⟩
  obtain ⟨⟨i,j⟩,h⟩ := Finite.exists_min (fun x : Σ i, Fin (S i).k => (S x.1).p x.2)
  exact ⟨(S i).p j,((S i).p_lt j).le,(S i).pos j,fun i' j' => h ⟨i',j'⟩⟩

/-- The cost of a tree, up to a common factor. -/
def cost (f B : ℝ → ℝ) (m : ℝ) (T : PTree S) (l r : ℝ) := T.fold (treeCost f B m) l r

namespace PTree

def cutoff (d : ℝ) : PTree S → ℝ → ℝ → PTree S
  | .leaf, _, _ => .leaf
  | .node i c, l, r => if r-l ≤ d then .leaf else
      .node i fun j => (c j).cutoff d ((S i).knot l r j) ((S i).knot l r (j+1))

def graft (G : ℝ → ℝ → PTree S) : PTree S → ℝ → ℝ → PTree S
  | .leaf, l, r => G l r
  | .node i c, l, r =>
      .node i fun j => (c j).graft G ((S i).knot l r j) ((S i).knot l r (j+1))

def fill (i : ι) (b : ℝ) : ℕ → ℝ → ℝ → PTree S
  | 0, _, _ => .leaf
  | n+1, l, r => if r-l ≤ b then .leaf else
      .node i fun j => fill i b n ((S i).knot l r j) ((S i).knot l r (j+1))

/-- All bins have width at least a. -/
def Wide (a l r : ℝ) (T : PTree S) : Prop := ∀ e ∈ T.bins l r, a ≤ e.2-e.1

def Narrow (b l r : ℝ) (T : PTree S) : Prop := ∀ e ∈ T.bins l r, e.2-e.1 ≤ b

theorem cutoff_pre (T : PTree S) (d l r : ℝ) : (T.cutoff d l r).Pre T := by
  induction T generalizing l r with
  | leaf => exact .leaf _
  | node i c ih =>
    rw [cutoff]
    split
    · exact .leaf _
    · exact .node i fun j => ih j _ _

theorem pre_graft (T : PTree S) (G : ℝ → ℝ → PTree S) (l r : ℝ) : T.Pre (T.graft G l r) := by
  induction T generalizing l r with
  | leaf => exact .leaf _
  | node i c ih => exact .node i fun j => ih j _ _

theorem leaf_wide : (PTree.leaf : PTree S).Wide a l r ↔ a ≤ r-l := by simp [Wide,bins]

theorem leaf_narrow : (PTree.leaf : PTree S).Narrow b l r ↔ r-l ≤ b := by simp [Narrow,bins]

theorem node_wide {i : ι} {c : Fin (S i).k → PTree S} : (PTree.node i c).Wide a l r ↔
    ∀ j, (c j).Wide a ((S i).knot l r j) ((S i).knot l r (j+1)) := by
  simp only [Wide,bins,Finset.mem_biUnion,Finset.mem_univ,true_and]
  exact ⟨fun h j e he => h e ⟨j,he⟩,fun h e ⟨j,he⟩ => h j e he⟩

theorem node_narrow {i : ι} {c : Fin (S i).k → PTree S} : (PTree.node i c).Narrow b l r ↔
    ∀ j, (c j).Narrow b ((S i).knot l r j) ((S i).knot l r (j+1)) := by
  simp only [Narrow,bins,Finset.mem_biUnion,Finset.mem_univ,true_and]
  exact ⟨fun h j e he => h e ⟨j,he⟩,fun h e ⟨j,he⟩ => h j e he⟩

end PTree
open PTree

theorem Fine.child (h : Fine S η) (hw : b ≤ r-l) (hb : 0 ≤ b) (i : ι) (j : Fin (S i).k) :
    η*b ≤ (S i).knot l r (j+1) - (S i).knot l r j := by
  rw [(S i).knot_diff]
  exact mul_le_mul (h.le i j) hw hb ((S i).pos j).le

theorem Fine.cutoff_wide (h : Fine S η) (hd : 0 ≤ d) (T : PTree S) (hw : η*d ≤ r-l) :
    (T.cutoff d l r).Wide (η*d) l r := by
  induction T generalizing l r with
  | leaf => exact leaf_wide.mpr hw
  | node i c ih =>
    rw [cutoff]
    split
    · exact leaf_wide.mpr hw
    rename_i hlt
    exact node_wide.mpr fun j => ih j (h.child (not_le.mp hlt).le hd i j)

theorem cutoff_narrow (T : PTree S) (hT : T.Narrow d l r) : (T.cutoff d l r).Narrow d l r := by
  induction T generalizing l r with
  | leaf => exact hT
  | node i c ih =>
    rw [cutoff]
    split
    · rename_i h
      exact leaf_narrow.mpr h
    · exact node_narrow.mpr fun j => ih j (node_narrow.mp hT j)

variable {f g B : ℝ → ℝ} {m : ℝ}

/-- Stopping early at width d costs at most (m d)² times the energy of the slope. -/
theorem cutoff_cost (hD : SobolevSignal f g) (B : ℝ → ℝ) (m d : ℝ) (T : PTree S) (hlr : l < r) :
    cost f B m (T.cutoff d l r) l r ≤ cost f B m T l r + treeEnergy g m d l r := by
  induction T generalizing l r with
  | leaf => exact le_add_of_nonneg_right (treeEnergy_nonneg hlr.le)
  | node i c ih =>
    rw [cutoff]
    split
    · rename_i h
      obtain ⟨U,hv,-,hf⟩ := (PTree.node i c).embed hlr
      have := treeCost_short (m := m) hD B hv h
      rwa [hf] at this
    rw [cost,cost,fold,fold]
    refine (Finset.sum_le_sum fun j _ => ih j ((S i).knot_lt hlr j)).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ((S i).sum_le hlr _ fun x t y _ _ _ _ => ?_)
    exact (treeEnergy_add hD x t y).le

theorem Fine.fill_band (h : Fine S η) (i : ι) (hb : 0 < b) (n : ℕ) (hlr : l < r)
    (hw : r-l ≤ b+n*(η*b)) :
    ((fill i b n l r : PTree S).Narrow b l r) ∧
      (b < r-l → (fill i b n l r : PTree S).Wide (η*b) l r) := by
  induction n generalizing l r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hw
    exact ⟨leaf_narrow.mpr hw,fun h' => absurd hw h'.not_ge⟩
  | succ n ih =>
    rw [fill]
    split
    · rename_i h'
      exact ⟨leaf_narrow.mpr h',fun h'' => absurd h' h''.not_ge⟩
    rename_i hlt
    have hη := h.pos
    have hbr := (not_le.mp hlt).le
    have hc (j : Fin (S i).k) : (S i).knot l r (j+1) - (S i).knot l r j ≤ b+n*(η*b) := by
      obtain ⟨j',_,hj⟩ := (S i).other j
      have h1 := h.child hbr hb.le i j'
      rw [(S i).knot_diff] at h1 ⊢
      have h2 := mul_le_mul_of_nonneg_right hj (sub_pos.mpr hlr).le
      push_cast at hw
      linarith
    refine ⟨node_narrow.mpr fun j => (ih ((S i).knot_lt hlr j) (hc j)).1,
      fun _ => node_wide.mpr fun j => ?_⟩
    by_cases hj : b < (S i).knot l r (j+1) - (S i).knot l r j
    · exact (ih ((S i).knot_lt hlr j) (hc j)).2 hj
    have : (fill i b n ((S i).knot l r j) ((S i).knot l r (j+1)) : PTree S) = .leaf := by
      cases n with
      | zero => rfl
      | succ n => rw [fill,ite_eq_left (not_lt.mp hj)]
    rw [this,leaf_wide]
    exact h.child hbr hb.le i j

/-- Any tree can be continued until its bins have width at most b. New bins have width at least
η b, and only their noise is charged. -/
theorem Fine.refine (h : Fine S η) (i : ι) (hb : 0 < b) (hab : a ≤ η*b) (hl : 0 ≤ l) (hr : r ≤ 1)
    (T : PTree S) (hlr : l < r) (hT : T.Wide a l r) :
    ∃ U : PTree S, T.Pre U ∧ U.Wide a l r ∧ U.Narrow b l r ∧ ∀ A N : ℝ → ℝ → ℝ,
      (∀ x t y, l ≤ x → x < t → t < y → y ≤ r → A x t + A t y ≤ A x y) →
      (∀ x y, l ≤ x → x < y → y ≤ r → 0 ≤ N x y) →
      U.fold (fun x y => A x y + N x y) l r ≤ T.fold (fun x y => A x y + N x y) l r +
        U.fold (fun x y => if η*b ≤ y-x then N x y else 0) l r := by
  have hη := h.pos
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(η*b))
  have hn' : 1 ≤ b+n*(η*b) := by
    have := (div_lt_iff₀ (by positivity)).mp hn
    linarith
  refine ⟨T.graft (fill i b n) l r,T.pre_graft _ _ _,?_⟩
  clear hn
  induction T generalizing l r with
  | leaf =>
    have hw := leaf_wide.mp hT
    have hf := h.fill_band i hb n hlr (by linarith)
    simp only [graft]
    by_cases hlt : b < r-l
    · refine ⟨fun e he => hab.trans (hf.2 hlt e he),hf.1,fun A N hA hN => ?_⟩
      rw [fold_add _ _ _ hlr]
      refine add_le_add ((fold_le _ hlr A hA).trans (le_add_of_nonneg_right (hN l r le_rfl hlr le_rfl))) ?_
      rw [fold_bins _ hlr,fold_bins _ hlr]
      exact Finset.sum_le_sum fun e he => by rw [ite_eq_left (hf.2 hlt e he)]
    have : (fill i b n l r : PTree S) = .leaf := by
      cases n with
      | zero => rfl
      | succ n => rw [fill,ite_eq_left (not_lt.mp hlt)]
    rw [this]
    refine ⟨leaf_wide.mpr hw,leaf_narrow.mpr (not_lt.mp hlt),fun A N _ hN => ?_⟩
    simp only [fold]
    refine le_add_of_nonneg_right ?_
    split
    · exact hN l r le_rfl hlr le_rfl
    · exact le_rfl
  | node i' c ih =>
    have hk (j : Fin (S i').k) := ih j (hl.trans ((S i').le_knot hlr.le _))
      (((S i').knot_le hlr.le j.isLt).trans hr) ((S i').knot_lt hlr j) (node_wide.mp hT j)
    refine ⟨node_wide.mpr fun j => (hk j).1,node_narrow.mpr fun j => (hk j).2.1,
      fun A N hA hN => ?_⟩
    simp only [graft,fold]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (hk j).2.2 A N ?_ ?_
    · exact fun x t y hx h1 h2 hy => hA x t y (((S i').le_knot hlr.le _).trans hx) h1 h2
        (hy.trans ((S i').knot_le hlr.le j.isLt))
    · exact fun x y hx h1 hy => hN x y (((S i').le_knot hlr.le _).trans hx) h1
        (hy.trans ((S i').knot_le hlr.le j.isLt))

/-! ### Finitely many wide trees -/

def level (S : ι → Pattern) : ℕ → Set (PTree S)
  | 0 => {.leaf}
  | n+1 => insert .leaf (⋃ i, PTree.node i '' Set.univ.pi fun _ => level S n)

theorem level_finite [Finite ι] (n : ℕ) : (level S n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih =>
    exact (finite_iUnion fun i => (Set.Finite.pi fun _ => ih).image _).insert _

theorem wide_le {T : PTree S} (hlr : l < r) (h : T.Wide a l r) : a ≤ r-l := by
  obtain ⟨e,he,_⟩ := (T.part hlr).covers l ⟨le_rfl,hlr⟩
  have := (T.part hlr).proper e he
  linarith [h e he]

theorem wide_level (n : ℕ) (T : PTree S) (hlr : l < r) (hT : T.Wide a l r)
    (hw : r-l < (n+1)*a) : T ∈ level S n := by
  induction n generalizing T l r with
  | zero =>
    cases T with
    | leaf => rfl
    | node i c =>
      exfalso
      have h1 := wide_le ((S i).knot_lt hlr ⟨0,(S i).kpos⟩) (node_wide.mp hT _)
      rw [(S i).knot_diff] at h1
      have h2 := mul_lt_mul_of_pos_right ((S i).p_lt ⟨0,(S i).kpos⟩) (sub_pos.mpr hlr)
      norm_num at hw
      linarith
  | succ n ih =>
    cases T with
    | leaf => exact mem_insert _ _
    | node i c =>
      refine mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,c,fun j _ => ?_,rfl⟩)
      refine ih (c j) ((S i).knot_lt hlr j) (node_wide.mp hT j) ?_
      obtain ⟨j',_,hj⟩ := (S i).other j
      have h1 := wide_le ((S i).knot_lt hlr j') (node_wide.mp hT j')
      rw [(S i).knot_diff] at h1 ⊢
      have h2 := mul_le_mul_of_nonneg_right hj (sub_pos.mpr hlr).le
      push_cast at hw
      linarith

theorem wide_finite [Finite ι] (S : ι → Pattern) (ha : 0 < a) (hlr : l < r) :
    {T : PTree S | T.Wide a l r}.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((r-l)/a)
  exact (level_finite n).subset fun T hT => wide_level n T hlr hT
    (by have := (div_lt_iff₀ ha).mp hn; linarith)

instance [Finite ι] : Countable (PTree S) := by
  refine (Set.countable_univ_iff.mp ((countable_iUnion fun k : ℕ =>
    (wide_finite S (by positivity : 0 < 1/((k:ℝ)+1)) zero_lt_one).countable).mono fun T _ => ?_))
  have hw : ∀ᶠ k : ℕ in Filter.atTop, ∀ e ∈ T.bins 0 1, 1/((k:ℝ)+1) ≤ e.2-e.1 := by
    rw [Filter.eventually_all_finset]
    intro e he
    exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
      (sub_pos.mpr (T.proper he).2.1)
  obtain ⟨k,hk⟩ := hw.exists
  exact mem_iUnion.mpr ⟨k,hk⟩

end OracleCount.Patterns
