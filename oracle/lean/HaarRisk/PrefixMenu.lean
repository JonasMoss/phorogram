module
public import HaarRisk.DictBase
import Mathlib.Tactic

/-! Force a fixed prefix by restricting the available cuts at its internal
nodes. Early stopping is still permitted, but a sufficiently fine tree
must include that prefix. All choices within its terminal bins stay free. -/

noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {T : Tree} {D E : ℝ → ℝ → Finset ℝ} {η l r : ℝ}

theorem Tree.Allowed.mono (ha : T.Allowed D l r) (h : ∀ x y, D x y ⊆ E x y) :
    T.Allowed E l r := by
  induction T generalizing l r with
  | leaf => trivial
  | split t L R ih jh =>
    rw [Tree.Allowed] at ha ⊢
    exact ⟨h l r ha.1,ih ha.2.1,jh ha.2.2⟩

theorem Tree.Valid.allowed_congr (hv : T.Valid η l r)
    (h : ∀ x y, l ≤ x → x < y → y ≤ r → D x y = E x y) :
    T.Allowed D l r ↔ T.Allowed E l r := by
  induction T generalizing l r with
  | leaf => exact Iff.rfl
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    rw [Tree.Allowed, Tree.Allowed, h l r le_rfl (hl.trans hr) le_rfl,
      ih hL (fun x y h₁ h₂ h₃ => h x y h₁ h₂ (h₃.trans hr.le)),
      jh hR (fun x y h₁ => h x y (hl.le.trans h₁))]

theorem prefix_menu (hv : T.Valid η l r) (ha : T.Allowed D l r) :
    ∃ E : ℝ → ℝ → Finset ℝ, (∀ x y, E x y ⊆ D x y) ∧
      (∀ x y, E x y = D x y ∨ (E x y).Nonempty) ∧ T.Allowed E l r ∧
      (∀ e ∈ T.bins l r, ∀ x y, e.1 ≤ x → x < y → y ≤ e.2 → E x y = D x y) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ U : Tree, U.Valid 0 l r → U.Allowed E l r →
        (∀ e ∈ U.bins l r, e.2-e.1 ≤ γ) → Prunes T U := by
  induction T generalizing l r with
  | leaf =>
    exact ⟨D,fun _ _ => Finset.Subset.refl _,fun _ _ => .inl rfl,ha,
      fun _ _ _ _ _ _ _ => rfl,1,one_pos,fun U _ _ _ => .stop U⟩
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    rw [Tree.Allowed] at ha
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    obtain ⟨ht,haL,haR⟩ := ha
    obtain ⟨A,hsA,hnA,hA,heA,a,ha,hpA⟩ := ih hL haL
    obtain ⟨B,hsB,hnB,hB,heB,b,hb,hpB⟩ := jh hR haR
    let E := fun x y : ℝ => if y ≤ t then A x y else if t ≤ x then B x y
      else if x = l ∧ y = r then {t} else D x y
    have root : E l r = {t} := by simp [E,hr.not_ge,hl.not_ge]
    have left (x y : ℝ) (_ : l ≤ x) (_ : x < y) (hy : y ≤ t) : E x y = A x y :=
      ite_eq_left hy
    have right (x y : ℝ) (hx : t ≤ x) (hxy : x < y) (_ : y ≤ r) : E x y = B x y := by
      simp [E,(hx.trans_lt hxy).not_ge,hx]
    refine ⟨E,?_,?_,?_,?_,min (min a b) ((r-l)/2),
      lt_min (lt_min ha hb) (half_pos (sub_pos.mpr (hl.trans hr))),?_⟩
    · intro x y
      unfold E
      split_ifs with h₁ h₂ h₃
      · exact hsA x y
      · exact hsB x y
      · rw [h₃.1,h₃.2]
        exact Finset.singleton_subset_iff.mpr ht
      · exact Finset.Subset.refl _
    · intro x y
      unfold E
      split_ifs
      · exact hnA x y
      · exact hnB x y
      · exact .inr (Finset.singleton_nonempty _)
      · exact .inl rfl
    · rw [Tree.Allowed,root]
      exact ⟨Finset.mem_singleton_self _,(hL.allowed_congr left).mpr hA,
        (hR.allowed_congr right).mpr hB⟩
    · intro e he x y hx hxy hy
      rw [Tree.bins] at he
      rcases Finset.mem_union.mp he with he|he
      · obtain ⟨h₁,_,h₂⟩ := hL.bins_part.proper e he
        exact (left x y (h₁.trans hx) hxy (hy.trans h₂)).trans (heA e he x y hx hxy hy)
      · obtain ⟨h₁,_,h₂⟩ := hR.bins_part.proper e he
        exact (right x y (h₁.trans hx) hxy (hy.trans h₂)).trans (heB e he x y hx hxy hy)
    · intro U hu hd hw
      cases U with
      | leaf =>
        have h : r-l ≤ (r-l)/2 :=
          (hw (l,r) (by simp [Tree.bins])).trans (min_le_right _ _)
        linarith
      | split u V W =>
        rw [Tree.Allowed,root,Finset.mem_singleton] at hd
        have eq := hd.1
        subst u
        rw [Tree.Valid] at hu
        rw [Tree.bins] at hw
        obtain ⟨_,_,_,_,hV,hW⟩ := hu
        refine .keep t (hpA V hV ((hV.allowed_congr left).mp hd.2.1) ?_)
          (hpB W hW ((hW.allowed_congr right).mp hd.2.2) ?_)
        · intro e he
          exact (hw e (Finset.mem_union_left _ he)).trans
            ((min_le_left _ _).trans (min_le_left _ _))
        · intro e he
          exact (hw e (Finset.mem_union_right _ he)).trans
            ((min_le_left _ _).trans (min_le_right _ _))

end OracleCount.HaarRisk
