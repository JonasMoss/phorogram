module
public import HaarRisk.DictBase
import Mathlib.Tactic

/-! A lower bound on leaf width turns local finite menus into a finite search space. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

def floorTrees (D : ℝ → ℝ → Finset ℝ) (η a l r : ℝ) : Set Tree :=
  {T | T.Valid η l r ∧ T.Allowed D l r ∧ ∀ e ∈ T.bins l r, a ≤ e.2-e.1}

variable {D : ℝ → ℝ → Finset ℝ} {η a l r : ℝ} {T : Tree}

theorem floorTrees_width (h : T ∈ floorTrees D η a l r) : a ≤ r-l := by
  obtain ⟨hv,hd,hw⟩ := h
  clear hd
  induction T generalizing l r with
  | leaf => exact hw (l,r) (by simp [Tree.bins])
  | split t L R ih _ =>
    rw [Tree.Valid] at hv
    rw [Tree.bins] at hw
    exact (ih hv.2.2.2.2.1 (fun e he => hw e (Finset.mem_union_left _ he))).trans
      (by linarith [hv.2.1])

theorem floorTrees_finite (D : ℝ → ℝ → Finset ℝ) (η : ℝ) (ha : 0 < a) (l r : ℝ) :
    (floorTrees D η a l r).Finite := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((r-l)/a)
  have h : r-l ≤ k*a := ((div_lt_iff₀ ha).mp hk).le
  clear hk
  induction k generalizing l r with
  | zero =>
    apply finite_empty.subset
    intro T ht
    have := floorTrees_width ht
    simp at h
    linarith
  | succ k ih =>
    let S := fun t => (fun p : Tree × Tree => Tree.split t p.1 p.2) ''
      (floorTrees D η a l t ×ˢ floorTrees D η a t r)
    have hf : (⋃ t ∈ {t ∈ (↑(D l r) : Set ℝ) | a ≤ t-l ∧ a ≤ r-t}, S t).Finite := by
      apply ((D l r).finite_toSet.sep _).biUnion
      rintro t ⟨_,hl,hr⟩
      push_cast at h
      exact ((ih l t (by nlinarith)).prod (ih t r (by nlinarith))).image _
    apply (hf.insert Tree.leaf).subset
    rintro (_|⟨t,L,R⟩) ht
    · exact mem_insert _ _
    obtain ⟨hv,hd,hw⟩ := ht
    rw [Tree.Valid] at hv
    rw [Tree.Allowed] at hd
    rw [Tree.bins] at hw
    have hL : L ∈ floorTrees D η a l t :=
      ⟨hv.2.2.2.2.1,hd.2.1,fun e he => hw e (Finset.mem_union_left _ he)⟩
    have hR : R ∈ floorTrees D η a t r :=
      ⟨hv.2.2.2.2.2,hd.2.2,fun e he => hw e (Finset.mem_union_right _ he)⟩
    exact mem_insert_iff.mpr (.inr (mem_iUnion₂.mpr
      ⟨t,⟨hd.1,floorTrees_width hL,floorTrees_width hR⟩,⟨(L,R),⟨hL,hR⟩,rfl⟩⟩))

end OracleCount.HaarRisk
