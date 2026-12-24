module

public import HaarRisk.DictBase
import Mathlib.Tactic

/-! # Refining a tree to a prescribed range of widths

Only terminal intervals wider than b are split. Each such branch loses at
least η b in length per split, so an additive depth bound suffices.
The same refinement works for every realization of the noise. -/

noncomputable section
namespace OracleCount.HaarRisk

variable {D : ℝ → ℝ → Finset ℝ} {η a b l r : ℝ} {T : Tree}

private theorem build_band (hη : 0 < η)
    (hs : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ t ∈ D x y,
      x < t ∧ t < y ∧ η*(y-x) ≤ t-x ∧ η*(y-x) ≤ y-t)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hw : η*b ≤ r-l)
    (k : ℕ) (hk : r-l ≤ b+k*(η*b)) :
    ∃ U : Tree, U.Valid η l r ∧ U.Allowed D l r ∧
      ∀ e ∈ U.bins l r, η*b ≤ e.2-e.1 ∧ e.2-e.1 ≤ b := by
  induction k generalizing l r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hk
    exact ⟨.leaf,hlr,trivial,by simpa [Tree.bins] using And.intro hw hk⟩
  | succ k ih =>
    by_cases h : r-l ≤ b
    · exact ⟨.leaf,hlr,trivial,by simpa [Tree.bins] using And.intro hw h⟩
    obtain ⟨t,ht,hlt,htr,ha,hb⟩ := hs l r hl hlr hr
    have hd := mul_le_mul_of_nonneg_left (le_of_not_ge h) hη.le
    rw [Nat.cast_succ] at hk
    obtain ⟨L,hL,dL,wL⟩ := ih hl hlt (htr.le.trans hr) (hd.trans ha) (by linarith)
    obtain ⟨R,hR,dR,wR⟩ := ih (hl.trans hlt.le) htr hr (hd.trans hb) (by linarith)
    refine ⟨.split t L R,⟨hlt,htr,ha,hb,hL,hR⟩,⟨ht,dL,dR⟩,?_⟩
    intro e he
    rw [Tree.bins] at he
    exact (Finset.mem_union.mp he).elim (wL e) (wR e)

private theorem subtree_bound (hl : 0 ≤ l) (hr : r ≤ 1) (hv : T.Valid η l r)
    (A N : ℝ → ℝ → ℝ)
    (ha : ∀ x t y, 0 ≤ x → x < t → t < y → y ≤ 1 → A x t + A t y ≤ A x y) :
    T.fold (fun _ _ _ => 0) (fun x y => A x y + N x y) l r ≤
      A l r + ∑ e ∈ T.bins l r, N e.1 e.2 := by
  induction T generalizing l r with
  | leaf => simp [Tree.fold,Tree.bins]
  | split t L R ih jh =>
    rw [Tree.fold,zero_add,Tree.bins,Finset.sum_union hv.bins_disjoint]
    rw [Tree.Valid] at hv
    obtain ⟨hlt,htr,-,-,hL,hR⟩ := hv
    have h₁ := ih hl (htr.le.trans hr) hL
    have h₂ := jh (hl.trans hlt.le) hr hR
    linarith only [h₁,h₂,ha l t r hl hlt htr hr]

/-- Impose an upper width without violating a previous lower bound.
B consists of leaves introduced by splitting the oversized terminals.
Only their noise is charged in the comparison. -/
public theorem refine_band (hη : 0 < η) (hb : 0 < b) (hab : a ≤ η*b)
    (hs : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ t ∈ D x y,
      x < t ∧ t < y ∧ η*(y-x) ≤ t-x ∧ η*(y-x) ≤ y-t)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hv : T.Valid η l r) (hd : T.Allowed D l r)
    (hw : ∀ e ∈ T.bins l r, a ≤ e.2-e.1) :
    ∃ U : Tree, Prunes T U ∧ U.Valid η l r ∧ U.Allowed D l r ∧
      (∀ e ∈ U.bins l r, a ≤ e.2-e.1 ∧ e.2-e.1 ≤ b) ∧
      ∃ B : Bins, B ⊆ U.bins l r ∧ (∀ e ∈ B, η*b ≤ e.2-e.1 ∧ e.2-e.1 ≤ b) ∧
        ∀ A N : ℝ → ℝ → ℝ,
          (∀ x t y, 0 ≤ x → x < t → t < y → y ≤ 1 → A x t + A t y ≤ A x y) →
          (∀ x y, 0 ≤ x → x < y → y ≤ 1 → 0 ≤ N x y) →
          U.fold (fun _ _ _ => 0) (fun x y => A x y + N x y) l r ≤
          T.fold (fun _ _ _ => 0) (fun x y => A x y + N x y) l r + ∑ e ∈ B, N e.1 e.2 := by
  induction T generalizing l r with
  | leaf =>
    by_cases h : r-l ≤ b
    · have h₁ : a ≤ r-l := by simpa [Tree.bins] using hw
      exact ⟨.leaf,.stop _,hv,hd,by simpa [Tree.bins] using And.intro h₁ h,
        ∅,Finset.empty_subset _,by simp,by simp⟩
    obtain ⟨t,-,hlt,htr,ht,-⟩ := hs l r hl hv.lt hr
    have hd' : η*b ≤ r-l := (mul_le_mul_of_nonneg_left (le_of_not_ge h) hη.le).trans (by linarith)
    obtain ⟨k,hk⟩ := exists_nat_gt ((r-l-b)/(η*b))
    obtain ⟨U,hU,dU,wU⟩ := build_band hη hs hl hv.lt hr hd' k
      (by linarith only [(div_lt_iff₀ (mul_pos hη hb)).mp hk])
    refine ⟨U,.stop _,hU,dU,fun e he => ⟨hab.trans (wU e he).1,(wU e he).2⟩,
      U.bins l r,Finset.Subset.refl _,wU,fun A N ha hn => ?_⟩
    rw [Tree.fold]
    exact (subtree_bound hl hr hU A N ha).trans
      (add_le_add (le_add_of_nonneg_right (hn l r hl hv.lt hr)) le_rfl)
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    rw [Tree.Allowed] at hd
    rw [Tree.bins] at hw
    obtain ⟨hlt,htr,h₁,h₂,hL,hR⟩ := hv
    obtain ⟨U,pu,vu,du,wu,B,hB,wB,cB⟩ := ih hl (htr.le.trans hr) hL hd.2.1
      (fun e he => hw e (Finset.mem_union_left _ he))
    obtain ⟨V,pv,vv,dv,wv,C,hC,wC,cC⟩ := jh (hl.trans hlt.le) hr hR hd.2.2
      (fun e he => hw e (Finset.mem_union_right _ he))
    have hUV : (Tree.split t U V).Valid η l r := ⟨hlt,htr,h₁,h₂,vu,vv⟩
    refine ⟨.split t U V,.keep t pu pv,hUV,⟨hd.1,du,dv⟩,?_,B ∪ C,?_,?_,?_⟩
    · intro e he
      rw [Tree.bins] at he
      exact (Finset.mem_union.mp he).elim (wu e) (wv e)
    · rw [Tree.bins]
      exact Finset.union_subset_union hB hC
    · intro e he
      exact (Finset.mem_union.mp he).elim (wB e) (wC e)
    · intro A N ha hn
      rw [Tree.fold,zero_add,Tree.fold,zero_add,Finset.sum_union (hUV.bins_disjoint.mono hB hC)]
      linarith only [cB A N ha hn,cC A N ha hn]

end OracleCount.HaarRisk
