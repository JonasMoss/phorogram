module
public import GridCounts.WindowSplice
public import GridCounts.ConeLimit
import Mathlib.Tactic

/-! # Extremal counts for a window with prescribed endpoints

For oracle/notes/ratio-one-general.md, §3, Corollary 3. Count both
endpoints in a closed window. The constrained paths start and finish
at those endpoints. Ties between different numbers of bins are allowed.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def optimalCounts (S : Set ℝ) (F : ℝ → ℝ → ℝ) (l r : ℝ) : Set ℕ :=
  {k | ∃ x n, x 0 = l ∧ x n = r ∧ BestPath S F x n ∧ (x '' Iic n).ncard = k}

variable {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x y : ℕ → ℝ} {n m : ℕ} {l r c d : ℝ}

theorem BestPath.knots_subset (hx : BestPath S F x n) (hl : x 0 = l) (hr : x n = r) :
    x '' Iic n ⊆ S ∩ Icc l r := by
  rintro _ ⟨i,hi,rfl⟩
  rw [← hl,← hr]
  exact ⟨hx.mem _ hi,hx.ordered (Nat.zero_le i) hi,hx.ordered hi le_rfl⟩

theorem optimalCounts_bdd (F : ℝ → ℝ → ℝ) (hs : (S ∩ Icc l r).Finite) :
    BddAbove (optimalCounts S F l r) := by
  refine ⟨(S ∩ Icc l r).ncard,?_⟩
  rintro k ⟨x,n,hl,hr,hx,rfl⟩
  exact ncard_le_ncard (hx.knots_subset hl hr) hs

theorem optimalCounts_attained (F : ℝ → ℝ → ℝ) (hl : l ∈ S) (hr : r ∈ S)
    (hlr : l < r) (hs : (S ∩ Icc l r).Finite) :
    sInf (optimalCounts S F l r) ∈ optimalCounts S F l r ∧
    sSup (optimalCounts S F l r) ∈ optimalCounts S F l r := by
  obtain ⟨x,n,h₀,h₁,h⟩ := finite_best_path F hl hr hlr hs
  have hn : (optimalCounts S F l r).Nonempty := ⟨_,x,n,h₀,h₁,h,rfl⟩
  exact ⟨Nat.sInf_mem hn,Nat.sSup_mem hn (optimalCounts_bdd F hs)⟩

/-- Keep the outside of y and the inside of x. The resulting count
belongs to the set of constrained optimal counts even in a tie. -/
theorem BestPath.splice_count (hx : BestPath S F x n) (hy : BestPath S F y m)
    (hl : y 0 = l) (hr : y m = r) (hcd : c < d)
    (hc : c ∈ (x '' Iic n) ∩ (y '' Iic m)) (hd : d ∈ (x '' Iic n) ∩ (y '' Iic m)) :
    ((y '' Iic m) \ Icc c d).ncard + ((x '' Iic n) ∩ Icc c d).ncard ∈
      optimalCounts S F l r := by
  obtain ⟨z,k,h₀,h₁,hz,he⟩ := hx.restrict_set hc.1 hd.1 hcd
  obtain ⟨i,hi,hic⟩ := hc.2
  obtain ⟨j,hj,hjd⟩ := hd.2
  have hij : i ≤ j := le_of_not_gt fun h =>
    hcd.not_ge (by simpa only [hic,hjd] using hy.ordered h.le hi)
  obtain ⟨v,hv₀,hv₁,hv,_,hset⟩ := hy.replace_between hz hij hj
    (h₀.trans hic.symm) (h₁.trans hjd.symm)
  refine ⟨v,_,hv₀.trans hl,hv₁.trans hr,hv,?_⟩
  rw [hset,hic,hjd,← he]
  exact ncard_union_eq (disjoint_left.mpr fun _ h₁ h₂ => h₁.2 h₂.2)
    (((finite_Iic _).image _).sdiff) (((finite_Iic _).image _).inter_of_left _)

/-- The exact two inequalities of Corollary 3. On the lower side the
error counts the constrained knots outside the shared span. On the
upper side it counts the global knots there. -/
theorem BestPath.window_sandwich (hx : BestPath S F x n) (hy : BestPath S F y m)
    (hl : y 0 = l) (hr : y m = r) (hs : (S ∩ Icc l r).Finite) (hcd : c < d)
    (hc : c ∈ (x '' Iic n) ∩ (y '' Iic m)) (hd : d ∈ (x '' Iic n) ∩ (y '' Iic m)) :
    let X := (x '' Iic n) ∩ Icc l r
    let D := optimalCounts S F l r
    sInf D ≤ X.ncard + ((y '' Iic m) \ Icc c d).ncard ∧
    X.ncard ≤ sSup D + (X \ Icc c d).ncard := by
  have h := hx.splice_count hy hl hr hcd hc hd
  have hsub := hy.knots_subset hl hr
  have hI : Icc c d ⊆ Icc l r := Icc_subset_Icc (hsub hc.2).2.1 (hsub hd.2).2.2
  have he := ncard_inter_add_ncard_sdiff_eq_ncard ((x '' Iic n) ∩ Icc l r) (Icc c d)
    (((finite_Iic _).image _).inter_of_left _)
  rw [inter_assoc,inter_eq_self_of_subset_right hI] at he
  have hlow := csInf_le (OrderBot.bddBelow _) h
  have hhigh := le_csSup (optimalCounts_bdd F hs) h
  dsimp only
  omega

end OracleCount.GridCone
