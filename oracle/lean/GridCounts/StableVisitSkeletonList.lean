module
public import GridCounts.StableVisitSkeletonSum
public import GridCounts.StableVisitReadyMove
import Mathlib.Tactic

/-! # Anchor paths determined by untouched heights

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Discard any code which leaves the window or touches a site that
may be exchanged. The remaining list is determined by the exterior,
even if all the interior heights are changed at once.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {j k : ℕ} {t u K : ℝ} {x y : ℕ → ℝ} {W V : ℝ → ℝ} {S : Set (Fin k)}

theorem visitSkeletonTest.transfer (h : visitSkeletonTest t K j x W)
    (he : ∀ i ≤ j, x i = y i) {c : ℝ} (hv : ∀ i ≤ j, W (x i) = V (y i)+c) :
    visitSkeletonTest t K j y V := by
  have hw (i : ℕ) (hi : i < j) : markWidth t x i = markWidth t y i := by
    rw [markWidth,markWidth,he _ hi,he i hi.le]
  have hb : markBudget t x j = markBudget t y j := by
    unfold markBudget
    congr 1
    exact sum_congr rfl fun i hi => by rw [hw i (mem_range.mp hi)]
  refine ⟨hb ▸ h.1,?_⟩
  intro i hi
  have h₁ : i+2 ≤ j := by omega
  have h₂ : i+1 ≤ j := by omega
  have h₃ : i ≤ j := by omega
  have hh := h.2 i hi
  unfold visitTurnCap markBound edgeTurn edgeSlope at hh ⊢
  simp only [hw i (by omega),hw (i+1) h₁,hv i h₃,hv _ h₂,hv _ h₁,add_sub_add_right_eq_sub] at hh
  rw [he i h₃,he _ h₂,he _ h₁] at hh
  exact hh

def visitOutside (u : ℝ) (S : Set (Fin k)) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  ∀ i ≤ j, ∀ n ∈ S, x i ≠ u*(n.val+1:ℕ)

def visitAnchorList (u t K : ℝ) (S : Set (Fin k)) (j : ℕ) (v : Fin k → ℝ) :=
  (visitSkeletons t u K k j (readGrid (1/u) (gridPath v))).filter fun f =>
    Route (latticeSites 0 u) 0 (u*k) (decodeWidth u f) j ∧ visitOutside u S (decodeWidth u f) j

theorem visitAnchorList_fixed (hu : 0 < u) {v w : Fin k → ℝ}
    (h : ∀ i ∉ S, visitHeights v i = visitHeights w i) :
    visitAnchorList u t K S j v = visitAnchorList u t K S j w := by
  suffices ∀ v w : Fin k → ℝ, (∀ i ∉ S, visitHeights v i = visitHeights w i) →
      visitAnchorList u t K S j v ⊆ visitAnchorList u t K S j w from
    Subset.antisymm (this v w h) (this w v fun i hi => (h i hi).symm)
  intro v w hv f hf
  obtain ⟨ht,hx,ho⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hx,ho⟩
  apply visitSkeletonTest.transfer (mem_filter.mp ht).2 (fun _ _ => rfl) (c:=0)
  intro i hi
  obtain ⟨n,hn⟩ := jump_site_index hu (hx.site hi)
  rw [← hn,jump_readGrid hu,jump_readGrid hu,add_zero]
  cases n using Fin.cases with
  | zero => simp [gridPath]
  | succ n => exact hv n fun hm => ho i hi n hm hn.symm

theorem visitAnchorList_sample (hu : 0 < u) (t K : ℝ) (S : Set (Fin k))
    (j : ℕ) (p : Path × Path) :
    visitAnchorList u t K S j (lineSteps k 0 u p) ⊆ visitSkeletons t u K k j (linePath p) := by
  intro f hf
  obtain ⟨ht,hx,_⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  apply visitSkeletonTest.transfer (mem_filter.mp ht).2 (fun _ _ => rfl) (c:= -linePath p 0)
  intro i hi
  obtain ⟨n,hn⟩ := jump_site_index hu (hx.site hi)
  rw [← hn,jump_readGrid hu,← Function.comp_apply (g:=lineSteps k 0 u) (f:=gridPath),
    ← lineGrid_eq,lineGrid,zero_add,sub_eq_add_neg]

theorem visitSkeletonTest.listed {p : Path × Path}
    (h : visitSkeletonTest t K j x (linePath p)) (hu : 0 < u)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j) (ho : visitOutside u S x j) :
    ∃ f ∈ visitAnchorList u t K S j (lineSteps k 0 u p), ∀ i ≤ j, x i = decodeWidth u f i := by
  obtain ⟨f,hf⟩ := encodeWidth hu hx
  refine ⟨f,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_,?_⟩,hf⟩
  · apply h.transfer hf (c:=linePath p 0)
    intro i hi
    obtain ⟨n,hn⟩ := jump_site_index hu (hx.site hi)
    rw [← hf i hi,← hn,jump_readGrid hu,← Function.comp_apply (g:=lineSteps k 0 u) (f:=gridPath),
      ← lineGrid_eq,lineGrid,zero_add,sub_add_cancel]
  · refine ⟨(hf 0 (Nat.zero_le _)).symm.trans hx.left,(hf j le_rfl).symm.trans hx.right,?_,?_⟩
    · intro i hi
      rw [← hf i hi]
      exact hx.mem i hi
    intro i hi
    rw [← hf i hi.le,← hf _ hi]
    exact hx.inc i hi
  · intro i hi
    rw [← hf _ hi]
    exact ho i hi

end OracleCount.GridCone
