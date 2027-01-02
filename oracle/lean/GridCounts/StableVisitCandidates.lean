module
public import GridCounts.StableVisitPoolCover
public import GridCounts.StableVisitPoolSmooth
public import GridCounts.StableVisitTubeDensity
import Mathlib.Tactic

/-! # A common bound for all possible changes in one block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Allow any finite list of sites actually in the strips, with any
choices of endpoints. The list can contain unused lattice sites.
Bounds on its size and the neighboring increments follow from the
same two pools, even if several chords use one site.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u D H C b K L J v w : ℝ} {hu : 0 < u}
  {W : ℝ → ℝ} {x y : ℕ → ℝ} {P r N j m i k : ℕ}

def visitCandidate (b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (D : ℝ)
    (x : ℕ → ℝ) (j i : ℕ) (z : ℝ) : Prop :=
  ∃ a c, visitSpan b P r i x j a c ∧ (z,W z) ∈ visitTube W D (x a) (x c)

def visitControlled (u b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (D J H : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∃ U : Finset ℝ, (U.card:ℝ) ≤ J ∧ (∀ z ∈ U, visitSmooth u (H*√u) W z) ∧
    ∀ z ∈ latticeSites 0 u, visitCandidate b P r W D x j i z ∨
      visitCandidate b P r W D y m i z → z ∈ U

theorem visit_controlled
    (hx : Route (latticeSites 0 u) 0 L x j) (hy : Route (latticeSites 0 u) 0 L y m)
    (ox : BestPath (latticeSites 0 u) (fee W id v) x j)
    (oy : BestPath (latticeSites 0 u) (fee W id w) y m)
    (hb : 0 < b) (hP : 0 < P) (hD : P*b ≤ D)
    (hv : K*|v| ≤ D^3) (hw : K*|w| ≤ D^3)
    (hk : visitWeight b P r x j y m i ≤ K)
    (hH : 0 < H) (hc : C*u+4*D^2 ≤ 2*√u)
    (fx : visitUnmarked b P r (visitFault hu D (4*D^2) (H*√u) N) W x j i)
    (fy : visitUnmarked b P r (visitFault hu D (4*D^2) (H*√u) N) W y m i)
    (sx : ∀ n ≤ j, ∀ l ≤ j, |W (x n)-W (x l)| ≤ C*|x n-x l|)
    (sy : ∀ n ≤ m, ∀ l ≤ m, |W (y n)-W (y l)| ≤ C*|y n-y l|) :
    visitControlled u b P r W D (K*N) (H+2) x j y m i := by
  let X := visitPool hu D (4*D^2) b P r W x j i
  let Y := visitPool hu D (4*D^2) b P r W y m i
  refine ⟨X ∪ Y,?_,?_,?_⟩
  · have hs : ((X ∪ Y).card:ℝ) ≤ (X.card:ℝ) + Y.card := by exact_mod_cast card_union_le X Y
    refine (hs.trans (add_le_add fx.pool_card fy.pool_card)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
  · intro z hz
    have h : visitSmooth u (H*√u+C*u+4*D^2) W z := by
      rcases mem_union.mp hz with hz|hz
      · exact fx.smooth hx (by positivity) (by positivity) sx _ hz
      exact fy.smooth hy (by positivity) (by positivity) sy _ hz
    have h' : H*√u+C*u+4*D^2 ≤ (H+2)*√u := by linarith
    exact ⟨h.1.trans h',h.2.trans h'⟩
  · rintro z hz (⟨a,c,hs,hm⟩|⟨a,c,hs,hm⟩)
    · have h : visitLoad b P r x j i ≤ K :=
        (le_add_of_nonneg_right (show 0 ≤ visitLoad b P r y m i from Nat.cast_nonneg _)).trans hk
      exact mem_union_left _ (hx.visit_pool_mem ox hb hP hD hv h hs hz hm)
    · have h : visitLoad b P r y m i ≤ K :=
        (le_add_of_nonneg_left (show 0 ≤ visitLoad b P r x j i from Nat.cast_nonneg _)).trans hk
      exact mem_union_right _ (hy.visit_pool_mem oy hb hP hD hw h hs hz hm)

theorem visitControlled.steps {p : Path × Path}
    (h : visitControlled u b P r (linePath p) D J H x j y m i)
    (hu : 0 < u) {I : Finset ℕ}
    (hI : ∀ n ∈ I, visitCandidate b P r (linePath p) D x j i (u*n) ∨
      visitCandidate b P r (linePath p) D y m i (u*n)) :
    (I.card:ℝ) ≤ J ∧ ∀ l ∈ visitTouched k I, |lineSteps k 0 u p l| ≤ H*√u := by
  obtain ⟨U,hU,hs,hm⟩ := h
  have hmem (n : ℕ) (hn : n ∈ I) : u*n ∈ U :=
    hm _ ⟨(n : ℤ),by simp⟩ (hI n hn)
  constructor
  · have hsub : I.image (fun n : ℕ => u*n) ⊆ U := image_subset_iff.mpr hmem
    have hi : Function.Injective (fun n : ℕ => u*n) :=
      fun _ _ he => Nat.cast_injective (mul_left_cancel₀ hu.ne' he)
    have hh := card_le_card hsub
    rw [card_image_of_injective _ hi] at hh
    exact le_trans (Nat.cast_le.mpr hh) hU
  intro l hl
  simp only [lineSteps,zero_add,Fin.val_succ,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  rcases (mem_filter.mp hl).2 with hl|hl
  · exact (hs _ (hmem _ hl)).2
  simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_sub_cancel_right] using
    (hs _ (hmem _ hl)).1

end OracleCount.GridCone
