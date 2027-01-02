module
public import GridCounts.StablePinSum
public import GridCounts.StableSlideRoute
import Mathlib.Tactic

/-! # Prefix minima through prescribed reference vertices

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The prefix minimum can be extended by a free optimal segment whenever
no prescribed site lies strictly inside that segment. This includes
every single edge of the reference route.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def tollPrefix (S : Set ℝ) (l : ℝ) (P : Finset ℝ) (F : ℝ → ℝ → ℝ) (a : ℝ) :=
  sInf (routeCosts S l a (viaSites (P.filter (· ≤ a))) F)

variable {S : Set ℝ} {l r a b : ℝ} {P : Finset ℝ} {x : ℕ → ℝ} {j i k : ℕ}

theorem tollPrefix_empty (S : Set ℝ) (l : ℝ) (F : ℝ → ℝ → ℝ) (a : ℝ) :
    tollPrefix S l ∅ F a = segmentValue S l a F := by
  have h : viaSites ∅ = fun _ _ => True := by funext y n; simp [viaSites]
  simp [tollPrefix,h,segmentValue]

theorem Route.tollPrefix_min (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hp : viaSites P x j) (hi : i ≤ j) (F : ℝ → ℝ → ℝ) :
    IsLeast (routeCosts S l (x i) (viaSites (P.filter (· ≤ x i))) F)
      (tollPrefix S l P F (x i)) ∧ tollPrefix S l P F (x i) ≤ pathCost F x 0 i := by
  have hxi : Route S l (x i) x i :=
    ⟨hx.left,rfl,fun t ht => hx.mem t (ht.trans hi),fun t ht => hx.inc t (ht.trans_le hi)⟩
  have hv : viaSites (P.filter (· ≤ x i)) x i := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨n,hn,rfl⟩ := hp p h₁
    exact ⟨n,le_of_not_gt fun hlt => h₂.not_gt (hx.mono hi hn hlt),rfl⟩
  have hm := hxi.minimum hv (hs.subset (Set.inter_subset_inter_right _
    (Set.Icc_subset_Icc le_rfl (hx.site hi).2.2))) F
  exact ⟨hm,hm.2 (mem_routeCosts.mpr ⟨x,i,hxi,hv,rfl⟩)⟩

theorem Route.tollPrefix_extend (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hp : viaSites P x j) (ha : UsesSite x j a) (hb : UsesSite x j b) (hab : a ≤ b)
    (hgap : ∀ p ∈ P, p ≤ a ∨ b ≤ p) (F : ℝ → ℝ → ℝ) :
    tollPrefix S l P F b ≤ tollPrefix S l P F a + segmentValue S a b F := by
  obtain ⟨i,hi,rfl⟩ := ha
  obtain ⟨k,hk,rfl⟩ := hb
  have hf := hs.subset (Set.inter_subset_inter_right _
    (Set.Icc_subset_Icc (hx.site hi).2.1 (hx.site hk).2.2))
  obtain ⟨y,m,hy,hpy,ey⟩ := mem_routeCosts.mp (hx.tollPrefix_min hs hp hi F).1.1
  obtain ⟨w,n,hw,_,ew⟩ := mem_routeCosts.mp
    (segment_min hf (hx.mem i hi) (hx.mem k hk) hab F).1
  obtain ⟨z,t,hz,hpz,ez⟩ := mem_routeCosts.mp (hy.join_pins hw hpy F)
  apply (hx.tollPrefix_min hs hp hk F).1.2
  refine mem_routeCosts.mpr ⟨z,t,hz,?_,ez.trans (congrArg₂ (· + ·) ey ew)⟩
  intro p h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  rcases hgap p h₁ with hle|hle
  · exact hpz p (mem_insert_of_mem (mem_filter.mpr ⟨h₁,hle⟩))
  exact ⟨t,le_rfl,hz.right.trans (le_antisymm hle h₂)⟩

theorem Route.tollPrefix_compare (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hp : viaSites P x j) (hik : i ≤ k) (hk : k ≤ j) (F : ℝ → ℝ → ℝ) :
    pathCost F x 0 i - tollPrefix S l P F (x i) ≤
      pathCost F x 0 k - tollPrefix S l P F (x k) := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    have hgap : ∀ p ∈ P, p ≤ x k ∨ x (k+1) ≤ p := by
      intro p h
      obtain ⟨n,hn,rfl⟩ := hp p h
      rcases le_or_gt n k with hn'|hn'
      · exact .inl (hx.mono.monotoneOn hn (Nat.le_of_succ_le hk) hn')
      exact .inr (hx.mono.monotoneOn hk hn hn')
    have h₁ := hx.tollPrefix_extend hs hp ⟨k,Nat.le_of_succ_le hk,rfl⟩
      ⟨k+1,hk,rfl⟩ (hx.inc k hk).le hgap F
    have h₂ := hx.slide_segment_part hs k.le_succ hk (fun n _ hn => hx.mem n (hn.trans hk)) F
    linarith only [ih (Nat.le_of_succ_le hk),h₁,h₂,pathCost_add F x (Nat.zero_le k) k.le_succ]

end OracleCount.GridCone
