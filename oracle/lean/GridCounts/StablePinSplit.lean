module
public import GridCounts.StablePinSites
public import GridCounts.StableSlideTriangle
import Mathlib.Tactic

/-! # Splitting a family of constrained routes at its last required site

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The feasible costs are exactly the sums of a constrained prefix
cost and a free suffix cost. Either piece may have zero edges.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def viaSites (A : Finset ℝ) (x : ℕ → ℝ) (j : ℕ) := ∀ a ∈ A, UsesSite x j a

variable {S : Set ℝ} {l r b : ℝ} {A : Finset ℝ} {x y : ℕ → ℝ} {j k : ℕ}

theorem Route.join_pins (hx : Route S l b x j) (hy : Route S b r y k)
    (hp : viaSites A x j) (F : ℝ → ℝ → ℝ) :
    pathCost F x 0 j + pathCost F y 0 k ∈ routeCosts S l r (viaSites (insert b A)) F := by
  let z := fun i => if i ≤ j then x i else y (i-j)
  have hl (i) (hi : i ≤ j) : z i = x i := by simp [z,hi]
  have hr (i) : z (j+i) = y i := by
    cases i with
    | zero => simpa using (hl j le_rfl).trans (hx.right.trans hy.left.symm)
    | succ i => simp [z]
  refine mem_routeCosts.mpr ⟨z,j+k,⟨(hl 0 (Nat.zero_le _)).trans hx.left,
    (hr k).trans hy.right,?_,?_⟩,?_,?_⟩
  · intro i hi
    by_cases h : i ≤ j
    · rw [hl i h]
      exact hx.mem i h
    rw [show i = j+(i-j) by omega,hr]
    exact hy.mem _ (by omega)
  · intro i hi
    by_cases h : i < j
    · rw [hl i h.le,hl _ h]
      exact hx.inc i h
    rw [show i = j+(i-j) by omega,add_assoc,hr,hr]
    exact hy.inc _ (by omega)
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨j,by omega,(hl j le_rfl).trans hx.right⟩
    obtain ⟨i,hi,he⟩ := hp a ha
    exact ⟨i,by omega,(hl i hi).trans he⟩
  · have h₁ : pathCost F z 0 j = pathCost F x 0 j := by
      simpa using pathCost_shift F (x:=z) (y:=x) (a:=0) (b:=0) (m:=j)
        (fun i hi => by simpa using hl i hi)
    have h₂ : pathCost F z j (j+k) = pathCost F y 0 k := by
      simpa using pathCost_shift F (x:=z) (y:=y) (a:=j) (b:=0) (m:=k)
        (fun i _ => by simpa using hr i)
    rw [← pathCost_add F z (Nat.zero_le j) (by omega),h₁,h₂]

theorem Route.split_pins (hx : Route S l r x j) (ha : ∀ a ∈ A, a < b)
    (hp : viaSites (insert b A) x j) (F : ℝ → ℝ → ℝ) :
    ∃ v ∈ routeCosts S l b (viaSites A) F,
      ∃ w ∈ routeCosts S b r (fun _ _ => True) F, pathCost F x 0 j = v+w := by
  obtain ⟨i,hi,hb⟩ := hp b (mem_insert_self _ _)
  let z := fun t => x (i+t)
  have he : pathCost F z 0 (j-i) = pathCost F x i j := by
    simpa only [Nat.zero_add,Nat.add_sub_of_le hi] using
      pathCost_shift F (x:=z) (y:=x) (a:=0) (b:=i) (m:=j-i)
        (fun t _ => by simp [z])
  refine ⟨pathCost F x 0 i,?_,pathCost F x i j,?_,(pathCost_add F x (Nat.zero_le i) hi).symm⟩
  · refine mem_routeCosts.mpr ⟨x,i,⟨hx.left,hb,fun t ht => hx.mem t (ht.trans hi),
      fun t ht => hx.inc t (ht.trans_le hi)⟩,?_,rfl⟩
    intro a h
    obtain ⟨t,ht,he⟩ := hp a (mem_insert_of_mem h)
    refine ⟨t,le_of_not_gt fun hit => ?_,he⟩
    have hlt := hx.mono hi ht hit
    rw [hb,he] at hlt
    exact (ha a h).not_ge hlt.le
  · refine mem_routeCosts.mpr ⟨z,j-i,⟨hb,by simp [z,Nat.add_sub_of_le hi,hx.right],
      fun t ht => hx.mem _ (show i+t ≤ j by omega),?_⟩,trivial,he⟩
    intro t ht
    exact hx.inc (i+t) (by omega)

end OracleCount.GridCone
