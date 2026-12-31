module
public import GridCounts.TieMinimum
import Mathlib.Tactic

/-! # Cutting and joining a route at its two short edges

For oracle/notes/ratio-one-general.md, §5, Step 3a(c).
The pieces outside the two edges can have zero length when a
neighbour is the window endpoint.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r a b p d : ℝ} {x y : ℕ → ℝ} {j k : ℕ}
  {F G : ℝ → ℝ → ℝ}

theorem Route.join_short (hx : Route S l a x j) (hy : Route S b r y k)
    (hp : p ∈ S) (ha : a < p) (hb : p < b) (hd : p-a ≤ d) (he : b-p ≤ d)
    (F : ℝ → ℝ → ℝ) :
    (pathCost F x 0 j + F a p) + (F p b + pathCost F y 0 k) ∈
      routeCosts S l r (through p d) F := by
  let z (i : ℕ) := if i ≤ j then x i else if i = j+1 then p else y (i-(j+2))
  have left (i) (hi : i ≤ j) : z i = x i := by simp [z,hi]
  have mid : z (j+1) = p := by simp [z]
  have right (i : ℕ) : z (j+2+i) = y i := by
    simp [z,show ¬ j+2+i ≤ j by omega,show j+2+i ≠ j+1 by omega]
  have hl : z j = a := (left j le_rfl).trans hx.right
  have hr : z (j+2) = b := (right 0).trans hy.left
  refine mem_routeCosts.mpr ⟨z,j+2+k,⟨(left 0 (by omega)).trans hx.left,
    (right k).trans hy.right,?_,?_⟩,⟨j,by omega,mid,by rwa [hl],by rwa [hr]⟩,?_⟩
  · intro i hi
    rcases lt_trichotomy i (j+1) with h|h|h
    · rw [left i (by omega)]
      exact hx.mem _ (by omega)
    · rwa [h,mid]
    · rw [show i = j+2+(i-(j+2)) by omega,right]
      exact hy.mem _ (by omega)
  · intro i hi
    by_cases h : i < j
    · rw [left i h.le,left _ h]
      exact hx.inc _ h
    by_cases h' : i = j
    · rwa [h',hl,mid]
    by_cases h'' : i = j+1
    · rwa [h'',mid,hr]
    rw [show i = j+2+(i-(j+2)) by omega,add_assoc (j+2),right,right]
    exact hy.inc _ (by omega)
  have h₁ : pathCost F z 0 j = pathCost F x 0 j := by
    simpa using pathCost_shift F (x := z) (y := x) (a := 0) (b := 0) (m := j)
      (fun i hi => by simpa using left i hi)
  have h₂ : pathCost F z (j+2) (j+2+k) = pathCost F y 0 k := by
    simpa using pathCost_shift F (x := z) (y := y) (a := j+2) (b := 0) (m := k)
      (fun i _ => by simpa using right i)
  rw [← pathCost_add F z (Nat.zero_le (j+2)) (by omega),h₂,
    ← pathCost_add F z (Nat.zero_le (j+1)) (Nat.le_succ (j+1)),pathCost_single,
    ← pathCost_add F z (Nat.zero_le j) (Nat.le_succ j),pathCost_single,h₁,hl,mid,hr,add_assoc _ (F p b)]

theorem Route.split_short (hx : Route S l r x j) (hp : ShortAt x j p d)
    (F : ℝ → ℝ → ℝ) :
    ∃ a b u v i k, Route S l a u i ∧ Route S b r v k ∧
      a < p ∧ p < b ∧ p-a ≤ d ∧ b-p ≤ d ∧
      (pathCost F u 0 i + F a p) + (F p b + pathCost F v 0 k) = pathCost F x 0 j := by
  obtain ⟨i,hi,rfl,ha,hb⟩ := hp
  let v := fun m => x (i+2+m)
  refine ⟨x i,x (i+2),x,v,i,j-(i+2),⟨hx.left,rfl,fun t ht => hx.mem _ (by omega),
    fun t ht => hx.inc _ (by omega)⟩,⟨rfl,?_,fun t ht => hx.mem _ (by omega),?_⟩,
    hx.inc _ (by omega),hx.inc _ hi,ha,hb,?_⟩
  · simp only [v,Nat.add_sub_of_le hi,hx.right]
  · intro t ht
    simp only [v,← Nat.add_assoc]
    exact hx.inc _ (by omega)
  have h : pathCost F v 0 (j-(i+2)) = pathCost F x (i+2) j := by
    simpa only [Nat.zero_add,Nat.add_sub_of_le hi] using
      pathCost_shift F (x := v) (y := x) (a := 0) (b := i+2) (m := j-(i+2))
        (fun t _ => by simp [v])
  rw [h,← pathCost_single F x i,← pathCost_single F x (i+1),
    pathCost_add _ _ (Nat.zero_le i) (by omega),pathCost_add _ _ (by omega) hi,
    pathCost_add _ _ (Nat.zero_le (i+1)) (by omega)]

/-- The unconstrained optimum includes a zero-edge path when l = r. -/
def segmentValue (S : Set ℝ) (l r : ℝ) (F : ℝ → ℝ → ℝ) :=
  sInf (routeCosts S l r (fun _ _ => True) F)

theorem segment_min (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S)
    (hlr : l ≤ r) (F : ℝ → ℝ → ℝ) :
    IsLeast (routeCosts S l r (fun _ _ => True) F) (segmentValue S l r F) := by
  rcases hlr.eq_or_lt with rfl|hlt
  · have h : Route S l l (fun _ => l) 0 := ⟨rfl,rfl,fun _ _ => hl,by simp⟩
    exact h.minimum (P := fun _ _ => True) trivial hs F
  obtain ⟨x,j,h₁,h₂,h⟩ := finite_best_path F hl hr hlt hs
  exact (h.route h₁ h₂).minimum (P := fun _ _ => True) trivial hs F

theorem Route.cost_eq (hx : Route S l r x j)
    (he : ∀ a ∈ S ∩ Icc l r, ∀ b ∈ S ∩ Icc l r, a < b → F a b = G a b) :
    pathCost F x 0 j = pathCost G x 0 j := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (Finset.mem_Ico.mp hi).2
  exact he _ (hx.site h.le) _ (hx.site h) (hx.inc _ h)

end OracleCount.GridCone
