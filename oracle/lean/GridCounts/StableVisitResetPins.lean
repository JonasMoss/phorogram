module
public import GridCounts.StablePinSplit
public import GridCounts.StableVisitSignedTurns
import Mathlib.Tactic

/-! # One optimizing route through all reset endpoints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Prescribe both endpoints of every selected interval. A single route
then witnesses their optimal costs, allowing one global triple bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}

/-- The zero-cost problem supplies a splice without requiring the
original route to be optimal. Evaluate it at the actual edge cost. -/
theorem Route.visit_replace (hx : Route S l r x j) (hab : a ≤ b) (hb : b ≤ j)
    (hy : Route S (x a) (x b) y m) (F : ℝ → ℝ → ℝ) :
    ∃ z, Route S l r z (a+m+(j-b)) ∧
      (∀ i ≤ a, z i = x i) ∧ (∀ i ≤ j-b, z (a+m+i) = x (b+i)) ∧
      pathCost F z 0 (a+m+(j-b)) = pathCost F x 0 a + pathCost F y 0 m + pathCost F x b j := by
  have hz : BestPath S (fun _ _ => 0) x j :=
    ⟨hx.mem,hx.inc,fun _ _ _ _ _ _ => by simp [pathCost]⟩
  obtain ⟨z,h₁,h₂,h₃,h₄,hl,hm,hr,_⟩ := hz.splice_path hab hb y m hy.left hy.right hy.mem hy.inc
  refine ⟨z,⟨h₁.trans hx.left,h₂.trans hx.right,h₃,h₄⟩,hl,hr,?_⟩
  have hL : pathCost F z 0 a = pathCost F x 0 a := by
    simpa using pathCost_shift F (x:=z) (y:=x) (a:=0) (b:=0) (m:=a)
      (fun i hi => by simpa using hl i hi)
  have hM : pathCost F z a (a+m) = pathCost F y 0 m := by
    simpa using pathCost_shift F (x:=z) (y:=y) (a:=a) (b:=0) (m:=m)
      (fun i hi => by simpa using hm i hi)
  have hR : pathCost F z (a+m) (a+m+(j-b)) = pathCost F x b j := by
    simpa only [Nat.add_sub_of_le hb] using pathCost_shift F (x:=z) (y:=x) hr
  rw [← pathCost_add F z (Nat.zero_le (a+m)) (by omega),
    ← pathCost_add F z (Nat.zero_le a) (by omega),hL,hM,hR]

/-- Minimize through a finite set of prescribed knots. Every segment
between consecutive prescribed knots is unrestricted in its interior. -/
theorem Route.visit_reset_pins (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hp : viaSites N x j) (F : ℝ → ℝ → ℝ) :
    ∃ y m, Route S l r y m ∧ viaSites N y m ∧ pathCost F y 0 m ≤ pathCost F x 0 j ∧
      ∀ c d : ℕ, c ≤ d → d ≤ m → (∀ z ∈ N, z ≤ y c ∨ y d ≤ z) →
        BestPath S F (fun i => y (c+i)) (d-c) := by
  have hv := hx.minimum hp hs F
  obtain ⟨y,m,hy,hp',he⟩ := mem_routeCosts.mp hv.1
  refine ⟨y,m,hy,hp',he.trans_le (hv.2 (mem_routeCosts.mpr ⟨x,j,hx,hp,rfl⟩)),?_⟩
  intro c d hcd hd hc
  refine ⟨fun i _ => hy.mem _ (by omega),fun i _ => hy.inc _ (by omega),?_⟩
  intro w n h₀ h₁ hm hi
  have hw : Route S (y c) (y d) w n := ⟨h₀,by simpa [Nat.add_sub_of_le hcd] using h₁,hm,hi⟩
  obtain ⟨z,hz,hl,hr,hcost⟩ := hy.visit_replace hcd hd hw F
  have hpz : viaSites N z (c+n+(m-d)) := by
    intro p h
    obtain ⟨i,hi,hp⟩ := hp' p h
    rcases hc p h with h|h
    · have hic := (hy.mono.le_iff_le hi (hcd.trans hd)).mp (hp.trans_le h)
      exact ⟨i,by omega,(hl i hic).trans hp⟩
    have hdi := (hy.mono.le_iff_le hd hi).mp (h.trans_eq hp.symm)
    exact ⟨c+n+(i-d),by omega,(hr (i-d) (by omega)).trans (by rw [Nat.add_sub_of_le hdi,hp])⟩
  have hle := he.trans_le (hv.2 (mem_routeCosts.mpr ⟨z,_,hz,hpz,rfl⟩))
  have heq := pathCost_shift F (x:=fun i => y (c+i)) (y:=y) (a:=0) (b:=c) (m:=d-c)
    (fun i _ => by simp)
  rw [zero_add,Nat.add_sub_of_le hcd] at heq
  rw [heq]
  linarith only [hle,hcost,pathCost_add F y (Nat.zero_le c) hcd,pathCost_add F y (Nat.zero_le d) hd]

end OracleCount.GridCone
