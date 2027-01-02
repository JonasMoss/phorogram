module
public import GridCounts.StableVisitOppositeMenu
public import GridCounts.StableVisitLengthUnion
import Mathlib.Tactic

/-! # A contact test in the translated rival strip

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The predictor uses the complete exterior lists, with the same label
for every tested bin. Keep the exponential estimate for fixed lengths.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u t A B K D M ε ρ : ℝ} {k l r j n : ℕ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {P : Finset ℕ} {a : VisitFlag k l r} {T : Set ℝ}


def visitOppositeTest (hu : 0 < u) (t A B ρ K D : ℝ) (n k : ℕ) [NeZero k]
    (l r : ℕ) : VisitExteriorTest :=
  fun _ x P p =>
    (∀ i ∈ P, x (i+2)-x (i+1) ≤ B/t^2) ∧
    ∃ a : VisitFlag k l r, visitOrigin p ∈
      visitExteriorEligible t u K (exp (3*ρ*t)) (visitExteriorDomain x P) a ∧
      visitOrigin p ∈ visitExteriorMany hu x (A/t^4) n (visitOpposite u D x a) P

variable [NeZero k]

theorem visitOppositeTest.congr {hu : 0 < u} {p : Path × Path}
    (h : ∀ i ≤ j, x i = y i) (hp : P ⊆ range (j-1))
    (ht : visitOppositeTest hu t A B ρ K D n k l r j x P p) :
    visitOppositeTest hu t A B ρ K D n k l r j y P p := by
  have he (i) (hi : i ∈ P) : x (i+1) = y (i+1) ∧ x (i+2) = y (i+2) := by
    have := mem_range.mp (hp hi)
    exact ⟨h _ (by omega),h _ (by omega)⟩
  have hd : visitExteriorDomain x P = visitExteriorDomain y P := by
    ext z
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
    rw [(he i hi).1,(he i hi).2]
  obtain ⟨hw,a,ha,hf⟩ := ht
  refine ⟨fun i hi => ?_,a,hd ▸ ha,?_⟩
  · rw [← (he i hi).1,← (he i hi).2]
    exact hw i hi
  intro i hi
  have h' := hf i hi
  unfold visitOpposite at h' ⊢
  rw [(he i hi).1,(he i hi).2] at h'
  exact h'

theorem stable_visit_opposite_event {K₀ : ℝ}
    (hK : 0 < K₀) (hε : 0 < ε) (hρ : 0 ≤ ρ) (hA : 0 < A) (hB : 0 < B) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, ∀ [NeZero k],
      let t := (1/u)^((1:ℝ)/5)
      ∀ K D : ℝ, ∀ l r : ℕ, lineLaw.real
        (visitExteriorEvent k u t K₀ ε (visitOppositeTest hu t A B ρ K D n k l r)) ≤
          exp (-((1/2)*t)) := by
  obtain ⟨n,hn,h⟩ := stable_visit_exterior hK hε (by positivity : 0 ≤ 3*ρ) hA hB
  refine ⟨n,hn,?_⟩
  filter_upwards [h] with u h hu k hk t K D l r
  refine h hu k (NeZero.pos _) _ (fun j x y he P hp p => visitOppositeTest.congr he hp) ?_
  intro j x hx₀ hx P hp _
  have hs : StrictMonoOn x (Set.Iic j) :=
    strictMonoOn_of_lt_add_one Set.ordConnected_Iic fun i _ _ hi => hx i hi
  exact ⟨VisitFlag k l r,inferInstance,_,_,visit_opposite_menu (k:=k) t u K D
    (exp_pos _).le hs hx₀ hp l r,fun _ h => h⟩

end OracleCount.GridCone
