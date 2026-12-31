module
public import GridCounts.StableVisitExteriorProduct
public import GridCounts.StableVisitImageSum
import Mathlib.Tactic

/-! # A finite choice of exterior predictions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
First pay for the number of labels on the exterior. The turn test
has to be paid only once.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {t u a A B H : ℝ} {x D : ℕ → ℝ} {j n i l : ℕ} {P : Finset ℕ}
    {W V : ℝ → ℝ} {E : Set (ℝ → ℝ)}


/-- Tests for a fixed route and marked set. The size bound counts
eligible labels at each trace, even when the total list is much larger. -/
structure VisitExteriorMenu {ι : Type} [Fintype ι] (x : ℕ → ℝ) (P : Finset ℕ)
    (M : ℝ) (E : ι → Set (ℝ → ℝ)) (f : ι → ℕ → (ℝ → ℝ) → ℝ → ℝ) : Prop where
  measurable : ∀ l, MeasurableSet (E l)
  fixed : ∀ l, ∀ ⦃W V⦄, Set.EqOn W V (visitExteriorDomain x P) → W ∈ E l → V ∈ E l
  size : ∀ W, ((univ.filter fun l => W ∈ E l).card:ℝ) ≤ M
  predict : ∀ l, ∀ i ∈ P, Measurable (f l i)
  exterior : ∀ l, ∀ ⦃W V⦄, Set.EqOn W V (visitExteriorDomain x P) →
    W ∈ E l → ∀ i ∈ P, f l i W = f l i V

theorem VisitExteriorMenu.bound {ι : Type} [Fintype ι] {E : ι → Set (ℝ → ℝ)}
    {f : ι → ℕ → (ℝ → ℝ) → ℝ → ℝ} {M : ℝ} (hm : VisitExteriorMenu x P M E f)
    (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1) (hA : 0 < A) (hB : 0 < B)
    (ha : 0 < a) (hM : 0 ≤ M) (hn : 0 < n) (hc : 8*A*√B ≤ n*a)
    (hx : ∀ i < j, x i < x (i+1)) (hx₀ : x 0 = 0) (hj : 0 < j)
    (hp : P ⊆ range (j-1)) (hw : ∀ i ∈ P, x (i+2) - x (i+1) ≤ B/t^2)
    (hd : ∀ i < j-1, 0 ≤ D i) :
    lineLaw.real {p | (∃ l, visitOrigin p ∈ E l ∧
        visitOrigin p ∈ visitExteriorMany hu x (A/t^4) n (f l) P) ∧
        linePath p ∈ visitTurns x D j} ≤
      (∏ i ∈ range (j-1), 2*D i*√(x (i+2)-x (i+1))) * (a^P.card*M) := by
  have hs : StrictMonoOn x (Set.Iic j) :=
    strictMonoOn_of_lt_add_one Set.ordConnected_Iic fun i _ _ hi => hx i hi
  let U l := E l ∩ visitTurns x D j
  let V l := {p | visitOrigin p ∈ U l}
  let S l := {p | visitOrigin p ∈ U l ∧
    visitOrigin p ∈ visitExteriorMany hu x (A/t^4) n (f l) P}
  have hU (l) : MeasurableSet (U l) := (hm.measurable l).inter (measurableSet_visitTurns _ _ _)
  have htst (l) : lineLaw.real (S l) ≤ a^P.card * lineLaw.real (V l) := by
    rw [mul_comm]
    exact visit_exterior_product ht hu hut hA hB ha hn hc hs hx₀ hp hw (hU l)
      (fun _ _ h h' => ⟨hm.fixed l h h'.1,(visitTurns.congr hs hx₀ hp h).mp h'.2⟩)
      (hm.predict l) (fun _ _ h h' => hm.exterior l h h'.1) Subset.rfl
  have hm' (p) : ((univ.filter fun l => p ∈ V l).card:ℝ) ≤ M :=
    by
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hm.size (visitOrigin p))
      intro l hl
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2.1⟩
  have hv : lineLaw.real (⋃ l, V l) ≤ ∏ i ∈ range (j-1), 2*D i*√(x (i+2)-x (i+1)) := by
    refine le_trans (measureReal_mono ?_) (stable_slope hj hx hd)
    intro p h
    obtain ⟨l,h⟩ := Set.mem_iUnion.mp h
    exact (visitTurns.origin p).mp h.2
  rw [mul_comm _ (a^P.card*M)]
  refine le_trans (measureReal_mono ?_) ((visit_menu_sum lineLaw
    (by positivity) htst (fun l => (hU l).preimage measurable_visitOrigin) (fun p => by
        convert hm' p using 1
        congr 3)).trans
    (mul_le_mul_of_nonneg_left hv (by positivity)))
  rintro p ⟨⟨l,h,h'⟩,h''⟩
  exact Set.mem_iUnion.mpr ⟨l,⟨h,(visitTurns.origin p).mpr h''⟩,h'⟩

end OracleCount.GridCone
