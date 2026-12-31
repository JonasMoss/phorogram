module
public import Penalised.FastShapeReplace
public import Penalised.FastEstimator
import Mathlib.Tactic

/-! Replacing the bins of a fit to the left of a cut by other bins, and the
measurability of such a change. -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory Penalised
open Penalised.Extreme.Fast (criterion)
open Penalised.Extreme.Fast.ShapeReplace
open scoped Classical

variable {n : ℕ} {D E : Bins} {w r a : ℝ} {e : ℝ × ℝ}

/-- The bin that contains r. -/
def binAt (D : Bins) (r : ℝ) : ℝ × ℝ :=
  if h : ∃ e ∈ D, r ∈ Ico e.1 e.2 then h.choose else (0,1)

theorem binAt_spec (hD : FreePartition D) (hr : r ∈ Ico (0:ℝ) 1) :
    binAt D r ∈ D ∧ r ∈ Ico (binAt D r).1 (binAt D r).2 := by
  have h := hD.covers r hr
  rw [binAt,dite_eq_left h]
  exact h.choose_spec

theorem knots (hD : FreePartition D) (he : e ∈ D) : IsKnot D e.1 ∧ IsKnot D e.2 := by
  have h2 := (hD.proper e he).2.1
  constructor <;> intro d hd h
  · rcases hD.sep d hd e he with rfl|h'|h'
    · exact (h.false).elim
    · exact h'
    · linarith
  · rcases hD.sep d hd e he with rfl|h'|h'
    · exact le_rfl
    · linarith
    · linarith

theorem knot_zero (hD : FreePartition D) : IsKnot D 0 := fun e he h =>
  absurd h (hD.proper e he).1.not_gt

/-- The bins of D before a are replaced by E. -/
def swap (D : Bins) (a : ℝ) (E : Bins) : Bins := (D \ insideBins D 0 a) ∪ E

theorem swap_valid (hD : Valid w D) (ha : a ≤ 1) (h0 : 0 ≤ a) (hk : IsKnot D a) (hE : Feasible w 0 a E) :
    Valid w (swap D a E) :=
  replace_valid hD (Finset.filter_subset _ _) (inside hD le_rfl ha (knot_zero hD.1) hk).1 hE

theorem swap_criterion (hD : Valid w D) (ha : a ≤ 1) (hk : IsKnot D a) (hE : Feasible w 0 a E)
    (α p : ℝ) (X : Fin n → ℝ) :
    criterion α p X (swap D a E)-criterion α p X D =
      criterion α p X E-criterion α p X (insideBins D 0 a) :=
  criterion_change hD (Finset.filter_subset _ _) (inside hD le_rfl ha (knot_zero hD.1) hk).1 hE.1 _ _ _

/-- A fit with countably many values stays one after a change that is tested on the sample. -/
theorem coded_select {fit : (Fin n → ℝ) → Bins} (hc : Coded fit)
    (T : (Fin n → ℝ) → Bins → Prop) (hT : ∀ B, MeasurableSet {X | T X B}) (M : Bins → Bins) :
    Coded fun X => if T X (fit X) then M (fit X) else fit X := by
  obtain ⟨grid,i,hi,h⟩ := hc
  have hs : MeasurableSet {X | T X (grid (i X))} := by
    have e : {X | T X (grid (i X))} = ⋃ k, (i ⁻¹' {k}) ∩ {X | T X (grid k)} := by
      ext X; simp
    rw [e]
    exact MeasurableSet.iUnion fun k => (hi (measurableSet_singleton k)).inter (hT _)
  refine ⟨fun k => if k%2=0 then M (grid (k/2)) else grid (k/2),
    fun X => if T X (grid (i X)) then 2*i X else 2*i X+1,
    Measurable.ite hs (measurable_const.mul hi) ((measurable_const.mul hi).add_const _),fun X => ?_⟩
  beta_reduce
  rw [h]
  by_cases hX : T X (grid (i X))
  · simp [hX]
  · simp only [hX,ite_false]
    rw [ite_eq_right (by omega),show (2*i X+1)/2 = i X by omega]

theorem criterion_near {δ δ' α p : ℝ} {X : Fin n → ℝ} (hD : NearMax w δ (criterion α p X) D)
    (hE : Valid w E) (h : criterion α p X D-δ' ≤ criterion α p X E) :
    NearMax w (δ+δ') (criterion α p X) E :=
  ⟨hE,fun C hC => by linarith [hD.bound C hC]⟩

end OracleCount.NearZero
