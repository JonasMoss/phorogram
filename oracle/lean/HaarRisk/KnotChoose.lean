module

public import HaarRisk.KnotMany

/-! Measurable choice on finite menus for (7) in oracle/notes/knot-stein.md. -/
noncomputable section
@[expose] public section
namespace OracleCount.Knot.Many
open MeasureTheory Finset

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℝ} {k : ℕ}

omit [MeasurableSpace Ω] in
theorem by_choice {I : Type} [Fintype I] (pick : Ω → I)
    (f : I → Ω → ℝ) (ω : Ω) :
    (∑ i, ({w | pick w = i} : Set Ω).indicator (f i) ω) = f (pick ω) ω := by
  classical
  rw [sum_eq_single (pick ω)]
  · exact Set.indicator_of_mem rfl _
  · intro j _ hj
    exact Set.indicator_of_notMem (Ne.symm hj) _
  simp

omit [IsProbabilityMeasure P] in
theorem int_choice {I : Type} [Fintype I] (pick : Ω → I)
    (h : ∀ i, MeasurableSet {ω | pick ω = i}) (f : I → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) P) : Integrable (fun ω => f (pick ω) ω) P :=
  (integrable_finsetSum univ fun i _ => (hf i).indicator (h i)).congr
    (ae_of_all _ (by_choice pick f))

theorem Tree.risk_int (A : Tree P L) (hr : Integrable (fun ω => A.root ω ^ 2) P)
    {S : Finset A.ι} (hS : S ∈ A.M.sets) : Integrable (fun ω => A.risk ω S) P := by
  simp only [Tree.risk, SplitTree.line_loss A.valid (A.allows _ hS)]
  exact (((integrable_const _).add hr).add (integrable_finsetSum S fun i _ =>
    (A.marginal.integrable_comp_of_integrable (coordinate_int i)).sub
      (integrable_const _))).div_const L

abbrev Choice (trees : Fin k → Tree P L) :=
  (j : Fin k) × {S : Finset (trees j).ι // S ∈ (trees j).M.sets}

/-- Produces every input to (7) from a single measurable rule for choosing
a tree and a pruning. No integrability assumptions on selected losses. -/
def choose (d : ℝ) (trees : Fin k → Tree P L)
    (hr : ∀ j, Integrable (fun ω => (trees j).root ω ^ 2) P) (pick : Ω → Choice trees)
    (hm : ∀ i, MeasurableSet {ω | pick ω = i}) : Selection P L d where
  size := k
  trees := trees
  W ω := (trees (pick ω).1).widthCost d (pick ω).2.val
  R ω := (trees (pick ω).1).risk ω (pick ω).2.val
  e ω := (trees (pick ω).1).deficit ω (pick ω).2.val
  hw := int_choice pick hm (fun i _ => (trees i.1).widthCost d i.2.val) fun _ => integrable_const _
  hx := int_choice pick hm (fun i ω => (trees i.1).risk ω i.2.val) fun i =>
    (trees i.1).risk_int (hr i.1) i.2.property
  hm := by
    let f (i : Choice trees) (ω : Ω) := (trees i.1).deficit ω i.2.val
    have hf (i : Choice trees) : Measurable (f i) :=
      (((trees i.1).M.continuous_high.sub ((trees i.1).M.continuous_score i.2.val)).div_const L
        ).measurable.comp (trees i.1).marginal.measurable
    have h := Finset.measurable_fun_sum univ fun i _ => (hf i).indicator (hm i)
    simpa only [by_choice pick f] using h
  chosen ω := ⟨(pick ω).1, (pick ω).2.val, (pick ω).2.property, rfl, rfl, rfl⟩

end OracleCount.Knot.Many
