module
public import Penalised.FastScanRamp
public import Penalised.FastRareTile
import Mathlib.Tactic

/-! Transfer the two shifted events back to a coupling with the observations.
Only the original marginal law of the exterior variables and the two
independent Wiener processes is required. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanTile
open MeasureTheory ProbabilityTheory Filter Topology Set Real Function
open ScanRamp OracleCount.Penalised.Local

variable {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def partialData (f : Ω → Ξ × Path × Path) (w : Ω) := ((f w).1,(f w).2.1)
def penalty (b δ A : ℝ) := exp (-(2*|δ| * A+δ^2)/b)

variable {f : Ω → Ξ × Path × Path}

omit [IsFiniteMeasure μ] in
theorem partial_law
    (hf : MeasurePreserving f μ (ν.prod (wiener.prod wiener))) :
    MeasurePreserving (partialData f) μ (ν.prod wiener) :=
  ((MeasurePreserving.id ν).prod measurePreserving_fst).comp hf

/-- Plateaux can vary across cells. The margin lengths and heights are
common, giving the same multiplicative cost in every comparison. -/
structure Moves (b δ A : ℝ) (E F : Set (Ξ × Path)) : Prop where
  translate : ∃ o p : ℝ, 0 ≤ o ∧ o+b ≤ p ∧
    (∀ w ∈ E, (w.1,bump o p b δ w.2) ∈ F) ∧
    (∀ w ∈ E, |w.2 (o+b)-w.2 o| ≤ A ∧ |w.2 (p+b)-w.2 p| ≤ A)

variable {b δ A p : ℝ}

omit [IsFiniteMeasure μ] in
theorem lifted_shift (hf : MeasurePreserving f μ (ν.prod (wiener.prod wiener)))
    (hb : 0 < b) {E F : Set (Ξ × Path)} (he : NullMeasurableSet E (ν.prod wiener))
    (hs : NullMeasurableSet F (ν.prod wiener)) (h : Moves b δ A E F) :
    penalty b δ A * μ.real (partialData f ⁻¹' E) ≤ μ.real (partialData f ⁻¹' F) := by
  rw [(partial_law hf).measureReal_preimage he,(partial_law hf).measureReal_preimage hs]
  obtain ⟨o,p,ho,hop,hsub,hA⟩ := h.translate
  exact translate_product ho hb hop he hsub hA

variable [Fintype ι] {E Y : ι → Set (Ξ × Path)} {X : ι → Set (Ξ × Path × Path)}
  {M N F G : Set Ω}

theorem upper (hf : MeasurePreserving f μ (ν.prod (wiener.prod wiener)))
    (hb : 0 < b) (hp : 0 ≤ p)
    (he : ∀ i, NullMeasurableSet (E i) (ν.prod wiener))
    (hx : ∀ i, NullMeasurableSet (X i) (ν.prod (wiener.prod wiener)))
    (hy : ∀ i, NullMeasurableSet (Y i) (ν.prod wiener))
    (scan : ∀ i, (ν.prod (wiener.prod wiener)).real (X i) ≤ p * (ν.prod wiener).real (E i))
    (move : ∀ i, Moves b δ A (E i) (Y i))
    (disj : Pairwise (Disjoint on Y))
    (cover : M ⊆ (⋃ i, f ⁻¹' X i) ∪ F)
    (force : (⋃ i, partialData f ⁻¹' Y i) ⊆ N ∪ G) :
    μ.real M ≤ p * ((μ.real N + μ.real G) / penalty b δ A) + μ.real F := by
  choose D hs hm hd using fun i => (hy i).exists_measurable_subset_ae_eq
  refine CurveAudit.tile_upper (Y := fun i => partialData f ⁻¹' D i) (E := fun i => partialData f ⁻¹' E i)
    (exp_pos _) hp cover ?_ ?_ (fun i j h => ((disj h).mono (hs i) (hs j)).preimage _)
    (fun i => (hm i).preimage (partial_law hf).measurable)
    (Subset.trans (iUnion_mono fun i => preimage_mono (hs i)) force)
  · intro i
    rw [hf.measureReal_preimage (hx i),(partial_law hf).measureReal_preimage (he i)]
    exact scan i
  intro i
  have ht := lifted_shift hf hb (he i) (hy i) (move i)
  rw [(partial_law hf).measureReal_preimage (hy i)] at ht
  rw [(partial_law hf).measureReal_preimage (hm i).nullMeasurableSet, measureReal_congr (hd i)]
  exact ht


theorem lower (hf : MeasurePreserving f μ (ν.prod (wiener.prod wiener)))
    (hb : 0 < b) (hp : 0 ≤ p)
    (he : ∀ i, NullMeasurableSet (E i) (ν.prod wiener))
    (hx : ∀ i, NullMeasurableSet (X i) (ν.prod (wiener.prod wiener)))
    (hy : ∀ i, NullMeasurableSet (Y i) (ν.prod wiener))
    (scan : ∀ i, p * (ν.prod wiener).real (E i) ≤ (ν.prod (wiener.prod wiener)).real (X i))
    (sub : ∀ i, ∀ q ∈ X i, (q.1,q.2.1) ∈ E i)
    (move : ∀ i, Moves b δ A (Y i) (E i))
    (disj : Pairwise (Disjoint on E))
    (cover : N ⊆ (⋃ i, partialData f ⁻¹' Y i) ∪ G)
    (force : (⋃ i, f ⁻¹' X i) ⊆ M ∪ F) :
    p * (penalty b δ A * (μ.real N - μ.real G)) - μ.real F ≤ μ.real M := by
  choose D hs hm hd using fun i => (hx i).exists_measurable_subset_ae_eq
  refine CurveAudit.tile_lower (X := fun i => f ⁻¹' D i) (E := fun i => partialData f ⁻¹' E i)
    (exp_pos _).le hp cover (fun i => lifted_shift hf hb (hy i) (he i) (move i)) ?_
    (fun i w hw => sub i (f w) (hs i hw)) (fun i j h => (disj h).preimage _)
    (fun i => (hm i).preimage hf.measurable)
    (Subset.trans (iUnion_mono fun i => preimage_mono (hs i)) force)
  intro i
  rw [hf.measureReal_preimage (hm i).nullMeasurableSet,measureReal_congr (hd i),
    (partial_law hf).measureReal_preimage (he i)]
  exact scan i

end OracleCount.Penalised.Extreme.Fast.ScanTile
