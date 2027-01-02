module
public import Penalised.Marks
import Mathlib.Tactic

/-! Independence of events determined by complete Brownian blocks.
Separate the last block from all earlier ones by the deterministic-time
Markov property. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

abbrev Block := C(Icc (0:ℝ) 12, ℝ)

def block (i : ℕ) (W : Path) : Block :=
  ⟨fun t => shift (12*i) W t, by fun_prop⟩

theorem block_measurable (i : ℕ) : Measurable (block i) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval t.val).comp (stationary_shift (12*i)).measurable

private def future (a : ℝ≥0) (W : Path) (t : ℝ≥0) := W (a+t : ℝ≥0) - W a
private def past (a : ℝ≥0) (W : Path) (t : Iic a) := W t.val

private theorem block_future (i : ℕ) :
    Measurable[MeasurableSpace.comap (future (↑(12*i:ℕ))) inferInstance] (block i) := by
  have hm : Measurable[MeasurableSpace.comap (future (↑(12*i:ℕ))) inferInstance]
      (future (↑(12*i:ℕ))) := measurable_iff_comap_le.mpr le_rfl
  let : MeasurableSpace Path := MeasurableSpace.comap (future (↑(12*i:ℕ))) inferInstance
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  have he : (fun W => block i W t) = fun W => future (↑(12*i:ℕ)) W ⟨t,t.2.1⟩ := by
    ext W
    simp only [block,shift,future,ContinuousMap.coe_mk,max_eq_left t.2.1,NNReal.coe_natCast]
    rw [add_comm t.val]
    rfl
  rw [he]
  exact (measurable_pi_apply _).comp hm

private theorem block_past {i j : ℕ} (h : j < i) :
    Measurable[MeasurableSpace.comap (past (↑(12*i:ℕ))) inferInstance] (block j) := by
  have hm : Measurable[MeasurableSpace.comap (past (↑(12*i:ℕ))) inferInstance]
      (past (↑(12*i:ℕ))) := measurable_iff_comap_le.mpr le_rfl
  let : MeasurableSpace Path := MeasurableSpace.comap (past (↑(12*i:ℕ))) inferInstance
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  let b : Iic (↑(12*i:ℕ) : ℝ≥0) := ⟨↑(12*j:ℕ), by
    apply Nat.cast_le.mpr
    omega⟩
  have ht : (↑(12*j:ℕ) : ℝ) + t.val ≤ ↑(12*i:ℕ) := by
    have h' : (↑(12*j+12:ℕ) : ℝ) ≤ ↑(12*i:ℕ) := Nat.cast_le.mpr (by omega)
    push_cast at h' ⊢
    linarith [t.2.2]
  let c : Iic (↑(12*i:ℕ) : ℝ≥0) := ⟨⟨↑(12*j:ℕ)+t.val, add_nonneg (by positivity) t.2.1⟩,
    by change (↑(12*j:ℕ) : ℝ) + t.val ≤ ((↑(12*i:ℕ):ℝ≥0):ℝ); simpa using ht⟩
  have he : (fun W => block j W t) =
      fun W => past (↑(12*i:ℕ)) W c - past (↑(12*i:ℕ)) W b := by
    ext W
    simp [block,shift,past,b,c,max_eq_left t.2.1,add_comm]
    rfl
  rw [he]
  exact ((measurable_pi_apply c).comp hm).sub ((measurable_pi_apply b).comp hm)

theorem block_independent {E : Set Block} (hE : MeasurableSet E) :
    iIndepSet (fun i => block i ⁻¹' E) wiener := by
  refine (iIndepSet_iff_meas_biInter (fun i => (block_measurable i) hE)).mpr ?_
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s h ih =>
    have hi : i ∉ s := fun h' => (h i h').false
    rw [Finset.set_biInter_insert,Finset.prod_insert hi,← ih]
    have hind : IndepFun (future (↑(12*i:ℕ))) (past (↑(12*i:ℕ))) wiener :=
      wiener_brownian.toIsPreBrownianReal.indepFun_shift _
    refine (Indep_iff _ _ _).mp ((IndepFun_iff_Indep _ _ _).mp hind) _ _
      (block_future i hE) ?_
    exact MeasurableSet.biInter s.countable_toSet (fun j hj => block_past (h j hj) hE)

theorem block_mass (i : ℕ) {E : Set Block} (hE : MeasurableSet E) :
    wiener.real (block i ⁻¹' E) = wiener.real (block 0 ⁻¹' E) := by
  have he : block i = block 0 ∘ shift (12*i) := by
    funext W
    ext t
    simp [block,shift,max_eq_left t.property.1]
  rw [he, Set.preimage_comp, Measure.real, Measure.real,
    (stationary_shift (12*i)).measure_preimage ((block_measurable 0 hE).nullMeasurableSet)]

end OracleCount.Penalised.Local
