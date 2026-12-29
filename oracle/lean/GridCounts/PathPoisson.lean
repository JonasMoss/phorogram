module
public import GridCounts.LocalTV
import Mathlib.Tactic

/-! # The Poisson marginal dominates a scaled sample record

For oracle/notes/ratio-one-general.md, §4, Gaussian approximation.
Put the fixed-sample domination from Lemma 4 in measure form so
that the missing mass can be filled jointly with the Gaussian path.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem path_poisson_dom {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) {A : Set ℝ} (ha : MeasurableSet A) :
    ENNReal.ofReal (1-P.real A) • (iidLaw P n).map (fun X => localRecord A (draw n X)) ≤
      (poissonSample P n).map (localRecord A) := by
  apply Measure.le_iff.mpr
  intro E he
  have hm : Measurable (fun X => localRecord A (draw n X)) :=
    (measurable_localRecord ha).comp (measurable_draw n)
  rw [smul_apply,smul_eq_mul,Measure.map_apply hm he,
    Measure.map_apply (measurable_localRecord ha) he,
    ← ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr measureReal_le_one)]
  exact local_domination hn ha he

end OracleCount.GridCone
