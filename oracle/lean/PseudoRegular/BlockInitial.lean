module

public import PseudoRegular.FiveChance
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- A block records the height at its left endpoint and the increment path. -/
def brownianBlock (h : IsBrownianReal W P) (a d : ℝ) (v : ℝ × Ω) : ℝ × Path :=
  (v.1 + windowMk h 0 a v.2 1, windowMk h a d v.2)

theorem brownianBlock_meas (h : IsBrownianReal W P) (a d : ℝ) :
    Measurable (brownianBlock h a d) :=
  (measurable_fst.add ((ContinuousMap.measurable_iff_eval.mp (windowMk_meas h 0 a) 1).comp
    measurable_snd)).prodMk ((windowMk_meas h a d).comp measurable_snd)

/-- Translation of the starting height removes its dependence on the past.
No independence argument is needed for this change of variables. -/
theorem brownianBlock_law (h : IsBrownianReal W P) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    MeasurePreserving (brownianBlock h a d) (volume.prod P)
      (volume.prod (P.map (windowMk h 0 d))) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have he : P.map (windowMk h 0 d) = P.map (windowMk h a d) := by
    rw [windowMk_law h le_rfl hd,windowMk_law h ha hd]
  refine ⟨brownianBlock_meas h a d, ?_⟩
  ext S hS
  rw [Measure.map_apply (brownianBlock_meas h a d) hS,
    Measure.prod_apply_symm (brownianBlock_meas h a d hS),he,Measure.prod_apply_symm hS,
    lintegral_map (measurable_measure_prodMk_right hS) (windowMk_meas h a d)]
  exact lintegral_congr fun ω => measure_preimage_add_right volume (windowMk h 0 a ω 1)
    ((fun x => (x,windowMk h a d ω)) ⁻¹' S)

theorem brownianBlock_ae (h : IsBrownianReal W P) (a d : ℝ) :
    ∀ᵐ v : ℝ × Ω ∂volume.prod P, ∀ u : I,
      (brownianBlock h a d v).1 + (brownianBlock h a d v).2 u =
        v.1 + W (a+d*u.val).toNNReal v.2 := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (windowMk_ae h 0 a),
    Measure.quasiMeasurePreserving_snd.ae (windowMk_ae h a d),
    Measure.quasiMeasurePreserving_snd.ae h.eval_zero_ae_eq_zero] with v hv hw h0 u
  simp only [brownianBlock, hv, hw, zero_add, show (1:I).val = (1:ℝ) from rfl,mul_one,
    Real.toNNReal_zero, h0]
  ring

open Classical in
/-- Marked block indices. -/
def fiveMarks (h : IsBrownianReal W P) (s : Bool) (n : ℕ) (v : ℝ × Ω) : Finset ℕ :=
  (Finset.range n).filter (fun i => brownianBlock h (28*i) 28 v ∈ fiveTest s)

theorem mem_fiveMarks {h : IsBrownianReal W P} {s : Bool} {n i : ℕ} {v : ℝ × Ω} :
    i ∈ fiveMarks h s n v ↔ i < n ∧ brownianBlock h (28*i) 28 v ∈ fiveTest s := by
  simp [fiveMarks]

theorem fiveMarks_sum (h : IsBrownianReal W P) (s : Bool) (n : ℕ) (v : ℝ × Ω) :
    ((fiveMarks h s n v).card : ℝ) = ∑ i ∈ Finset.range n,
      ((brownianBlock h (28*i) 28 ⁻¹' fiveTest s).indicator (1 : ℝ × Ω → ℝ)) v := by
  classical
  simp [fiveMarks,indicator,Finset.sum_boole]

private theorem fiveMarks_integrable_term (h : IsBrownianReal W P) (s : Bool) (i : ℕ) :
    Integrable ((brownianBlock h (28*i) 28 ⁻¹' fiveTest s).indicator (1 : ℝ × Ω → ℝ))
      (volume.prod P) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hm := brownianBlock_law h (show 0 ≤ 28*(i:ℝ) by positivity) (show (0:ℝ) < 28 by norm_num)
  rw [integrable_indicator_iff (hm.measurable (fiveTest_meas s))]
  refine integrableOn_const (C := (1:ℝ)) ?_
  rw [hm.measure_preimage (fiveTest_meas s).nullMeasurableSet]
  exact fiveTest_finite s

theorem fiveMarks_integrable (h : IsBrownianReal W P) (s : Bool) (n : ℕ) :
    Integrable (fun v => ((fiveMarks h s n v).card : ℝ)) (volume.prod P) := by
  simp_rw [fiveMarks_sum]
  exact integrable_finsetSum _ (fun i _ => fiveMarks_integrable_term h s i)

/-- Exact integrated number of successful blocks. -/
theorem fiveMarks_integral (h : IsBrownianReal W P) (s : Bool) (n : ℕ) :
    (∫ v, ((fiveMarks h s n v).card : ℝ) ∂volume.prod P) =
      n * (volume.prod (P.map (windowMk h 0 28))).real (fiveTest s) := by
  simp_rw [fiveMarks_sum]
  rw [integral_finsetSum _ (fun i _ => fiveMarks_integrable_term h s i)]
  have he (i : ℕ) : (∫ v, ((brownianBlock h (28*i) 28 ⁻¹' fiveTest s).indicator
      (1 : ℝ × Ω → ℝ)) v ∂volume.prod P) =
      (volume.prod (P.map (windowMk h 0 28))).real (fiveTest s) := by
    have hm := brownianBlock_law h (show 0 ≤ 28*(i:ℝ) by positivity)
      (show (0:ℝ) < 28 by norm_num)
    rw [integral_indicator_one (hm.measurable (fiveTest_meas s)),measureReal_def,
      hm.measure_preimage (fiveTest_meas s).nullMeasurableSet,measureReal_def]
  simp [he]

/-- The same marked blocks witness the deterministic pattern on any set
agreeing with the shifted zero set throughout the horizon. -/
theorem fiveMarks_pattern (h : IsBrownianReal W P) (s : Bool) (n : ℕ) :
    ∀ᵐ v : ℝ × Ω ∂volume.prod P, ∀ Z : Set ℝ,
      (∀ t ∈ Icc (0:ℝ) (28*n), t ∈ Z ↔ v.1 + W t.toNNReal v.2 = 0) →
      ∀ i ∈ fiveMarks h s n v, FivePattern s (28*i) Z := by
  filter_upwards [ae_all_iff.mpr (fun i : ℕ => brownianBlock_ae h (28*i) 28)]
    with v hv Z hz i hi
  obtain ⟨hi',he⟩ := mem_fiveMarks.mp hi
  refine fiveEvent_pattern he.1 (fun u => ?_)
  have h := hv i u
  simp only [brownianBlock] at h
  rw [h]
  apply hz
  have hle : (i:ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi'
  have hu := u.property
  constructor
  · linarith [hu.1, Nat.cast_nonneg (α := ℝ) i]
  · linarith [hu.2]

end OracleCount.PseudoRegular
