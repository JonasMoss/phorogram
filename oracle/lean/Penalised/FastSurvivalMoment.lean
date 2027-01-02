module
public import Penalised.FastSurvivalRecords
import Mathlib.Tactic

/-! An exact drifted grid survival inequality from the first moment of unit Wiener oscillation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalMoment
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalEvents SurvivalLaw SurvivalRecords
open scoped Classical

def amplitude := ∫ W, osc W ∂wiener

theorem int_osc : Integrable osc wiener := by simpa using osc_pow_int 1

theorem amplitude_nonneg : 0 ≤ amplitude := by
  refine integral_nonneg fun W => ?_
  have hf : BddAbove (range (fun v : Icc (0:ℝ) 1 => |W v - W 0|)) :=
    (isCompact_range (show Continuous (fun v : Icc (0:ℝ) 1 => |W v - W 0|) by fun_prop)).bddAbove
  exact (abs_nonneg _).trans (le_ciSup hf (⟨0,le_rfl,zero_le_one⟩ : Icc (0:ℝ) 1))

theorem bound_mean {T : ℝ} (ht : 0 < T) :
    Integrable (bound T) wiener ∧ (∫ W, bound T W ∂wiener) = √T * amplitude := by
  have hs := ScanRescale.scale_law (inv_pos.mpr ht)
  refine ⟨((hs.integrable_comp int_osc.aestronglyMeasurable).mpr int_osc).const_mul _,?_⟩
  have hi : Integrable osc (wiener.map (ScanRescale.scale T⁻¹)) := by rw [hs.map_eq]; exact int_osc
  unfold bound amplitude
  rw [integral_const_mul,← integral_map hs.measurable.aemeasurable hi.aestronglyMeasurable,
    hs.map_eq]

variable {D h u b : ℝ} {n k l : ℕ}

theorem charge_mean (hd : 0 < D) (hh : 0 < h) (i : ℕ) :
    Integrable (charge D h n u b i) wiener ∧
    (∫ W, charge D h n u b i W ∂wiener) = chance * wiener.real (right 0 h n u b) * √D := by
  refine ⟨(integrable_const _).indicator (trial_meas hd hh i),?_⟩
  rw [SurvivalRecords.charge,integral_indicator_const _ (trial_meas hd hh i),trial_prob hd hh,smul_eq_mul]

theorem balance (hu : u ≤ √D) (hb : 0 ≤ b) (hd : 0 < D) (hh : 0 < h) (e : D = l*h)
    (hk : 0 < k) (hn : k*l ≤ n) :
    k * (chance * wiener.real (right 0 h n u b) * √D) ≤
      2 * (√(k*D) * amplitude) + b*(k*D) := by
  have hm := bound_mean (show 0 < k*D by positivity)
  have hi (i : ℕ) (_ : i ∈ Finset.range k) := (charge_mean (n := n) (u := u) (b := b) hd hh i).1
  have hh' := integral_mono (integrable_finsetSum (Finset.range k) hi)
    ((hm.1.const_mul 2).add (integrable_const (b*(k*D)))) (total hu hb hd e hk hn)
  simp only [Pi.add_apply] at hh'
  rw [integral_finsetSum _ hi,integral_add (hm.1.const_mul _) (integrable_const _),
    integral_const_mul,hm.2,integral_const] at hh'
  simp only [fun i => (charge_mean (n := n) (u := u) (b := b) hd hh i).2,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,probReal_univ,one_smul] at hh'
  exact hh'

/-- No interpolation, overshoot or drift correction is required. -/
theorem block_bound (hu : u ≤ √D) (hb : 0 ≤ b) (hd : 0 < D) (hh : 0 < h) (e : D = l*h)
    (hk : 0 < k) (hn : k*l ≤ n) :
    √k * wiener.real (right 0 h n u b) ≤ (2 * amplitude + b*√(k*D))/chance := by
  rw [le_div_iff₀ chance_pos]
  apply le_of_mul_le_mul_right _ (show 0 < √(k*D) by positivity)
  calc
    _ = k * (chance * wiener.real (right 0 h n u b) * √D) := by
      rw [sqrt_mul (Nat.cast_nonneg _)]
      linear_combination chance * wiener.real (right 0 h n u b) * √D * sq_sqrt (Nat.cast_nonneg k)
    _ ≤ _ := (balance hu hb hd hh e hk hn).trans_eq (by
      linear_combination -b * sq_sqrt (show 0 ≤ k*D by positivity))

end OracleCount.Penalised.Extreme.Fast.SurvivalMoment
