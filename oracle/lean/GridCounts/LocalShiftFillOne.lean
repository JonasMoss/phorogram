module
public import GridCounts.LocalShiftCopies
import Mathlib.Tactic

/-! # Changing one outside observation to an inside observation

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Draw a potential
inside point and an independent outside point. Only if the first
point lies inside do we change the second point's score.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def fillIncrement (A : Set ℝ) (Y : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.1 ∈ A then Y z.1 - Y z.2 else 0

theorem fill_increment_variance {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set ℝ} {Y : ℝ → ℝ} {B M : ℝ} (ha : MeasurableSet A) (hy : Measurable Y)
    (h : ∀ t ∈ A, |Y t| ≤ B) (hy2 : MemLp Y 2 Q) (hm : (∫ t, Y t ^ 2 ∂Q) ≤ M) :
    MemLp (fillIncrement A Y) 2 (P.prod Q) ∧
      variance (fillIncrement A Y) (P.prod Q) ≤ P.real A * (2*B^2+2*M) := by
  have hf : Measurable (fillIncrement A Y) :=
    Measurable.ite (ha.preimage measurable_fst)
      ((hy.comp measurable_fst).sub (hy.comp measurable_snd)) measurable_const
  have hg : Integrable (fun t => 2*B^2 + 2*Y t^2) Q :=
    (integrable_const _).add (hy2.integrable_sq.const_mul _)
  have hi : Integrable (A.indicator (fun _ => (1:ℝ))) P := (integrable_const _).indicator ha
  have hle (z : ℝ × ℝ) :
      fillIncrement A Y z ^ 2 ≤ A.indicator (fun _ => (1:ℝ)) z.1 * (2*B^2 + 2*Y z.2^2) := by
    by_cases hz : z.1 ∈ A
    · simp only [fillIncrement,ite_eq_left hz,indicator_of_mem hz,one_mul]
      have hb := pow_le_pow_left₀ (abs_nonneg _) (h _ hz) 2
      rw [sq_abs] at hb
      nlinarith [sq_nonneg (Y z.1 + Y z.2)]
    · simp [fillIncrement,hz]
  have hs : Integrable (fun z => fillIncrement A Y z ^ 2) (P.prod Q) := by
    refine (hi.mul_prod hg).mono' (hf.pow_const 2).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle z
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hs,
    (variance_le_expectation_sq hf.aestronglyMeasurable).trans
      ((integral_mono hs (hi.mul_prod hg) hle).trans ?_)⟩
  rw [integral_prod_mul _ (fun t => 2*B^2 + 2*Y t^2),
    integral_indicator_const _ ha,smul_eq_mul,mul_one,
    integral_add (integrable_const _) (hy2.integrable_sq.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg

theorem local_center_abs {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Z : Ω → ℝ} (hz : MemLp Z 2 Q) :
    ∃ c : ℝ, Integrable (fun z => |Z z-c|) Q ∧ (∫ z, |Z z-c| ∂Q) ≤ √(variance Z Q) := by
  let c := ∫ z, Z z ∂Q
  have h2 : MemLp (fun z => |Z z - c|) 2 Q := (hz.sub (memLp_const c)).abs
  refine ⟨c,h2.integrable one_le_two,Real.le_sqrt_of_sq_le ?_⟩
  have h' := variance_nonneg (fun z => |Z z - c|) Q
  rw [variance_eq_sub h2] at h'
  simp only [Pi.pow_apply,sq_abs] at h'
  rw [variance_eq_integral hz.aemeasurable]
  exact sub_nonneg.mp h'

end OracleCount.GridCone
