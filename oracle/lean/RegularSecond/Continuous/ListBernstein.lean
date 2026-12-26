module

public import RegularSecond.Upper.Core

/-! # Upper concentration of clipped independent quadratic summands -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open Upper

variable {f v : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {F h a s u t V B : ℝ}

variable {ι W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]

private theorem mgf_clip {Y : W → ℝ} (h0 : ∀ ω, 0 ≤ Y ω) (hi : MemLp Y 2 P)
    (hB : 0 ≤ B) (hu : 0 ≤ u) (hub : u*B ≤ 1) :
    mgf (fun ω => min (Y ω) B) P u ≤ exp (u*P[Y]+u^2*P[fun ω => Y ω ^ 2]) := by
  have i1 := hi.integrable one_le_two
  have i2 := hi.integrable_sq
  have i4 : Integrable (fun ω => 1 + u*Y ω) P := (integrable_const 1).add (i1.const_mul u)
  have i3 : Integrable (fun ω => 1 + u*Y ω + u^2*Y ω ^ 2) P := i4.add (i2.const_mul _)
  calc _ ≤ ∫ ω, (1 + u*Y ω + u^2*Y ω ^ 2) ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le) i3 ?_
        refine .of_forall fun ω => ?_
        have hm := le_min (h0 ω) hB
        have h : |u*min (Y ω) B| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg hu hm)]
          exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hu).trans hub
        have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2
        calc exp (u * min (Y ω) B) ≤ 1 + u * min (Y ω) B + u^2 * min (Y ω) B ^ 2 := by
              rw [← mul_pow]; linarith
          _ ≤ _ := by dsimp only; gcongr <;> exact min_le_left _ _
    _ = u*P[Y]+u^2*P[fun ω => Y ω ^ 2]+1 := by
        rw [integral_add i4 (i2.const_mul _),integral_add (integrable_const 1) (i1.const_mul u),
          integral_const_mul,integral_const_mul]
        simp
        ring
    _ ≤ _ := add_one_le_exp _

theorem clip_tail {Y : ι → W → ℝ} {J : Finset ι}
    (hind : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (h0 : ∀ i ω, 0 ≤ Y i ω)
    (hi : ∀ i ∈ J, MemLp (Y i) 2 P) (hs : 0 < s) (ht : 0 < t) (hB : 0 ≤ B)
    (hb : 2*s*B ≤ t) (hv : 4*s*∑ i ∈ J, P[fun ω => Y i ω ^ 2] ≤ t^2) :
    P.real {ω | ∑ i ∈ J, P[Y i] + t ≤ ∑ i ∈ J, min (Y i ω) B} ≤ exp (-s) := by
  let u := 2*s/t
  let Z (i : ι) (ω : W) := min (Y i ω) B
  have hu : 0 < u := by unfold u; positivity
  have hub : u*B ≤ 1 := by unfold u; rw [div_mul_eq_mul_div,div_le_iff₀ ht]; simpa
  have hm' (i : ι) : Measurable (Z i) := (hm i).min measurable_const
  have hind' : iIndepFun Z P :=
    hind.comp (fun _ x => min x B) fun _ => measurable_id.min measurable_const
  have hint : Integrable (fun ω => exp (u * (∑ i ∈ J, Z i) ω)) P := by
    have hmm : Measurable fun ω => exp (u * (∑ i ∈ J, Z i) ω) := by
      simp only [Finset.sum_apply]
      exact ((Finset.measurable_sum J fun i _ => hm' i).const_mul u).exp
    refine Integrable.of_bound (C := exp (u * ∑ _i ∈ J, B)) hmm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_exp, exp_le_exp, Finset.sum_apply]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => min_le_right _ _) hu.le
  have h1 := measure_ge_le_exp_mul_mgf (X := ∑ i ∈ J, Z i) ((∑ i ∈ J, P[Y i]) + t) hu.le hint
  simp only [Finset.sum_apply] at h1
  refine h1.trans ?_
  rw [hind'.mgf_sum hm' J]
  have h2 : ∏ i ∈ J, mgf (Z i) P u ≤
      ∏ i ∈ J, exp (u * P[Y i] + u^2 * P[fun ω => Y i ω ^ 2]) :=
    Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i hj =>
      mgf_clip (h0 i) (hi i hj) hB hu.le hub
  rw [← exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have h3 : u^2 * ∑ i ∈ J, P[fun ω => Y i ω ^ 2] ≤ s := by
    unfold u; field_simp; linarith
  have h4 : u*t = 2*s := by unfold u; field_simp
  linarith

end OracleCount.RegularSecond.Continuous
