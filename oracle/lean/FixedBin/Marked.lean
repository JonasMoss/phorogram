module

public import FixedBin.Center
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! # Transfer of bounded tests with an independent selector

See oracle/note/fixed-bin/README.md, “Removing dependence on the selector”.
Use a measurable set of failures of the comparison itself. This allows
the exceptional set supplied by the pathwise proof to be arbitrary. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

def side {Ω : Type} (s : ℝ) (E : Set Ω) := if s = first then E else Eᶜ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s ε z B : ℝ} {E : Set Ω}

theorem small_margin {G : Ω → ℝ} (hg : AEMeasurable G μ) (hz : 0 < z)
    (hp : 1/2 - ε ≤ μ.real {ω | z < G ω}) (hn : 1/2 - ε ≤ μ.real {ω | G ω < -z}) :
    μ.real {ω | |G ω| ≤ z} ≤ 2*ε := by
  let A := {ω | z < G ω}
  let C := {ω | G ω < -z}
  have ha : NullMeasurableSet A μ := nullMeasurableSet_lt aemeasurable_const hg
  have hc : NullMeasurableSet C μ := nullMeasurableSet_lt hg aemeasurable_const
  have hd : Disjoint A C := Set.disjoint_left.mpr fun ω h₁ h₂ => by
    change z < G ω at h₁
    change G ω < -z at h₂
    linarith
  have heq : {ω | |G ω| ≤ z} = (A ∪ C)ᶜ := by
    ext ω
    simp [A,C,abs_le,and_comm]
  rw [heq, measureReal_compl₀ (ha.union hc), measureReal_union₀ hc hd.aedisjoint,
    probReal_univ]
  unfold A C
  linarith

private lemma side_indep {Y : Ω → ℝ → ℝ} (hm : MeasurableSet E)
    (hi : IndepFun (E.indicator fun _ => (1:ℝ)) Y μ) (hp : |μ.real E - 1/2| ≤ ε)
    (s : ℝ) :
    MeasurableSet (side s E) ∧ IndepFun ((side s E).indicator fun _ => (1:ℝ)) Y μ ∧
      |μ.real (side s E) - 1/2| ≤ ε := by
  unfold side
  split
  · exact ⟨hm, hi, hp⟩
  refine ⟨hm.compl, ?_, ?_⟩
  · rw [indicator_compl]
    exact hi.comp (φ := fun x : ℝ => 1-x) (by fun_prop) measurable_id
  · rw [measureReal_compl hm, probReal_univ,
      show 1 - μ.real E - 1/2 = -(μ.real E - 1/2) by ring, abs_neg]
    exact hp

private theorem marked_mean {Y : Ω → ℝ → ℝ} (hy : Measurable Y) (hm : MeasurableSet E)
    (hi : IndepFun (E.indicator fun _ => (1:ℝ)) Y μ) (hp : |μ.real E - 1/2| ≤ ε)
    {g : (ℝ → ℝ) → ℝ} (hg : Measurable g) (hg' : ∀ y, |g y| ≤ B) :
    (∫ ω, E.indicator (g ∘ Y) ω ∂μ) ≤ (∫ ω, g (Y ω) ∂μ) / 2 + ε*B := by
  have h := (hi.comp measurable_id hg).integral_mul_eq_mul_integral
    (measurable_const.indicator hm).aestronglyMeasurable (hg.comp hy).aestronglyMeasurable
  have heq : E.indicator (g ∘ Y) =
      E.indicator (fun _ => (1:ℝ)) * (g ∘ Y) := by
    funext ω
    rw [Pi.mul_apply, ← indicator_mul_left]
    simp only [one_mul]
  simp only [Function.id_comp] at h
  rw [heq, h, integral_indicator_const _ hm, smul_eq_mul, mul_one]
  have hB : |∫ ω, g (Y ω) ∂μ| ≤ B := by
    simpa only [probReal_univ, mul_one, Real.norm_eq_abs, Function.comp_apply] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := g ∘ Y)
        (ae_of_all _ fun ω => (show ‖g (Y ω)‖ ≤ B from hg' _))
  have hu := mul_le_mul hp hB (abs_nonneg _) ((abs_nonneg _).trans hp)
  rw [← abs_mul] at hu
  simp only [Function.comp_apply]
  linarith only [(abs_le.mp hu).2]

/-- The exceptional set costs at most twice the test bound times its outer
probability. An approximate fair comparison costs one more test bound. -/
theorem marked_upper {Y : Ω → ℝ → ℝ} (hy : Measurable Y) (hm : MeasurableSet E)
    (hi : IndepFun (E.indicator fun _ => (1:ℝ)) Y μ) (hp : |μ.real E - 1/2| ≤ ε)
    {f : Ω → ℝ} (hf : Measurable f) (hf' : ∀ ω, |f ω| ≤ B)
    {g : (ℝ → ℝ) → ℝ} (hg : Measurable g) (hg' : ∀ y, |g y| ≤ B)
    (he : 0 < ε) {D : Set Ω} (hd : μ.real D ≤ 5*ε)
    (hc : ∀ᵐ ω ∂μ, ω ∉ D → f ω ≤ (side s E).indicator (g ∘ Y) ω + ε) :
    (∫ ω, f ω ∂μ) ≤ (∫ ω, g (Y ω) ∂μ) / 2 + ε * (1 + 11*B) := by
  obtain ⟨hs, hI, hP⟩ := side_indep hm hi hp s
  let H := (side s E).indicator (g ∘ Y)
  have hH : Measurable H := (hg.comp hy).indicator hs
  have hB : 0 ≤ B := (abs_nonneg _).trans (hg' (fun _ => 0))
  have hH' (ω : Ω) : |H ω| ≤ B := by
    unfold H
    by_cases h : ω ∈ side s E
    · rw [indicator_of_mem h]
      exact hg' _
    · rw [indicator_of_notMem h, abs_zero]
      exact hB
  let A := {ω | H ω + ε < f ω}
  have ha : MeasurableSet A := measurableSet_lt (hH.add_const ε) hf
  have hprob : μ.real A ≤ 5*ε := by
    refine le_trans ?_ hd
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hc] with ω hw ha'
    exact by_contra fun hd' => (show H ω + ε < f ω from ha').not_ge (hw hd')
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hf')
  have hHi : Integrable H μ := Integrable.of_bound hH.aestronglyMeasurable B (ae_of_all _ hH')
  have hi₁ := integrable_const (μ := μ) ε
  have hi₂ := (integrable_const (μ := μ) (2*B)).indicator ha
  have hle : (∫ ω, f ω ∂μ) ≤ ∫ ω, H ω + ε + A.indicator (fun _ => 2*B) ω ∂μ := by
    refine integral_mono hfi ((hHi.add hi₁).add hi₂) ?_
    intro ω
    change f ω ≤ H ω + ε + A.indicator (fun _ => 2*B) ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      linarith [(abs_le.mp (hf' ω)).2, (abs_le.mp (hH' ω)).1]
    · rw [indicator_of_notMem hω, add_zero]
      exact le_of_not_gt hω
  have hsum : Integrable (fun ω => H ω + ε) μ := hHi.add hi₁
  rw [integral_add hsum hi₂, integral_add hHi hi₁,
    integral_const, probReal_univ, one_smul, integral_indicator_const _ ha, smul_eq_mul] at hle
  have heq := marked_mean hy hs hI hP hg hg'
  unfold H at hle
  linarith only [hle, heq, mul_le_mul_of_nonneg_right hprob hB]

end OracleCount.FixedBin
