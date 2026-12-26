module

public import PseudoRegular.DisjointTrials
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For normalized active and conflict counts, combine the second moment and
the conflict budget in one quadratic inequality. -/
theorem trial_probability {Y D : Ω → ℝ} {K : ℝ} (hk : 0 < K)
    (hy : Integrable Y P) (hy2 : Integrable (fun ω => Y ω ^ 2) P)
    (hd : Integrable D P) (hd0 : ∀ ω, 0 ≤ D ω)
    (hm : MeasurableSet {ω | 1/4 ≤ Y ω ∧ D ω ≤ 4*K^2})
    (h1 : 1 ≤ ∫ ω, Y ω ∂P) (h2 : (∫ ω, Y ω^2 ∂P) ≤ K)
    (h3 : (∫ ω, D ω ∂P) ≤ K) :
    1/(4*K) ≤ P.real {ω | 1/4 ≤ Y ω ∧ D ω ≤ 4*K^2} := by
  let E := {ω | 1/4 ≤ Y ω ∧ D ω ≤ 4*K^2}
  have hi := (integrable_const (μ := P) (4*K^2)).indicator hm
  have hb := integral_mono (hy.const_mul (4*K)) (((hy2.add hd).add
    (integrable_const K)).add hi) (by
      intro ω
      change 4*K*Y ω ≤ Y ω^2 + D ω + K + E.indicator (fun _ => 4*K^2) ω
      by_cases he : ω ∈ E
      · rw [indicator_of_mem he]
        nlinarith [sq_nonneg (Y ω - 2*K),hd0 ω]
      rw [indicator_of_notMem he]
      change ¬ (1/4 ≤ Y ω ∧ D ω ≤ 4*K^2) at he
      by_cases hl : 1/4 ≤ Y ω
      · nlinarith [sq_nonneg (Y ω - 2*K),not_le.mp (fun h => he ⟨hl,h⟩)]
      nlinarith [hd0 ω,sq_nonneg (Y ω)])
  rw [integral_const_mul, integral_add' ((hy2.add hd).add (integrable_const K)) hi,
    integral_add' (hy2.add hd) (integrable_const K),integral_add' hy2 hd,
    integral_const,probReal_univ,one_smul,integral_indicator_const _ hm,smul_eq_mul] at hb
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hk
  linarith [mul_le_mul_of_nonneg_left h1 hk.le]


/-- Uniform disjoint trials from the three bridge moment bounds. Y counts
active tuples in units of c√M and D counts ordered conflicts in units
of √M(1+log M)^m. The event E is measurable without choosing a selector. -/
theorem disjoint_probability {ι β : Type*} [Nonempty ι] [Fintype ι] [DecidableEq β]
    {c K : ℝ} (hc : 0 < c) (hk : 0 < K) (m : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ A : Ω → Finset (ι → β),
      let Y := fun ω => ((A ω).card : ℝ) / (c * √M)
      let D := fun ω => (∑ x ∈ A ω, (((A ω).filter fun y => ∃ i, x i = y i).card : ℝ)) /
        (√M * (1+log M)^m)
      Integrable Y P → Integrable (fun ω => Y ω ^ 2) P → Integrable D P →
      MeasurableSet {ω | 1/4 ≤ Y ω ∧ D ω ≤ 4*K^2} →
      1 ≤ (∫ ω, Y ω ∂P) → (∫ ω, Y ω^2 ∂P) ≤ K → (∫ ω, D ω ∂P) ≤ K →
      ∃ E, MeasurableSet E ∧ 1/(4*K) ≤ P.real E ∧
        ∀ ω ∈ E, ∃ S ⊆ A ω, (∀ i, Set.InjOn (fun x : ι → β => x i) S) ∧
          M^(1/3:ℝ) ≤ S.card := by
  filter_upwards [many_disjoint_tuples (ι := ι) (β := β)
    (show 0 < c/4 by positivity) (show 0 < 4*K^2 by positivity) m, eventually_gt_atTop 1]
    with M hM hm
  intro A Y D hy hy2 hd he h1 h2 h3
  have hl := Real.log_pos hm
  have h0 : 0 < M := by linarith
  have hd0 : ∀ ω, 0 ≤ D ω := by intro ω; unfold D; positivity
  refine ⟨_,he,trial_probability hk hy hy2 hd hd0 he h1 h2 h3,?_⟩
  rintro ω ⟨ha,hb⟩
  apply hM
  · unfold Y at ha
    linarith [(le_div_iff₀ (by positivity : 0 < c * √M)).mp ha]
  · unfold D at hb
    rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp hb

end OracleCount.PseudoRegular
