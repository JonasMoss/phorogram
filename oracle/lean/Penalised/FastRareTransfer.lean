module
public import Penalised.FastCurveAudit
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Finite rare-mark transfer for a fixed exterior pair and shift.
The candidate events are revealed before selection. The local integral
bounds are hypotheses on revealed events, never on the selector's fibres. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CurveAudit
open MeasureTheory Set
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {E : ι → Set Ω} {X : ι → Ω → ℝ} {s : Ω → ι} {p δ : ℝ}

/-- The candidate is the only one passing the revealed tests. -/
def sole (E : ι → Set Ω) (i : ι) : Set Ω :=
  E i ∩ ⋂ j, {ω | ω ∈ E j → j = i}

theorem sole_measurable (hE : ∀ i, MeasurableSet (E i)) (i : ι) :
    MeasurableSet (sole E i) := by
  refine (hE i).inter (MeasurableSet.iInter fun j => ?_)
  by_cases h : j = i
  · simp [h]
  · simpa [h, Set.compl_def] using (hE j).compl

/-- Integrate the sum of all eligible observables. -/
theorem candidate_integral (hE : ∀ i, MeasurableSet (E i))
    (hX : ∀ i, IntegrableOn (X i) (E i) μ) :
    Integrable (fun ω => ∑ i, (E i).indicator (X i) ω) μ ∧
    (∫ ω, ∑ i, (E i).indicator (X i) ω ∂μ) = ∑ i, ∫ ω in E i, X i ω ∂μ := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable ((E i).indicator (X i)) μ :=
    (integrable_indicator_iff (hE i)).2 (hX i)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => integral_indicator (hE i)

/-- The upper transfer allows the selector to see every mark. -/
theorem selected_upper (hE : ∀ i, MeasurableSet (E i))
    (hcover : ∀ᵐ ω ∂μ, ω ∈ E (s ω))
    (hX : ∀ i, IntegrableOn (X i) (E i) μ)
    (hn : ∀ i, ∀ ω ∈ E i, 0 ≤ X i ω)
    (hs : Integrable (fun ω => X (s ω) ω) μ)
    (hp : 0 ≤ p) (hmass : ∑ i, μ.real (E i) ≤ 1 + δ)
    (hu : ∀ i, ∫ ω in E i, X i ω ∂μ ≤ p * μ.real (E i)) :
    ∫ ω, X (s ω) ω ∂μ ≤ p * (1 + δ) := by
  obtain ⟨hi,he⟩ := candidate_integral hE hX
  refine (integral_mono_ae hs hi ?_).trans ?_
  · filter_upwards [hcover] with ω hw
    simpa only [Set.indicator_of_mem hw] using
      (Finset.single_le_sum (f := fun i => (E i).indicator (X i) ω)
        (fun i _ => Set.indicator_nonneg (hn i) ω) (Finset.mem_univ (s ω)))
  · rw [he]
    refine (Finset.sum_le_sum (fun i _ => hu i)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hmass hp

variable [IsProbabilityMeasure μ]

/-- With a covering family, each outcome contributes at least two to the
candidate count plus the count of sole candidates. -/
theorem sole_mass (hE : ∀ i, MeasurableSet (E i))
    (hcover : ∀ᵐ ω ∂μ, ω ∈ E (s ω))
    (hmass : ∑ i, μ.real (E i) ≤ 1 + δ) :
    1 - δ ≤ ∑ i, μ.real (sole E i) := by
  classical
  let one : Ω → ℝ := fun _ => 1
  have hi (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :=
    candidate_integral (μ := μ) (X := fun _ => one) hA
      (fun _ => integrableOn_const (by finiteness))
  obtain ⟨he,ee⟩ := hi E hE
  obtain ⟨hu,eu⟩ := hi (sole E) (sole_measurable hE)
  have h := integral_mono_ae (integrable_const (μ := μ) (2 : ℝ)) (he.add hu)
  simp only [Pi.add_apply] at h
  have hn (A : ι → Set Ω) (ω : Ω) (i : ι) (_ : i ∈ Finset.univ) :
      0 ≤ (A i).indicator one ω := Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have h2 := h (by
    filter_upwards [hcover] with ω hw
    by_cases hall : ∀ j, ω ∈ E j → j = s ω
    · have hs : ω ∈ sole E (s ω) := ⟨hw, mem_iInter.mpr hall⟩
      have h1 := add_le_add (Finset.single_le_sum (hn E ω) (Finset.mem_univ (s ω)))
        (Finset.single_le_sum (hn (sole E) ω) (Finset.mem_univ (s ω)))
      rw [indicator_of_mem hw, indicator_of_mem hs] at h1
      norm_num [one] at h1 ⊢
      exact h1
    · push Not at hall
      obtain ⟨j,hj,hne⟩ := hall
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({j,s ω} : Finset ι)) (fun i hi _ => hn E ω i hi)
      rw [Finset.sum_pair hne, indicator_of_mem hj, indicator_of_mem hw] at h1
      exact le_add_of_le_of_nonneg (by simpa [one, one_add_one_eq_two] using h1)
        (Finset.sum_nonneg (hn (sole E) ω)))
  rw [integral_add he hu, ee, eu] at h2
  simp [one] at h2
  linarith

/-- A conditional lower estimate only on sole candidates suffices.
All dependence of the selector on the marks is harmless there. -/
theorem selected_lower (hE : ∀ i, MeasurableSet (E i))
    (hcover : ∀ᵐ ω ∂μ, ω ∈ E (s ω))
    (hX : ∀ i, IntegrableOn (X i) (E i) μ)
    (hn : ∀ i, ∀ ω ∈ E i, 0 ≤ X i ω)
    (hs : Integrable (fun ω => X (s ω) ω) μ)
    (hp : 0 ≤ p) (hmass : ∑ i, μ.real (E i) ≤ 1 + δ)
    (hl : ∀ i, p * μ.real (sole E i) ≤ ∫ ω in sole E i, X i ω ∂μ) :
    p * (1 - δ) ≤ ∫ ω, X (s ω) ω ∂μ := by
  classical
  obtain ⟨hi,he⟩ := candidate_integral (X := X) (sole_measurable hE)
    (fun i => (hX i).mono_set inter_subset_left)
  refine (mul_le_mul_of_nonneg_left (sole_mass hE hcover hmass) hp).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => hl i)).trans ?_
  rw [← he]
  refine integral_mono_ae hi hs ?_
  filter_upwards [hcover] with ω hw
  rw [Finset.sum_eq_single (s ω)]
  · by_cases h : ω ∈ sole E (s ω)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact hn _ _ hw
  · intro i _ hne
    exact indicator_of_notMem (fun h : ω ∈ sole E i => hne (mem_iInter.mp h.2 (s ω) hw).symm) _
  · simp

/-- Combine the translation bound with local mark estimates. For a shift
retaining a fraction r, the relative loss on either side is 1/r - 1. -/
theorem selected_of_shift (P : ι → Ω → ℝ) (T : ι → Ω → Ω)
    {slack r q : ℝ} (hr : 0 < r)
    (hmeas : ∀ i, MeasurableSet (T i '' E i))
    (hmass : ∀ i, r * μ.real (E i) ≤ μ.real (T i '' E i))
    (hnear : ∀ i, ∀ ω ∈ E i, ∀ j, P j ω ≤ P i ω + slack)
    (hgap : ∀ i, ∀ ω ∈ E i, ∀ j, i ≠ j →
      slack < (P i (T i ω) - P i ω) - (P j (T i ω) - P j ω))
    (hE : ∀ i, MeasurableSet (E i))
    (hcover : ∀ᵐ ω ∂μ, ω ∈ E (s ω))
    (hX : ∀ i, IntegrableOn (X i) (E i) μ)
    (hn : ∀ i, ∀ ω ∈ E i, 0 ≤ X i ω)
    (hs : Integrable (fun ω => X (s ω) ω) μ)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : ∀ i, p * μ.real (sole E i) ≤ ∫ ω in sole E i, X i ω ∂μ)
    (hu : ∀ i, ∫ ω in E i, X i ω ∂μ ≤ q * μ.real (E i)) :
    (∫ ω, X (s ω) ω ∂μ) ∈ Icc (p * (2 - 1/r)) (q/r) := by
  have hm : ∑ i, μ.real (E i) ≤ 1 + (1/r - 1) := by
    rw [show 1 + (1/r - 1) = 1/r by ring]
    exact near_tie_mass P T hr hmeas hmass hnear hgap
  constructor
  · rw [show 2 - 1/r = 1 - (1/r - 1) by ring]
    exact selected_lower hE hcover hX hn hs hp hm hl
  · simpa only [show 1 + (1/r - 1) = 1/r by ring, mul_one_div] using
      selected_upper hE hcover hX hn hs hq hm hu

end OracleCount.Penalised.Extreme.Fast.CurveAudit
