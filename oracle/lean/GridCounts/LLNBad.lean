module
public import GridCounts.LLNWindow
public import GridCounts.LLNGrid
import CountClt.Covariance
import Mathlib.Tactic

/-! # Counts in bad windows

For oracle/notes/ratio-one-general.md, §5, Step 4, bad windows. Apply
Cauchy–Schwarz first on each flagged event and then across the windows.
The flags may depend on every window and on the auxiliary paths.
The sample visit budget controls all optimizing counts at once.
-/

open MeasureTheory Set Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [Nonempty ι] {Y : ι → Ω → ℝ} {E : ι → Set Ω} {B δ η : ℝ}

/-- The expected share of bad windows suffices, even when flags and counts are dependent. -/
theorem lln_bad_windows (hη : 0 < η) (hm : ∀ i, Measurable (Y i))
    (hn : ∀ i ω, 0 ≤ Y i ω) (hi : ∀ i, Integrable (fun ω => Y i ω ^ 2) P)
    (hb : ∀ i, (∫ ω, Y i ω ^ 2 ∂P) ≤ B) (hE : ∀ i, MeasurableSet (E i))
    (hd : (∑ i, P.real (E i)) / Fintype.card ι ≤ δ) :
    P.real {ω | η < |(∑ i, (E i).indicator (Y i) ω) / Fintype.card ι|} ≤ √(B*δ) / η := by
  let U := fun i => (E i).indicator (Y i)
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB := (integral_nonneg fun ω => sq_nonneg _).trans (hb (Classical.arbitrary ι))
  have hL (i) := (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr (hi i)
  have hU (i) : Integrable (U i) P := ((hL i).integrable (by norm_num)).indicator (hE i)
  have hs (i) : (∫ ω, U i ω ∂P)^2 ≤ B * P.real (E i) := by
    unfold U
    rw [integral_indicator (hE i)]
    have h := CLT.cauchy_schwarz ((hL i).restrict (s := E i)) (memLp_const (1:ℝ))
    simp only [mul_one,one_pow,setIntegral_const,smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((setIntegral_le_integral (hi i) (.of_forall fun _ => sq_nonneg _)).trans (hb i))
      measureReal_nonneg)
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ))
    (fun i => ∫ ω, U i ω ∂P)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hsum
  have hv : (∫ ω, (∑ i, U i ω) / Fintype.card ι ∂P) ≤ √(B*δ) := by
    rw [integral_div,integral_finsetSum _ (fun i _ => hU i)]
    refine (le_abs_self _).trans (abs_le_sqrt ?_)
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hcard)]
    refine hsum.trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => hs i)) hcard.le).trans ?_)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hcard).mp hd) hB) hcard.le).trans_eq (by ring)
  have hpos (ω) : 0 ≤ (∑ i, U i ω) / Fintype.card ι :=
    div_nonneg (Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => hn i _) _) hcard.le
  rw [le_div_iff₀ hη,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hη.le)
    ((mul_meas_ge_le_integral_of_nonneg (.of_forall hpos)
      ((integrable_finsetSum _ fun i _ => hU i).div_const _) _).trans hv)
  intro ω hω
  exact (le_of_lt hω).trans (abs_of_nonneg (hpos ω)).le

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G : ℕ → ℝ} {R D β₀ : ℝ}

/-- One budget bound works on every extension of the sample law, at any lattice offsets. -/
theorem lln_bad_budget (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : LLNGrid G)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hb : 0 ≤ β₀) :
    ∃ B ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ {ι Ω : Type*} [Fintype ι] [Nonempty ι]
      [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin n → ℝ},
      MeasurePreserving X P (iidLaw (densLaw f) n) →
      ∀ (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R) (a : ι → ℝ)
        {E : ι → Set Ω} {δ η : ℝ}, 0 < η → (∀ i, MeasurableSet (E i)) →
        (∑ i, P.real (E i)) / Fintype.card ι ≤ δ →
        P.real {ω | η < |(∑ i, (E i).indicator (fun z =>
          stepBudget n (cubeTime n) (G n) (a i) (w i).l (w i).r D β₀ (X z)) ω) /
            Fintype.card ι|} ≤ √(B*δ) / η := by
  obtain ⟨F,hF⟩ := visit_density_slope hf
  have hgrid := log_grid_small (by norm_num : (1:ℝ) ≤ 11/10) hg.regime hg.rate
  obtain ⟨B,hB,hbudget⟩ := step_budget_moment hf.continuousOn hp hg.regime
    hgrid hD hF.nonneg hb hR
  refine ⟨B,hB,?_⟩
  filter_upwards [hbudget,hg.regime.root,hg.regime.size] with n hbud hT hG
  intro ι Ω _ _ _ P _ X hX w a E δ η hη hE hd
  have hmoment (i : ι) := by
    obtain ⟨hlr,hw⟩ := (w i).grid.length_bound (w i).pos
    exact hbud (a := a i) (w i).grid.left hlr.le (w i).grid.right
      (hF.restrict (w i).grid.left (w i).grid.right) hw
  refine lln_bad_windows hη (fun _ => (measurable_stepBudget hG).comp hX.measurable)
    (fun _ ω => zero_le_one.trans (step_budget_one hG hT (X ω)))
    (fun i => hX.integrable_comp_of_integrable (hmoment i).1) ?_ hE hd
  intro i
  obtain ⟨hi,hi'⟩ := hmoment i
  rw [← hX.map_eq] at hi hi'
  rwa [integral_map hX.aemeasurable hi.aestronglyMeasurable] at hi'

/-- Outer probability for the scaled count of any choice of observed optimizers.
At each flagged window the target, price and minimizing path can all depend
on the outcome. Only the flag itself has to be measurable. -/
theorem lln_bad_fits (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : LLNGrid G)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hb : 0 ≤ β₀) :
    ∃ B ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ {ι Ω : Type*} [Fintype ι] [Nonempty ι]
      [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin n → ℝ},
      MeasurePreserving X P (iidLaw (densLaw f) n) →
      ∀ (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R) (a : ι → ℝ)
        {E : ι → Set Ω} {δ η : ℝ}, 0 < η → (∀ i, MeasurableSet (E i)) →
        (∑ i, P.real (E i)) / Fintype.card ι ≤ δ →
        P.real {ω | ∃ k : ι → ℕ, (∀ i, ω ∈ E i → ∃ (g : ℝ → ℝ) (β : ℝ) (t : ℕ → ℝ),
          BoundedSlope (w i).l (w i).r D g ∧ |β| ≤ β₀+1 ∧
          BestPath (latticeSites (a i) (1/G n))
            (histogramFee (leftCDF (X ω)) g (samplePrice n (cubeTime n) (G n) β)) t (k i) ∧
          t 0 = (w i).l ∧ t (k i) = (w i).r) ∧
          η < (∑ i, (E i).indicator (fun _ => (k i:ℝ)/(G n/cubeTime n)^((1:ℝ)/5)) ω) /
            Fintype.card ι} ≤ √(B*δ) / η := by
  obtain ⟨B,hB,hbudget⟩ := lln_bad_budget hf hp hg hR hD hb
  refine ⟨B,hB,?_⟩
  filter_upwards [hbudget,hg.regime.root,hg.regime.size] with n hbud hT hG
  intro ι Ω _ _ _ P _ X hX w a E δ η hη hE hd
  have he (i) := hX.quasiMeasurePreserving.ae (step_budget_ae f n (a i) (G n))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (hbud hX w a hη hE hd)
  filter_upwards [ae_all_iff.mpr he] with ω hω
  rintro ⟨k,hk,hgt⟩
  refine hgt.trans_le (le_trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)) (le_abs_self _))
  intro i _
  by_cases hi : ω ∈ E i
  · rw [indicator_of_mem hi,indicator_of_mem hi]
    obtain ⟨g,β,t,hg',hb',ht,hl,hr⟩ := hk i hi
    exact (le_add_of_nonneg_left zero_le_one).trans
      (step_budget_fit hG hT hg' hb' ht hl hr (hω i))
  rw [indicator_of_notMem hi,indicator_of_notMem hi]

end OracleCount.GridCone
