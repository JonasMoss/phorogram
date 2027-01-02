module

public import PseudoRegular.RunFit
public import PseudoRegular.RunCurve
import Mathlib.Tactic

/-! A single run is a comparison for every cap. This puts the supremum
over all positive caps inside the expected oracle excess. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot
open BudgetPilot (Rule Pilot)

variable {n K : ℕ} {f : ℝ → ℝ} {B : Rule} {p : Pilot} {τ : ℕ → ℝ}

theorem runLoss_meas (h : H1Density f) (hk : 0 < K) :
    Measurable (fun X : Fin n → ℝ => runLoss f X K) := by
  have he (X : Fin n → ℝ) : runLoss f X K = runLoss (ext f) X K := by
    simp only [runLoss,histLoss_ext]
  simp_rw [he]
  exact measurable_runLoss h.dens.cont hk

structure UniformFit (B : Rule) (f : ℝ → ℝ) : Prop where
  measurable : ∀ n K, 0 < K → Measurable (runExcess B f n K)
  bound : ∀ n K, 0 < K → ∀ X, 0 ≤ runExcess B f n K X ∧
    runExcess B f n K X ≤ worstExcess B f n X
  integrable : ∀ᶠ n in atTop, Integrable (worstExcess B f n) (sampleLaw f n)
  limit : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, worstExcess B f n X ∂sampleLaw f n) atTop (𝓝 0)

theorem Fits.uniform (hb : Fits p B τ) (h : H1Density f) (hg : PilotRisk f p)
    (ht : ∀ n, 0 ≤ τ n)
    (htl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    UniformFit B f := by
  have hf : ContinuousOn f (Icc 0 1) := by
    have := h.ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  have hm (n K : ℕ) (hk : 0 < K) : Measurable (runExcess B f n K) :=
    ((hb.countable n K).measurable_comp (measurable_histLoss_fixed hf)).sub (runLoss_meas h hk)
  have bound (n K : ℕ) (hk : 0 < K) (X : Fin n → ℝ) :=
    (hb.near n K hk X).excess one_pos hk (h1_memLp h) ((hg.l2 n).memLp X) (ht n)
  have hc : Subcritical (fun _ => 1) :=
    ⟨Eventually.of_forall fun _ => one_pos,tendsto_const_nhds.div_atTop scale_limit⟩
  have ho := run_mean_of_l1 (K := fun _ => 1) (C := fixedC f 1) h hc.1 (subcritical_iid h hc).2
  obtain ⟨hei,hel⟩ := pilotErr_lim h hg htl
  have H := BudgetPilot.mean_transfer (sampleLaw f) (fun n : ℕ => (n:ℝ)^(2/3:ℝ))
    (fun _ => by positivity) (fun n X => runLoss f X 1) (fun n X => pilotErr (p n X) f (τ n))
    (fun n j => runExcess B f n (1+j)) ho hel (by
      filter_upwards [hei,eventually_gt_atTop 0] with n hi hn
      exact ⟨runLoss_int h hn one_pos,hi,fun j => hm n _ (by omega),
        fun X j => bound n _ (by omega) X⟩)
  refine ⟨hm,?_,H.1.mono (fun _ hh => hh.1),H.2.1⟩
  intro n K hk X
  refine ⟨(bound n K hk X).1,?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ K from hk)
  exact le_ciSup (f := fun j => runExcess B f n (1+j) X)
    ⟨_,forall_mem_range.mpr fun j => (bound n (1+j) (by omega) X).2 1 one_pos⟩ j


/-- Evaluating a measurable family at a positive cap chosen on the same observations. -/
private theorem at_cap {F : ℕ → (Fin n → ℝ) → ℝ} (hm : ∀ k, 0 < k → Measurable (F k))
    {k : (Fin n → ℝ) → ℕ} (hk : Measurable k) (hp : ∀ X, 0 < k X) :
    Measurable (fun X => F (k X) X) := by
  have h : Measurable (fun x : (Fin n → ℝ) × ℕ => F (max 1 x.2) x.1) :=
    measurable_from_prod_countable_left fun j => hm (max 1 j) (by omega)
  have he (X) : max 1 (k X) = k X := max_eq_right (hp X)
  simpa only [Function.comp_def,he,id_eq] using h.comp (measurable_id.prodMk hk)

variable {k : ∀ n : ℕ, (Fin n → ℝ) → ℕ}

theorem UniformFit.selected (hu : UniformFit B f)
    (hm : ∀ n, Measurable (k n)) (hp : ∀ᶠ n in atTop, ∀ X, 0 < k n X) :
    (∀ᶠ n in atTop, Integrable (fun X => runExcess B f n (k n X) X) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, runExcess B f n (k n X) X ∂sampleLaw f n) atTop (𝓝 0) := by
  have hi : ∀ᶠ n in atTop, Integrable (fun X => runExcess B f n (k n X) X) (sampleLaw f n) := by
    filter_upwards [hp,hu.integrable] with n hn hI
    refine hI.mono' (at_cap (hu.measurable n) (hm n) hn).aestronglyMeasurable
      (ae_of_all _ fun X => ?_)
    obtain ⟨hl,hr⟩ := hu.bound n _ (hn X) X
    rwa [Real.norm_of_nonneg hl]
  refine ⟨hi,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu.limit ?_ ?_⟩
  · filter_upwards [hp] with n hn
    exact mul_nonneg (by positivity) (integral_nonneg fun X => (hu.bound n _ (hn X) X).1)
  filter_upwards [hp,hi,hu.integrable] with n hn hI hw
  exact mul_le_mul_of_nonneg_left (integral_mono hI hw fun X => (hu.bound n _ (hn X) X).2)
    (by positivity)

theorem selected_oracle_int (h : H1Density f) (hn : 0 < n)
    {j : (Fin n → ℝ) → ℕ} (hm : Measurable j) (hp : ∀ X, 0 < j X) :
    Integrable (fun X => runLoss f X (j X)) (sampleLaw f n) := by
  refine (runLoss_int h hn one_pos).mono'
    (at_cap (F := fun K X => runLoss f X K) (fun _ => runLoss_meas h) hm hp).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (runLoss_nonneg f X _)]
  have := feasible (K := 1) one_pos
  exact le_ciInf fun C => runLoss_le f X C.2.1 (C.2.2.trans (hp X))


theorem Fits.selected_rule (hb : Fits p B τ) {j : (Fin n → ℝ) → ℕ} (hm : Measurable j) :
    CountableRule (fun X => B n (j X) X) := by
  constructor
  · refine (countable_iUnion (fun K => (hb.countable n K).countable)).mono ?_
    rintro _ ⟨X,rfl⟩
    exact mem_iUnion.mpr ⟨j X,X,rfl⟩
  intro b
  have he : {X | B n (j X) X = b} =
      ⋃ K, j ⁻¹' {K} ∩ {X | B n K X = b} := by
    ext X
    simp
  rw [he]
  exact MeasurableSet.iUnion fun K =>
    (hm (measurableSet_singleton K)).inter ((hb.countable n K).level b)

/-- The benchmark uses the same realized cap as the estimator. -/
theorem UniformFit.selected_risk (hu : UniformFit B f) (h : H1Density f)
    (hm : ∀ n, Measurable (k n)) (hp : ∀ᶠ n in atTop, ∀ X, 0 < k n X) :
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n (k n X) X)) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ((∫ X, histLoss f X (B n (k n X) X) ∂sampleLaw f n) -
        ∫ X, runLoss f X (k n X) ∂sampleLaw f n)) atTop (𝓝 0) := by
  obtain ⟨hi,hl⟩ := hu.selected hm hp
  have ho : ∀ᶠ n in atTop, Integrable (fun X => runLoss f X (k n X)) (sampleLaw f n) := by
    filter_upwards [hp,eventually_gt_atTop 0] with n hn hn'
    exact selected_oracle_int h hn' (hm n) hn
  have hf : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n (k n X) X)) (sampleLaw f n) := by
    filter_upwards [hi,ho] with n h1 h2
    simpa only [runExcess,Pi.add_def,sub_add_cancel] using h1.add h2
  refine ⟨hf,hl.congr' ?_⟩
  filter_upwards [hf,ho] with n h1 h2
  rw [← integral_sub h1 h2]
  rfl

end OracleCount.PseudoRegular
