module
public import HistogramAIC.Clock
public import Penalised.DKW
public import H1Counts.Public
public import Information.Threshold
import Mathlib.Tactic

/-! The profiled two-bin contrast under genuine iid sampling. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised Penalised.Local Information GeneralPilot
variable {n : ℕ}

theorem prim_linear {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    prim (ext density) z = F z := by
  unfold prim
  rw [intervalIntegral.integral_congr (g := density), integral_density]
  · simp [cdf,F]
  intro y hy
  rw [uIcc_of_le hz.1] at hy
  exact ext_eq ⟨hy.1,hy.2.trans hz.2⟩

theorem cdf_linear {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    linearLaw.real (Iio z) = F z := by
  rw [← linear_law, ← density_h1.law_ext, measureReal_def, densLaw,
    withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have h : (Iio z ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc 0 z := by
    filter_upwards [Measure.ae_ne volume z] with y hy
    exact ⟨fun h => ⟨h.2.1,le_of_lt h.1⟩, fun h => ⟨h.2.lt_of_ne hy,h.1,h.2.trans hz.2⟩⟩
  rw [Measure.restrict_congr_set h, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall density_h1.dens.nonneg) density_h1.dens.cont.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le hz.1]
  exact prim_linear hz

abbrev samples (n : ℕ) := iidLaw linearLaw n

def err (X : Fin n → ℝ) (t : Cut) := leftCDF X (x t) - F (x t)
def height (X : Fin n → ℝ) (t : Cut) := err X t ^ 2 / (x t * (1-x t))
def drift (t : Cut) := (x t - 1/2)^2 / 4
def risk (X : Fin n → ℝ) (t : Cut) := drift t + height X t
def gain (X : Fin n → ℝ) (t : Cut) := err X mid - err X t - drift t + height X t
def profit (q : ℝ) (X : Fin n → ℝ) (t : Cut) :=
  widthScale n ^ 2 * (gain X t - q*risk X t)
def best (n : ℕ) (q : ℝ) (X : Fin n → ℝ) := ⨆ t, profit q X t

theorem denom (t : Cut) : 1/100 ≤ x t * (1-x t) := by
  have h := limits t
  nlinarith [h.1,h.2]

theorem score_eq (X : Fin n → ℝ) (t : Cut) :
    gain X t = leftCDF X (x t)^2 / x t + (1-leftCDF X (x t))^2/(1-x t) -
      17/16 + err X mid := by
  have ht : 0 < x t := by linarith [(limits t).1]
  have hu : 0 < 1-x t := by linarith [(limits t).2]
  unfold gain height err F drift
  field_simp
  ring

theorem risk_eq (X : Fin n → ℝ) (t : Cut) :
    1/48 + risk X t = 13/12 + leftCDF X (x t)^2 / x t +
      (1-leftCDF X (x t))^2/(1-x t) - 2 * (leftCDF X (x t) * F (x t) / x t +
        (1-leftCDF X (x t)) * (1-F (x t))/(1-x t)) := by
  have ht : 0 < x t := by linarith [(limits t).1]
  have hu : 0 < 1-x t := by linarith [(limits t).2]
  unfold risk height err F drift
  field_simp
  ring

theorem err_le [NeZero n] (X : Fin n → ℝ) (t : Cut) :
    |err X t| ≤ discrepancy linearLaw X := by
  unfold err
  rw [← cdf_linear (x01 t)]
  exact leftCDF_sub_le_discrepancy _ _ _

theorem err_one (X : Fin n → ℝ) (t : Cut) : |err X t| ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp only [err,leftCDF,Nat.cast_zero,div_zero,zero_sub,abs_neg,← cdf_linear (x01 t),
      abs_of_nonneg measureReal_nonneg]
    simp
  have := NeZero.mk hn
  exact (err_le X t).trans (kolmogorovSmirnovDist_le_one _ _)

theorem height_le (X : Fin n → ℝ) (t : Cut) : height X t ≤ 100 * err X t ^ 2 := by
  unfold height
  apply (div_le_iff₀ (by linarith [denom t] : 0 < x t * (1-x t))).mpr
  nlinarith [mul_le_mul_of_nonneg_left (denom t) (sq_nonneg (err X t))]

theorem height_pos (X : Fin n → ℝ) (t : Cut) : 0 ≤ height X t :=
  div_nonneg (sq_nonneg _) (by linarith [denom t])

theorem bounds (X : Fin n → ℝ) (t : Cut) :
    risk X t ∈ Icc (0:ℝ) 101 ∧ |gain X t| ≤ 103 := by
  have h : drift t ∈ Icc (0:ℝ) 1 := by
    unfold drift
    have hl := limits t
    exact ⟨by positivity, by nlinarith [hl.1,hl.2]⟩
  have he := abs_le.mp (err_one X t)
  have hm := abs_le.mp (err_one X mid)
  have h' : height X t ≤ 100 := by nlinarith [height_le X t,he.1,he.2]
  have := height_pos X t
  unfold risk gain
  rw [abs_le]
  exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩,by linarith [h.2],by linarith [h.1]⟩

theorem err_meas (t : Cut) : Measurable (fun X : Fin n → ℝ => err X t) := by
  unfold err leftCDF
  refine (Measurable.div_const (Finset.measurable_fun_sum _ fun i _ => ?_) _).sub_const _
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const)
    measurable_const measurable_const

theorem risk_meas (t : Cut) : Measurable (fun X : Fin n → ℝ => risk X t) :=
  measurable_const.add (((err_meas t).pow_const 2).div_const _)

theorem gain_meas (t : Cut) : Measurable (fun X : Fin n → ℝ => gain X t) :=
  (((err_meas mid).sub (err_meas t)).sub_const _).add (((err_meas t).pow_const 2).div_const _)

theorem profit_meas (q : ℝ) (t : Cut) :
    Measurable (fun X : Fin n → ℝ => profit q X t) :=
  measurable_const.mul ((gain_meas t).sub (measurable_const.mul (risk_meas t)))

theorem best_meas (n : ℕ) (q : ℝ) : Measurable (best n q) :=
  Measurable.iSup (profit_meas q)

theorem profit_bdd (q : ℝ) (X : Fin n → ℝ) (t : Cut) :
    |profit q X t| ≤ widthScale n ^ 2 * (103 + |q| *101) := by
  rw [profit,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (sq_nonneg _)
  rw [abs_mul,abs_of_nonneg (bounds X t).1.1]
  exact add_le_add (bounds X t).2 (mul_le_mul_of_nonneg_left (bounds X t).1.2 (abs_nonneg _))

theorem profit_le (q : ℝ) (X : Fin n → ℝ) (t : Cut) : profit q X t ≤ best n q X :=
  le_ciSup (show BddAbove (range (profit q X)) from
    ⟨_,forall_mem_range.mpr fun i => (le_abs_self _).trans (profit_bdd q X i)⟩) t

theorem best_int (n : ℕ) (q : ℝ) : Integrable (best n q) (samples n) := by
  refine (integrable_const (widthScale n ^ 2 * (103 + |q| *101))).mono'
    (best_meas n q).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(abs_le.mp (profit_bdd q X mid)).1.trans (profit_le q X mid),
    ciSup_le fun t => (abs_le.mp (profit_bdd q X t)).2⟩

def tol (n : ℕ) := 1/(1+widthScale n)

def Fits (T : (Fin n → ℝ) → Cut) : Prop :=
  Measurable T ∧ ∀ X, best n 0 X ≤ profit 0 X (T X) + tol n

theorem exists_fit (n : ℕ) : ∃ T : (Fin n → ℝ) → Cut, Fits T := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat Cut
  let P := fun (X : Fin n → ℝ) i => best n 0 X ≤ profit 0 X (e i) + tol n
  have hp : ∀ X, ∃ i, P X i := by
    intro X
    by_contra! h
    have h' : best n 0 X ≤ best n 0 X - tol n := by
      apply ciSup_le
      intro t
      obtain ⟨i,rfl⟩ := he t
      exact le_sub_iff_add_le.mpr (lt_of_not_ge (h i)).le
    have ht : 0 < tol n := by unfold tol widthScale; positivity
    linarith
  refine ⟨fun X => e (Nat.find (hp X)), ?_, fun X => Nat.find_spec (hp X)⟩
  exact (measurable_of_countable e).comp (measurable_find hp fun i =>
    measurableSet_le (best_meas n 0) ((profit_meas 0 (e i)).add_const _))

theorem selected_int {T : (Fin n → ℝ) → Cut} (ht : Measurable T)
    {f : (Fin n → ℝ) → Cut → ℝ} (hf : ∀ t, Measurable (fun X => f X t))
    {b : ℝ} (hb : ∀ X t, |f X t| ≤ b) :
    Integrable (fun X => f X (T X)) (samples n) := by
  have h : Measurable (fun p : Cut × (Fin n → ℝ) => f p.2 p.1) :=
    measurable_from_prod_countable_right hf
  exact (integrable_const b).mono' (h.comp (ht.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun X => by simpa using hb X (T X))

theorem disc_int (n : ℕ) [NeZero n] :
    Integrable (fun X => discrepancy linearLaw X ^ 2) (samples n) := by
  refine (integrable_const (1:ℝ)).mono'
    ((measurable_discrepancy linearLaw).pow_const 2).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hu : discrepancy linearLaw X ≤ 1 := kolmogorovSmirnovDist_le_one _ _
  nlinarith [(abs_nonneg _).trans (err_le X mid)]

theorem mp_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (h : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ a, g (f a) ∂μ) = ∫ b, g b ∂ν := by
  rw [← h.map_eq] at hg ⊢
  exact (integral_map h.measurable.aemeasurable hg).symm

theorem err_mean (hn : 0 < n) (t : Cut) :
    (∫ X, err X t ∂samples n) = 0 := by
  let I := (Iio (x t)).indicator (fun _ : ℝ => (1:ℝ))
  have hi : Integrable I linearLaw := (integrable_const _).indicator measurableSet_Iio
  have hp (i : Fin n) : MeasurePreserving (fun X => X i) (samples n) linearLaw :=
    measurePreserving_eval (fun _ : Fin n => linearLaw) i
  have hj (i : Fin n) : Integrable (fun X => I (X i)) (samples n) :=
    ((hp i).integrable_comp hi.aestronglyMeasurable).mpr hi
  change (∫ X, (∑ i, I (X i)) / (n:ℝ) - F (x t) ∂samples n) = 0
  rw [integral_sub ((integrable_finsetSum _ fun i _ => hj i).div_const _) (integrable_const _),
    integral_div, integral_finsetSum _ (fun i _ => hj i), integral_const, probReal_univ, one_smul]
  have he (i : Fin n) : (∫ X, I (X i) ∂samples n) = F (x t) := by
    rw [mp_int (hp i) hi.aestronglyMeasurable]
    unfold I
    rw [integral_indicator measurableSet_Iio, setIntegral_const,smul_eq_mul,mul_one,cdf_linear (x01 t)]
  simp_rw [he]
  simp [mul_div_cancel_left₀, Nat.ne_of_gt hn]

end OracleCount.HistogramAIC.Linear
