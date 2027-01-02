module

public import PseudoRegular.LogMenu
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk ProbabilityTheory

private theorem tail_lower {r : ℝ} (hr : 0 ≤ r) :
    (√(2*π))⁻¹ * exp (-((r+1)^2)/2) ≤ (gaussianReal 0 1).real (Ici r) := by
  refine le_trans ?_ (measureReal_mono (show Icc r (r+1) ⊆ Ici r from Icc_subset_Ici_self))
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero]
  set c := (√(2*π))⁻¹ * exp (-((r+1)^2)/2)
  have h : (∫ _ in Icc r (r+1), c) ≤ ∫ y in Icc r (r+1), gaussianPDFReal 0 1 y := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc ?_
    intro y hy
    simp only [c,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    gcongr
    · exact hr.trans hy.1
    · exact hy.2
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul,
    show r+1-r = 1 by ring,one_mul] at h
  rw [ENNReal.toReal_ofReal ((show 0 ≤ c by unfold c; positivity).trans h)]
  exact h

private def miss (n : ℕ) (r : ℝ) : Set (ℕ → ℝ) := {g | ∀ i : Fin n, g i < r}

private theorem miss_meas (n : ℕ) (r : ℝ) : MeasurableSet (miss n r) := by
  rw [miss,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) (by fun_prop)

theorem normal_miss_bound (n : ℕ) (r : ℝ) :
    gaussLaw.real {g | ∀ i : Fin n, g i < r} *
      (1 + n * (gaussianReal 0 1).real (Ici r)) ≤ 1 := by
  let p := (gaussianReal 0 1).real (Ici r)
  have h : gaussLaw.real (miss n r) = (1-p)^n := by
    have he : miss n r = (fun g : ℕ → ℝ => fun i : Fin n => g i) ⁻¹'
        (univ.pi fun _ : Fin n => Iio r) := by ext; simp [miss]
    rw [he,measureReal_def,← Measure.map_apply (by fun_prop : Measurable (fun g : ℕ → ℝ => fun i : Fin n => g i)) (.univ_pi (fun _ => measurableSet_Iio)),
      gaussLaw_fin,Measure.pi_pi]
    have hp : (gaussianReal 0 1).real (Iio r) = 1-p := by
      rw [← compl_Ici, measureReal_compl measurableSet_Ici,probReal_univ]
    simp [← hp,measureReal_def]
  change gaussLaw.real (miss n r) * (1+n*p) ≤ 1
  have hp : 0 ≤ p := measureReal_nonneg
  have hp' : p ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rw [h]
  refine (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ p) n)
    (pow_nonneg (by linarith) n)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by nlinarith) (by nlinarith)


/-- Number of candidate counts searched in the one-sided window. -/
def menuSize (H : ℝ) := ⌊H ^ (3/4:ℝ)⌋₊

private theorem miss_small {a : ℝ} (ha : 0 < a) (ha' : a < 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, gaussLaw.real (miss (menuSize H) (a*√(3/2*log H)-1)) ≤ ε := by
  let d := a^2*(3/4)
  have hd : 0 < 3/4 - d := by unfold d; nlinarith
  have ht := (tendsto_rpow_atTop hd).const_mul_atTop
    (show 0 < ε * (√(2*π))⁻¹ / 2 by positivity)
  have hs := (tendsto_sqrt_atTop.comp (tendsto_log_atTop.const_mul_atTop
    (show (0:ℝ) < 3/2 by norm_num))).const_mul_atTop ha
  filter_upwards [ht.eventually (eventually_ge_atTop 1),hs.eventually (eventually_ge_atTop 1),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 1] with H h1 h2 h3 h4
  have hH : 0 < H := by linarith
  let r := a*√(3/2*log H)-1
  have hr : 0 ≤ r := sub_nonneg.mpr h2
  have hp := tail_lower hr
  have hl := log_pos h4
  rw [show -((r+1)^2)/2 = -(log H*d) by
    unfold r d; rw [sub_add_cancel,mul_pow,Real.sq_sqrt (by positivity)]; ring,
    exp_neg,← rpow_def_of_pos hH] at hp
  have hn : H^(3/4:ℝ)/2 ≤ menuSize H := by
    unfold menuSize
    linarith [Nat.lt_floor_add_one (H^(3/4:ℝ))]
  change 1 ≤ ε * (√(2*π))⁻¹ / 2 * H^(3/4-d) at h1
  rw [rpow_sub hH] at h1
  have hb : 1 ≤ ε * (1 + menuSize H * (gaussianReal 0 1).real (Ici r)) := by
    apply h1.trans
    calc
      _ = ε * (H^(3/4:ℝ)/2 * ((√(2*π))⁻¹ * (H^d)⁻¹)) := by ring
      _ ≤ ε * (menuSize H * (gaussianReal 0 1).real (Ici r)) := by gcongr
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_right ((normal_miss_bound (menuSize H) r).trans hb)
    (by have : 0 ≤ (gaussianReal 0 1).real (Ici r) := measureReal_nonneg; positivity)

private theorem witness (n : ℕ) (hn : 0 < n) (r : ℝ) :
    ∃ Z : (ℕ → ℝ) → ℝ, Integrable Z gaussLaw ∧
      (1-gaussLaw.real (miss n r))*r - 2 = (∫ g, Z g ∂gaussLaw) ∧
      ∀ g, ∃ i : Fin n, Z g ≤ g i := by
  let S := (miss n r)ᶜ
  have hm : MeasurableSet S := (miss_meas n r).compl
  have hi : Integrable (fun g : ℕ → ℝ => g 0 ^ 2) gaussLaw := by
    simpa using gaussLaw_sum_sq_integrable {0}
  have hv : (∫ g, g 0 ^ 2 ∂gaussLaw) = 1 := by simpa using gaussLaw_sum_sq {0}
  refine ⟨fun g => S.indicator (fun _ => r) g - (1 + g 0 ^ 2), ((integrable_const r).indicator hm).sub ((integrable_const (1:ℝ)).add hi), ?_, ?_⟩
  · rw [integral_sub ((integrable_const r).indicator hm) (show Integrable (fun g => 1 + g 0 ^ 2) gaussLaw from (integrable_const (1:ℝ)).add hi),
      integral_indicator_const _ hm, integral_add (integrable_const _) hi,hv,integral_const,
      show gaussLaw.real S = _ from measureReal_compl (miss_meas n r),probReal_univ,smul_eq_mul]
    norm_num
  intro g
  by_cases h : g ∈ S
  · have hx : ¬ ∀ i : Fin n, g i < r := h
    push Not at hx
    obtain ⟨i,hi'⟩ := hx
    refine ⟨i, ?_⟩
    simp only [indicator_of_mem h]
    nlinarith [sq_nonneg (g 0)]
  refine ⟨⟨0,hn⟩, ?_⟩
  simp only [indicator_of_notMem h]
  nlinarith [sq_nonneg (g 0 + 1/2)]


theorem menuSize_pos {H : ℝ} (h : 1 ≤ H) : 0 < menuSize H :=
  Nat.floor_pos.mpr (Real.one_le_rpow h (by norm_num))

/-- Sharp leading lower bound for the independent normal benchmark. The
integrable witness is dominated pointwise by the largest of the first N draws. -/
theorem normal_menu {b : ℝ} (hb : b < 1) :
    ∀ᶠ H : ℝ in atTop, ∃ Z : (ℕ → ℝ) → ℝ, Integrable Z gaussLaw ∧
      b*√(3/2*log H) ≤ (∫ g, Z g ∂gaussLaw) ∧
      ∀ g, ∃ i : Fin (menuSize H), Z g ≤ g i := by
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hb zero_lt_one)
  obtain ⟨hab,ha0⟩ := max_lt_iff.mp ha
  let ε := (a-b)/(2*a)
  have he : 0 < ε := div_pos (sub_pos.mpr hab) (by positivity)
  have hd : 0 < (1-ε)*a-b := by
    unfold ε
    field_simp
    nlinarith
  have hs := (tendsto_sqrt_atTop.comp (tendsto_log_atTop.const_mul_atTop
    (show (0:ℝ) < 3/2 by norm_num))).const_mul_atTop hd
  filter_upwards [miss_small ha0 ha' he, hs.eventually (eventually_ge_atTop 3),
    eventually_gt_atTop 1] with H hm hs' hH
  obtain ⟨Z,hZ,hv,hg⟩ := witness _ (menuSize_pos hH.le) (a*√(3/2*log H)-1)
  refine ⟨Z,hZ,?_,hg⟩
  rw [← hv]
  change 3 ≤ ((1-ε)*a-b)*√(3/2*log H) at hs'
  have hp := mul_le_mul_of_nonneg_right hm (show 0 ≤ a*√(3/2*log H) by positivity)
  linarith [show 0 ≤ gaussLaw.real (miss (menuSize H) (a*√(3/2*log H)-1)) from measureReal_nonneg]

end OracleCount.PseudoRegular
