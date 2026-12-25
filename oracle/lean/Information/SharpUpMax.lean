module

public import Information.SharpUpClt
import Mathlib.Tactic

@[expose] public section

/-! # The mean maximum of N standard normal variables is √(2 log N) to leading order -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.Information
open SharpRisk

theorem emax_nonneg (ν : ℕ) : 0 ≤ emax ν := by
  have h := integral_mono (μ := gaussLaw) (nice_coord 0).int
    (top_integrable (X := fun g (i : Fin (ν+1)) => g i) fun i => (nice_coord i).int)
    (fun g => le_top (fun i : Fin (ν+1) => g i) 0)
  have h0 := coord_moment 0 1
  simp only [pow_one, integral_id_gaussianReal] at h0
  rw [h0] at h
  exact h

/-- Lower bound on the normal tail. -/
theorem tail_ge {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(t+1)^2/2)/3 ≤ (gaussianReal 0 1).real (Set.Ici t) := by
  have h1 : ∫ x in Set.Icc t (t+1), gaussianPDFReal 0 1 x = (gaussianReal 0 1).real (Set.Icc t (t+1)) := by
    rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg _ _ _
  refine le_trans ?_ (measureReal_mono (s₁ := Set.Icc t (t+1)) Set.Icc_subset_Ici_self)
  rw [← h1]
  have h2 : ∀ x ∈ Set.Icc t (t+1), Real.exp (-(t+1)^2/2)/3 ≤ gaussianPDFReal 0 1 x := fun x hx => by
    rw [gaussianPDFReal]
    have a : √(2*Real.pi*((1:ℝ≥0):ℝ)) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have := Real.pi_le_four; push_cast; linarith
    have b : (0:ℝ) < √(2*Real.pi*((1:ℝ≥0):ℝ)) := by have := Real.pi_pos; positivity
    have c : (1:ℝ)/3 ≤ (√(2*Real.pi*((1:ℝ≥0):ℝ)))⁻¹ := by
      rw [← one_div]; exact one_div_le_one_div_of_le b a
    have d : Real.exp (-(t+1)^2/2) ≤ Real.exp (-(x-0)^2/(2*((1:ℝ≥0):ℝ))) := by
      apply Real.exp_le_exp.mpr
      push_cast
      have := pow_le_pow_left₀ (ht.trans hx.1) hx.2 2
      linarith
    calc _ = (1/3) * Real.exp (-(t+1)^2/2) := by ring
      _ ≤ _ := mul_le_mul c d (Real.exp_pos _).le (by positivity)
  have h3 := setIntegral_mono_on (μ := volume) (s := Set.Icc t (t+1))
    (f := fun _ => Real.exp (-(t+1)^2/2)/3) (by simp)
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc h2
  simpa using h3

theorem top_prob {ν : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-((ν+1) * (Real.exp (-(t+1)^2/2)/3))) ≤
      gaussLaw.real {g : ℕ → ℝ | t ≤ top fun i : Fin (ν+1) => g i} := by
  have hm : Measurable fun g : ℕ → ℝ => top fun i : Fin (ν+1) => g i :=
    top_continuous.measurable.comp (by fun_prop)
  have hr : Measurable fun (g : ℕ → ℝ) (l : Fin (ν+1)) => g l := by fun_prop
  have hS : MeasurableSet {g : ℕ → ℝ | t ≤ top fun i : Fin (ν+1) => g i} := hm measurableSet_Ici
  have e : {g : ℕ → ℝ | t ≤ top fun i : Fin (ν+1) => g i}ᶜ =
      (fun (g : ℕ → ℝ) (l : Fin (ν+1)) => g l) ⁻¹' (Set.univ.pi fun _ => Set.Iio t) := by
    ext g; simp [top]
  have h1 : gaussLaw.real {g : ℕ → ℝ | t ≤ top fun i : Fin (ν+1) => g i}ᶜ =
      ((gaussianReal 0 1).real (Set.Iio t))^(ν+1) := by
    rw [e, Measure.real, ← Measure.map_apply hr (MeasurableSet.univ_pi fun _ => measurableSet_Iio),
      gaussLaw_fin, Measure.pi_pi]
    simp [Measure.real]
  have h2 := probReal_compl_eq_one_sub (μ := gaussLaw) hS
  have h3 : (gaussianReal 0 1).real (Set.Iio t) = 1 - (gaussianReal 0 1).real (Set.Ici t) := by
    rw [← probReal_compl_eq_one_sub measurableSet_Ici, Set.compl_Ici]
  have h4 := tail_ge ht
  have h5 : ((gaussianReal 0 1).real (Set.Iio t))^(ν+1) ≤
      Real.exp (-((ν+1) * (Real.exp (-(t+1)^2/2)/3))) := by
    have : (gaussianReal 0 1).real (Set.Iio t) ≤ Real.exp (-(Real.exp (-(t+1)^2/2)/3)) := by
      linarith [Real.add_one_le_exp (-(Real.exp (-(t+1)^2/2)/3))]
    refine (pow_le_pow_left₀ measureReal_nonneg this _).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  linarith

theorem emax_ge_prob (ν : ℕ) (t : ℝ) :
    t * gaussLaw.real {g : ℕ → ℝ | t ≤ top fun i : Fin (ν+1) => g i} - 1 ≤ emax ν := by
  have hm : Measurable fun g : ℕ → ℝ => top fun i : Fin (ν+1) => g i :=
    top_continuous.measurable.comp (by fun_prop)
  let S := {g : ℕ → ℝ | t ≤ top fun i : Fin (ν+1) => g i}
  have hS : MeasurableSet S := hm measurableSet_Ici
  have n0 : Integrable (fun g : ℕ → ℝ => g 0 ^ 2) gaussLaw := ((nice_coord 0).pow 2).int
  have i1 : Integrable (S.indicator fun _ => t) gaussLaw := (integrable_const t).indicator hS
  have i2 : Integrable (fun g : ℕ → ℝ => (1 + g 0 ^ 2)/2) gaussLaw :=
    ((integrable_const 1).add n0).div_const 2
  have h := integral_mono (μ := gaussLaw) (i1.sub i2)
    (top_integrable (X := fun g (i : Fin (ν+1)) => g i) fun i => (nice_coord i).int)
    (fun g => by
      have h1 := le_top (fun i : Fin (ν+1) => g i) 0
      simp only [Fin.val_zero] at h1
      have h2 : -((1 + g 0 ^ 2)/2) ≤ g 0 := by nlinarith [sq_nonneg (g 0 + 1)]
      by_cases hg : g ∈ S
      · have : t ≤ top fun i : Fin (ν+1) => g i := hg
        simp only [Pi.sub_apply, Set.indicator_of_mem hg]
        nlinarith [sq_nonneg (g 0)]
      · simp only [Pi.sub_apply, Set.indicator_of_notMem hg]
        linarith)
  rw [integral_sub' i1 i2, integral_indicator hS, setIntegral_const, integral_div,
    integral_add (integrable_const _) n0, coord_moment, mom_two] at h
  simp only [smul_eq_mul, integral_const, probReal_univ, one_mul] at h
  unfold emax
  linarith

/-- The mean maximum is √(2 log N) to leading order. -/
theorem emax_ge {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C, 0 ≤ C ∧ ∀ ν : ℕ, (1-ε) * √(2 * Real.log (ν+1)) - C ≤ emax ν := by
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  -- the exponent tends to infinity
  have hlim : Tendsto (fun a : ℝ => a*(δ*(2-δ)/2*a - (1-δ)) - 1/2) atTop atTop := by
    apply tendsto_atTop_add_const_right
    refine tendsto_id.atTop_mul_atTop₀ ?_
    refine tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ?_)
    have : 0 < 2-δ := by simp only [δ]; linarith
    positivity
  have h1 : Tendsto (fun a : ℝ => Real.exp (-(Real.exp (a*(δ*(2-δ)/2*a - (1-δ)) - 1/2)/3))) atTop
      (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_exp_atTop.comp hlim).atTop_div_const (by norm_num))
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h1.eventually_lt_const hδ)
  refine ⟨max A 0 + 1, by positivity, fun ν => ?_⟩
  set a := √(2 * Real.log (ν+1)) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  rcases le_or_gt a (max A 0) with h | h
  · have := emax_nonneg ν
    nlinarith
  · have ha1 := hA a ((le_max_left _ _).trans h.le)
    have hlog : 0 ≤ Real.log (ν+1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg ν : (0:ℝ) ≤ ν)])
    have hsq : a^2 = 2*Real.log (ν+1) := Real.sq_sqrt (by positivity)
    have ht : 0 ≤ (1-δ)*a := mul_nonneg (by simp only [δ]; linarith) ha0
    have hp := top_prob (ν := ν) ht
    have he := emax_ge_prob ν ((1-δ)*a)
    have e : (ν+1) * (Real.exp (-((1-δ)*a+1)^2/2)/3) =
        Real.exp (a*(δ*(2-δ)/2*a - (1-δ)) - 1/2)/3 := by
      have hn : ((ν:ℝ)+1) = Real.exp (a^2/2) := by
        rw [hsq, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (by positivity)]
      rw [hn, ← mul_div_assoc, ← Real.exp_add]
      congr 2; ring
    rw [e] at hp
    have h3 : (1-δ)*a*(1-δ) ≤ (1-δ)*a*gaussLaw.real
        {g : ℕ → ℝ | (1-δ)*a ≤ top fun i : Fin (ν+1) => g i} :=
      mul_le_mul_of_nonneg_left (by linarith) ht
    have h4 : (1-ε)*a ≤ (1-δ)*a*(1-δ) := by
      have : (1-δ)*(1-δ) = 1-ε+δ^2 := by simp only [δ]; ring
      nlinarith [mul_nonneg ha0 (sq_nonneg δ)]
    linarith [le_max_right A 0]

end OracleCount.Information
