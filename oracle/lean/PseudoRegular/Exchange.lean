module

public import PseudoRegular.StageG
public import PseudoRegular.StageH
public import Information.SharpRate
public import HaarRisk.HighInformation
import Mathlib.Tactic

/-! # The exchange rate between runs and nats

A limit on the number of runs, l n^(1/3), is compared with a limit on the information about the sample,
r n^(1/3) nats. With r = (3/4) l log(1/l) both save the same to first order as l tends to zero. With
r = l log l both are above the least loss by the same order as l tends to infinity. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Information SharpRisk Budget Tolerance

variable {f : ℝ → ℝ}

/-- The nats that are worth l runs when l is small. -/
def smallNats (l : ℝ) : ℝ := 3/4 * (l * log (1/l))

theorem limitingC_eq (f : ℝ → ℝ) : limitingC f = baseline f := rfl

theorem smallB_eq (f : ℝ → ℝ) (h : ∀ x, 0 ≤ f x ∨ x ∉ Icc (0:ℝ) 1) : smallB f = J1 f := by
  rw [smallB, J1, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have h0 : 0 ≤ f x := (h x).resolve_right fun h => h (Ioc_subset_Icc_self hx)
  simp only [smallWeight, runWeight]
  rw [mul_rpow h0 (abs_nonneg _), ← mul_assoc]
  congr 1
  rcases h0.eq_or_lt with h | h
  · rw [← h]; norm_num
  · nth_rewrite 1 [← rpow_one (f x)]
    rw [← rpow_add h]; norm_num

theorem smallNats_zero : Tendsto smallNats (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [zero_mul] at h
    have h2 := h.const_mul (-(3/4))
    rw [mul_zero] at h2
    refine h2.congr fun l => ?_
    rw [smallNats, one_div, log_inv]; ring
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
    have : 0 < log (1/l) := log_pos (by rw [lt_div_iff₀ hl.1]; linarith [hl.2])
    have := hl.1
    unfold smallNats
    simp only [mem_Ioi]; positivity

/-- **Few runs.** Let f be a density in H¹[0,1] that is not uniform. As l ↓ 0, the saving from l n^(1/3)
runs and the saving from (3/4) l log(1/l) n^(1/3) nats have ratio tending to one, for all descriptions
and for menus. -/
theorem exchange_small (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => (baseline f - D f (smallNats l)) / (baseline f - capG f l)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun l => (baseline f - Dmenu f (smallNats l)) / (baseline f - capG f l)) (𝓝[>] 0) (𝓝 1) := by
  have hB : smallB f = J1 f := smallB_eq f fun x => by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · exact Or.inl (h.nonneg x hx)
    · exact Or.inr hx
  have hJ : 0 < J1 f := hB ▸ smallB_pos h hne
  have hK : 8/9*classicalK*(3/4) = binRate := by
    unfold classicalK binRate; field_simp; norm_num
  have hc : 0 < 8/9*classicalK*J1 f := mul_pos (mul_pos (by norm_num) classicalK_pos) hJ
  have main {G : ℝ → ℝ} (hG : Tendsto (fun r => (baseline f - G r)/√r) (𝓝[>] 0) (𝓝 √(8/9*classicalK*J1 f))) :
      Tendsto (fun l => (baseline f - G (smallNats l)) / (baseline f - capG f l)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := ((hG.comp smallNats_zero).div_const √(8/9*classicalK*J1 f)).div
      (small_budget_saving h hne) one_ne_zero
    rw [div_self (sqrt_pos.mpr hc).ne', div_one] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, smallNats_zero.eventually self_mem_nhdsWithin] with l hl hs
    have hs' : 0 < smallNats l := hs
    have e : √(binRate*smallB f*l*log (1/l)) = √(smallNats l) * √(8/9*classicalK*J1 f) := by
      rw [← sqrt_mul hs'.le, hB, ← hK]; congr 1; unfold smallNats; ring
    have p : 0 < √(smallNats l) * √(8/9*classicalK*J1 f) := mul_pos (sqrt_pos.mpr hs') (sqrt_pos.mpr hc)
    simp only [Pi.div_apply, Function.comp]
    rw [limitingC_eq, e, div_div (baseline f - G _), div_div_div_cancel_right₀ p.ne']
  obtain ⟨h1, h2⟩ := sharp_rate h
  exact ⟨main h1, main h2⟩

theorem log_ratio : Tendsto (fun l : ℝ => l * (log (l * log l) / (l * log l))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_id_atTop).tendsto_div_nhds_zero
  have h2 := (h1.comp tendsto_log_atTop).const_add 1
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with l hl
  have hp := log_pos hl
  simp only [Function.comp]
  rw [log_mul (by linarith) hp.ne']; field_simp

/-- **Many runs.** There are constants 0 < c ≤ K such that for every density in H¹[0,1] that is not
uniform and has I₅ < ∞ the following holds for all large l. The excess of the loss over its least value
with l log l n^(1/3) nats lies between c and K times the excess with l n^(1/3) runs, for all
descriptions and for menus. -/
theorem exchange_large : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ f : ℝ → ℝ, H1Density f →
    (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → budgetQ f ≠ ⊤ → ∀ᶠ l : ℝ in atTop,
      0 < capG f l - oracleC f ∧
      c * (capG f l - oracleC f) ≤ D f (l * log l) - oracleC f ∧
      D f (l * log l) ≤ Dmenu f (l * log l) ∧
      Dmenu f (l * log l) - oracleC f ≤ K * (capG f l - oracleC f) := by
  obtain ⟨c, K, hc, hK, H⟩ := HaarRisk.high_information
  have ha : 0 < (5:ℝ)^5/6^6*cU^6 := by
    have : 0 < cU := by linarith [cP_law.pos, cU_strict.1]
    positivity
  set a := (5:ℝ)^5/6^6*cU^6 with ha'
  refine ⟨c/(4*a), 4*K/a, by positivity, by positivity, fun f h hne hQ => ?_⟩
  have hq : 0 < (budgetQ f).toReal := ENNReal.toReal_pos (HaarRisk.budgetQ_ne_zero h hne) hQ
  set q := (budgetQ f).toReal^6 with hq'
  have q0 : 0 < q := by positivity
  have hr := (stageH_large_budget h hne hQ).1
  have ht : Tendsto (fun l : ℝ => l * log l) atTop atTop := tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop
  have hl := log_ratio.pow 5
  rw [one_pow] at hl
  filter_upwards [ht.eventually (H f h hne hQ), hr.eventually (Ioo_mem_nhds
      (show a*q/2 < a*q by linarith [mul_pos ha q0]) (show a*q < 2*(a*q) by linarith [mul_pos ha q0])),
    hl.eventually (Ioo_mem_nhds (show (1/2:ℝ) < 1 by norm_num) (show (1:ℝ) < 2 by norm_num)),
    eventually_gt_atTop 1] with l ⟨_, h1, h2, h3, _⟩ h4 h5 l1
  have l5 : 0 < l^5 := by positivity
  rw [mul_pow] at h5
  set g := (log (l*log l)/(l*log l))^5
  set e := capG f l - oracleC f
  have hC : sharpC * J f = oracleC f := rfl
  rw [hC] at h1 h3
  have e0 : 0 < e := by
    have := (div_pos (mul_pos ha q0) two_pos).trans h4.1
    exact (mul_pos_iff_of_pos_left l5).mp this
  refine ⟨e0, ?_, h2, ?_⟩
  · refine le_trans ?_ (show c*(q*g) ≤ _ by linarith)
    refine le_of_mul_le_mul_left ?_ l5
    calc l^5*(c/(4*a)*e) = c/(4*a)*(l^5*e) := by ring
      _ ≤ c/(4*a)*(2*(a*q)) := mul_le_mul_of_nonneg_left h4.2.le (by positivity)
      _ = c*q*(1/2) := by field_simp; ring
      _ ≤ c*q*(l^5*g) := by gcongr; exact h5.1.le
      _ = _ := by ring
  · refine le_trans (show _ ≤ K*(q*g) by linarith) ?_
    refine le_of_mul_le_mul_left ?_ l5
    calc l^5*(K*(q*g)) = K*q*(l^5*g) := by ring
      _ ≤ K*q*2 := by gcongr; exact h5.2.le
      _ = 4*K/a*(a*q/2) := by field_simp; ring
      _ ≤ 4*K/a*(l^5*e) := by gcongr; exact h4.1.le
      _ = _ := by ring

end OracleCount.PseudoRegular
