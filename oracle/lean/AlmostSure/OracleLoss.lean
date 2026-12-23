module

public import AlmostSure.Concentrate
public import AlmostSure.Measurable
public import AlmostSure.OracleBlocks
public import AlmostSure.RegProb
public import SharpRisk.Main
import Mathlib.Tactic

/-! # The sharp oracle loss, almost surely (Theorem 3 (a))

The oracle loss is close to a sum of block values, which is close to a number c_n. The limit of c_n
follows from the limit of the mean. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {n : ℕ}

/-- The regular event has high probability, also if f is a density on [0,1] only. -/
theorem reg_sample (h : H1Density f) : Sure f fun n X => RegSample f n (draw n X) := by
  obtain ⟨C, hC⟩ := reg_sure h.dens
  refine ⟨C, hC.mono fun n ⟨E, h1, h2, h3⟩ => ⟨E, h1, ?_, fun X hX l r hl hr hlr => ?_⟩⟩
  · rwa [sampleLaw, h.law_ext] at h2
  · have h4 := h3 X hX l r hl hr hlr
    have h5 : 0 ≤ (n:ℝ)^(-(1/3):ℝ) := by positivity
    rwa [prim_ext ⟨by linarith, hr⟩, prim_ext ⟨hl, by linarith⟩] at h4

/-- Lemma 4 for the blocks at sample size n. -/
theorem val_zero_sure (h : H1Density f) : Sure f fun n X => ∀ J < blockNum n,
    |val (ext f) n 0 noCount (blockNum n) (ends n) J (draw n X)| ≤ 4 * blockBound f n J := by
  refine (reg_sample h).mono ?_
  filter_upwards [ends_eventually, eventually_gt_atTop 0] with n hz hn X hR J hJ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv : 0 < (n:ℝ)^(-(1/3):ℝ) := by positivity
  have hz' : IsBlocks (blockNum n) (ends n) ((n:ℝ)^(-(1/3):ℝ)) :=
    ⟨hz.pos, hz.zero, hz.one, fun J hJ => by linarith [hz.gap J hJ]⟩
  obtain ⟨h1, h2⟩ := val_zero_le h.dens hn hz' hv (RegAt.ext hv.le hR) hJ
  rw [abs_of_nonneg h1]
  refine h2.trans ?_
  have hK : (0:ℝ) < blockNum n := by exact_mod_cast hz.pos
  have h3 : (∫ x in ends n J..ends n (J+1), (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2) =
      blockEnergy f n J := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le (ends_mono n J.le_succ)] at hx
    rw [indicator_of_mem (⟨(ends_nonneg n J).trans_lt hx.1, hx.2.trans (ends_le_one hJ)⟩ :
      x ∈ Ioc (0:ℝ) 1)]
  have h4 : (ends n (J+1) - ends n J) / (n:ℝ)^(-(1/3):ℝ) = (n:ℝ)^(1/3:ℝ) / blockNum n := by
    rw [Real.rpow_neg hn'.le]; simp only [ends]; push_cast; field_simp; ring
  rw [h3, h4, mul_assoc 4, mul_sq_third hn]
  have h5 : 0 ≤ (n:ℝ)^(1/75:ℝ) * ((n:ℝ)^(1/3:ℝ) / blockNum n) := by positivity
  calc _ ≤ 4 * ((n:ℝ)^(1/75:ℝ) * ((n:ℝ)^(1/3:ℝ) / blockNum n)) +
        4 * (n:ℝ)^(1/3:ℝ) * blockEnergy f n J := by linarith
    _ = _ := by unfold blockBound blockEnergy; ring

/-- The oracle loss is close to a number c_n. -/
theorem oracle_near (h : H1Density f) : ∃ c : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
    |n * oracleLoss f X - c n| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨c, hc⟩ := concentrate h (Y := fun n J => val (ext f) n 0 noCount (blockNum n) (ends n) J)
    (C := 4) (by
      filter_upwards [ends_eventually, eventually_gt_atTop 0] with n hz hn J hJ
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      exact val_measurable h.dens.cont hz (by positivity) hn le_rfl hJ (IsCount.zero _ _))
    (val_zero_sure h)
  obtain ⟨ρ, h1, h2⟩ := oracle_blocks h
  refine ⟨c, fun ε hε => (Sure.and (reg_sample h) (hc (ε/2) (half_pos hε))).mono ?_⟩
  filter_upwards [h2, h1.eventually_le_const (half_pos hε)] with n h3 h4 X ⟨h5, h6⟩
  have h7 := (h3 X h5).trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  rw [abs_le] at *
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

/-- The oracle loss is bounded, from the partition with one bin. -/
theorem oracle_bdd (h : H1Density f) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ X : Fin n → ℝ,
    oracleLoss f X ≤ D := by
  have hc := h.dens.cont
  have hi : IntervalIntegrable (fun x => ext f x ^ 2) volume 0 1 :=
    (hc.pow 2).intervalIntegrable _ _
  have h0 : 0 ≤ ∫ x in (0:ℝ)..1, ext f x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ⟨2 * (∫ x in (0:ℝ)..1, ext f x ^ 2) + 2, by positivity, fun n hn X => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hB : FreePartition {((0:ℝ),(1:ℝ))} := PartOn.free.mp (.single one_pos)
  rw [← oracleLoss_ext]
  refine (oracleLoss_le _ X hB).trans (le_of_mul_le_mul_left ?_ hn')
  rw [← cost_eq hc hn X hB, Finset.sum_singleton, binCost]
  refine mul_le_mul_of_nonneg_left ?_ hn'.le
  set r := (cnt (draw n X) 0 1 : ℝ) / (n * (1 - 0)) with hr
  have h1 : 0 ≤ r := by rw [hr, sub_zero]; positivity
  have h2 : r ≤ 1 := by
    rw [hr, sub_zero, mul_one, div_le_one hn']; exact_mod_cast cnt_le (draw n X) 0 1
  calc (∫ x in (0:ℝ)..1, (ext f x - r)^2) ≤ ∫ x in (0:ℝ)..1, (2 * ext f x ^ 2 + 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (((hc.sub continuous_const).pow 2).intervalIntegrable _ _)
          ((hi.const_mul 2).add intervalIntegrable_const) fun x _ => ?_
        nlinarith [sq_nonneg (ext f x + r)]
    _ = _ := by
        rw [intervalIntegral.integral_add (hi.const_mul 2) intervalIntegrable_const,
          intervalIntegral.integral_const_mul]
        simp

/-- The number c_n is close to the mean. -/
theorem mean_near (h : H1Density f) {c : ℕ → ℝ} (hc : ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
    |n * oracleLoss f X - c n| ≤ ε * (n:ℝ)^(1/3:ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |n * (∫ X, oracleLoss f X ∂sampleLaw f n) - c n| ≤
      2 * ε * (n:ℝ)^(1/3:ℝ) := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  obtain ⟨D, hD0, hD⟩ := oracle_bdd h
  obtain ⟨C, hC⟩ := hc ε hε
  have t1 : Tendsto (fun n : ℕ => (2*D+ε) * |C| / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun n : ℕ => C / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hC, t1.eventually_le_const hε, t2.eventually_lt_const one_pos,
    eventually_gt_atTop 0] with n ⟨E, h1, h2, h3⟩ h4 h5 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hn1 (by norm_num)
  have hTn : T ≤ n := by
    calc T ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  -- the event is not empty, so c_n is bounded
  have hZ (X : Fin n → ℝ) : 0 ≤ n * oracleLoss f X ∧ n * oracleLoss f X ≤ n * D :=
    ⟨mul_nonneg hn'.le (oracleLoss_nonneg f X), mul_le_mul_of_nonneg_left (hD n hn X) hn'.le⟩
  have hne : E.Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty.mp hE, compl_empty, probReal_univ] at h2
    linarith
  obtain ⟨X₀, hX₀⟩ := hne
  have hcn : |c n| ≤ n * D + ε * T := by
    have := abs_le.mp (h3 X₀ hX₀)
    have h6 := hZ X₀
    rw [abs_le]; constructor <;> linarith [this.1, this.2, h6.1, h6.2]
  have hb (X : Fin n → ℝ) : |n * oracleLoss f X - c n| ≤
      ε * T + Eᶜ.indicator (fun _ => 2 * (n * D) + ε * T) X := by
    by_cases hX : X ∈ E
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hX), add_zero]; exact h3 X hX
    · rw [indicator_of_mem hX]
      have h6 := hZ X
      have h7 := abs_le.mp hcn
      have h8 : 0 ≤ ε * T := by positivity
      rw [abs_le]; constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  have hi : Integrable (fun X => oracleLoss f X) (sampleLaw f n) :=
    Integrable.of_bound (measurable_oracleLoss h n).aestronglyMeasurable D
      (Eventually.of_forall fun X => by
        rw [Real.norm_of_nonneg (oracleLoss_nonneg f X)]; exact hD n hn X)
  have hi2 : Integrable (Eᶜ.indicator fun _ : Fin n → ℝ => 2 * (n * D) + ε * T) (sampleLaw f n) :=
    (integrable_const _).indicator h1.compl
  have h9 : n * (∫ X, oracleLoss f X ∂sampleLaw f n) - c n =
      ∫ X, (n * oracleLoss f X - c n) ∂sampleLaw f n := by
    rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul]; simp
  rw [h9]
  refine (abs_integral_le_integral_abs).trans ((integral_mono ((hi.const_mul _).sub
    (integrable_const _)).abs ((integrable_const _).add hi2) hb).trans ?_)
  rw [integral_add' (integrable_const _) hi2, integral_indicator h1.compl, setIntegral_const,
    smul_eq_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h10 : (sampleLaw f n).real Eᶜ * (2 * (n * D) + ε * T) ≤ ε := by
    refine le_trans ?_ h4
    calc _ ≤ |C| / (n:ℝ)^2 * ((2*D+ε) * n) := by
          refine mul_le_mul (h2.trans (by gcongr; exact le_abs_self C)) ?_ (by positivity)
            (by positivity)
          nlinarith
      _ = _ := by field_simp
  nlinarith

/-- **Theorem 3 (a).** The sharp oracle loss, almost surely. -/
theorem oracle_loss_ae (h : H1Density f) : ∀ᵐ ω ∂seqLaw f,
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * oracleLoss f (first n ω)) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  obtain ⟨c, hc⟩ := oracle_near h
  have hpow {n : ℕ} (hn : 0 < n) : (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) = n := by
    rw [← Real.rpow_add (by exact_mod_cast hn)]; norm_num
  -- from n L to n^(2/3) L
  have hdiv {n : ℕ} (hn : 0 < n) {L ε : ℝ} (h1 : |n * L - c n| ≤ ε * (n:ℝ)^(1/3:ℝ)) :
      |(n:ℝ)^(2/3:ℝ) * L - c n / (n:ℝ)^(1/3:ℝ)| ≤ ε := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
    have h2 : (n:ℝ)^(2/3:ℝ) * L - c n / (n:ℝ)^(1/3:ℝ) = (n * L - c n) / (n:ℝ)^(1/3:ℝ) := by
      rw [sub_div]; congr 1
      rw [eq_div_iff hT.ne', mul_right_comm, hpow hn]
    rwa [h2, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  -- the limit of c_n
  have hlim : Tendsto (fun n : ℕ => c n / (n:ℝ)^(1/3:ℝ)) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (∫ X, oracleLoss f X ∂sampleLaw f n) -
        c n / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [mean_near h hc (ε := ε/4) (by positivity), eventually_gt_atTop 0] with n h2 hn
      rw [Real.dist_eq, sub_zero]
      linarith [hdiv hn h2]
    simpa using (oracle_tendsto h).sub h1
  have hall : ∀ᵐ ω ∂seqLaw f, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      |n * oracleLoss f (first n ω) - c n| ≤ 1/((k:ℝ)+1) * (n:ℝ)^(1/3:ℝ) :=
    ae_all_iff.mpr fun k => Sure.ae h (hc (1/((k:ℝ)+1)) (by positivity))
  filter_upwards [hall] with ω hω
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * oracleLoss f (first n ω) -
      c n / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hω k, eventually_gt_atTop 0] with n h2 hn
    rw [Real.dist_eq, sub_zero]
    exact (hdiv hn h2).trans_lt hk
  simpa using h1.add hlim

end OracleCount.AlmostSure
