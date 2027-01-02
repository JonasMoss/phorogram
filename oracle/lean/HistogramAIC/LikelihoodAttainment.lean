module
public import HistogramAIC.LikelihoodFloor
public import SharpRisk.Positive
import Mathlib.Tactic

/-! A lower rate for the likelihood count oracle, and attainment by
the pilot without added price. See oracle/notes/likelihood-count.md,
"A lower bound for hindsight". -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search
open GeneralPilot

theorem capped_comparison {w d R : ℝ} (hr : 1 ≤ R) (hd : 0 ≤ d)
    (h : w ≤ 2*R^2) (h' : w ≤ 4 + 4*(2*d+6)*d) :
    w ≤ 4 + 32*R*d := by
  rcases le_total d R with h1|h1
  · nlinarith [mul_le_mul_of_nonneg_right h1 hd, mul_le_mul_of_nonneg_right hr hd]
  · nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ R by linarith)]

theorem witness_bound {n : ℕ} [NeZero n] (p : ℕ → ℝ) {R : ℝ} (hr : 1 ≤ R)
    {W : Sample n → ℝ} (hi : Integrable W (iid n))
    (hw : ∀ᵐ X ∂iid n, W X ≤ 2*R^2 ∧ W X ≤ n * oracleLoss density X) :
    (∫ X, W X ∂iid n) ≤ 4 + 32*R*(n*hindsight p n) := by
  let b := atIndex p (best p n)
  have hm : Measurable (logRatio b) :=
    pick (a := fun z : Sample n × ℝ => best p n z.1)
      (f := fun z i => logRatio (entry p i.val) z)
      ((meas_best p).comp measurable_fst) (fun i => meas_log p i.val)
  have hl := loss_int b hm
  have ha : ∀ᵐ X ∂iid n, W X ≤ 4 + (32*R*n)*loss b X := by
    filter_upwards [hw, linearLaw_pi_interior n, pi_ae_injective (μ := linearLaw) n]
      with X h hx hinj
    obtain ⟨B,hB,hg⟩ := entry_bound hx hinj p (best p n X).val
    have hd : 0 ≤ (n:ℝ)*loss b X :=
      mul_nonneg (Nat.cast_nonneg _) ((b X).bins.kl_pos _)
    rw [mul_assoc (32*R)]
    exact capped_comparison hr hd h.1 (h.2.trans
      ((mul_le_mul_of_nonneg_left (oracleLoss_le density X hB) (Nat.cast_nonneg n)).trans hg))
  have hs : Integrable (fun X => 4 + (32*R*n)*loss b X) (iid n) :=
    (integrable_const _).add (hl.const_mul _)
  have hu := integral_mono_ae hi hs ha
  rw [integral_add (integrable_const _) (hl.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul, mul_assoc (32*R)] at hu
  exact hu

/-- A bounded lower witness for the squared-loss oracle suffices. -/
theorem rate_of_witness (p : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hw : ∀ᶠ n : ℕ in atTop, ∃ W : Sample n → ℝ, Integrable W (iid n) ∧
      c*(n:ℝ)^(1/3:ℝ) ≤ (∫ X, W X ∂iid n) ∧
      ∀ᵐ X ∂iid n, W X ≤ 2*(n:ℝ)^(1/3:ℝ) ∧ W X ≤ n * oracleLoss density X) :
    ∀ᶠ m : ℕ in atTop, c/64 * ((m+1:ℕ):ℝ)^(1/6:ℝ) ≤
      (m+1:ℕ)*hindsight p (m+1) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (hw.and (ht.eventually_ge_atTop (8/c)))] with m hh
  obtain ⟨⟨W,hi,he,h⟩,hs⟩ := hh
  let n := m+1
  have hn : 0 < n := Nat.succ_pos m
  let R := (n:ℝ)^(1/6:ℝ)
  have hr : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hR : (n:ℝ)^(1/3:ℝ) = R^2 := by
    unfold R
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hR] at he hs
  rw [hR] at h
  have hb := he.trans (witness_bound p hr hi h)
  rw [div_le_iff₀ hc] at hs
  apply le_of_mul_le_mul_left _ (show 0 < R by linarith)
  change R*(c/64*R) ≤ R*(n*hindsight p n)
  linarith


theorem rate_limit {H : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ m : ℕ in atTop, b * ((m+1:ℕ):ℝ)^(1/6:ℝ) ≤ (m+1:ℕ)*H m) :
    (∀ᶠ m in atTop, 0 < H m) ∧
    Tendsto (fun m : ℕ => (2 + Real.log (m+1 : ℕ)) / (m+1 : ℕ) / H m) atTop (𝓝 0) := by
  have hh : ∀ᶠ m in atTop, 0 < H m := by
    filter_upwards [h] with m hm
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hm) (by positivity)
  refine ⟨hh, ?_⟩
  have hp : (0:ℝ) < 1/6 := by norm_num
  have hu := ((tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop (tendsto_rpow_atTop hp)).add
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero).div_const b
  have hu' := (hu.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  simp only [zero_add, zero_div, Function.comp_def] at hu'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu' ?_ ?_
  · filter_upwards [hh] with m hm
    positivity
  filter_upwards [h] with m hm
  rw [← add_div, div_div, div_div, mul_comm _ b]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm

/-- The likelihood count oracle has expected total loss at least a
positive multiple of n^(1/6). The price is immaterial for this bound. -/
theorem hindsight_floor (p : ℕ → ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ m : ℕ in atTop, b * ((m+1:ℕ):ℝ)^(1/6:ℝ) ≤
      (m+1:ℕ)*hindsight p (m+1) := by
  obtain ⟨c,hc,hw⟩ := SharpRisk.linear_witness
  refine ⟨c/64, by positivity, rate_of_witness p hc ?_⟩
  filter_upwards [hw] with n hn
  unfold SharpRisk.lin at hn
  rw [density_h1.law_ext, linear_law] at hn
  simp_rw [oracleLoss_ext] at hn
  exact hn

theorem hindsight_grows (p : ℕ → ℝ) :
    Tendsto (fun m : ℕ => (m+1:ℕ)*hindsight p (m+1) / Real.log (m+1 : ℕ))
      atTop atTop := by
  obtain ⟨b,hb,h⟩ := hindsight_floor p
  obtain ⟨hp,ht⟩ := rate_limit (H := fun m => hindsight p (m+1)) hb h
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩))
  · filter_upwards [hp,eventually_ge_atTop 1] with m hm hm1
    have h1 : 1 < ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_lt_succ hm1
    have hl := Real.log_pos h1
    simp only [Function.comp_apply, div_div, inv_div]
    exact div_le_div_of_nonneg_left (by positivity) hl (by linarith)
  · filter_upwards [hp] with m hm
    exact (show 0 < (2 + Real.log (m+1 : ℕ)) / (m+1 : ℕ) / hindsight p (m+1) by positivity)

/-- The unpriced pilot attains same-sample count hindsight, with no
hypotheses on the rate or constant. Both use the exact observed-cut list. -/
theorem pilot_attains :
    Tendsto (fun m : ℕ => risk (fun _ => 0) (m+1) /
      hindsight (fun _ => 0) (m+1)) atTop (𝓝 1) := by
  obtain ⟨b,hb,h⟩ := hindsight_floor (fun _ => 0)
  obtain ⟨hp,ht⟩ := rate_limit (H := fun m => hindsight (fun _ => 0) (m+1)) hb h
  exact unpriced_attainment hp ht

end OracleCount.HistogramAIC.LikelihoodPilot.Search
