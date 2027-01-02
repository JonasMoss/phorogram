module

public import PseudoRegular.RunMax
public import PseudoRegular.StageE
public import PseudoRegular.RunEndpoints
import Mathlib.Tactic

/-! # Total run count of a near optimizer -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot AlmostSure
open BudgetPilot (Rule)

variable {f : ℝ → ℝ} {l t : ℝ} {K : ℕ → ℕ} {B : Rule}

/-- Mean optimality suffices to exhaust the cap at any positive supporting price. -/
theorem starts_total_l1 (h : H1Density f) (hk : CriticalRatio K l)
    (ht : 0 < t) (hm : ∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t)
    (hf : ∀ᶠ n in atTop, ∀ X, FreePartition (B n (K n) X) ∧ runs (B n (K n) X) ≤ K n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n (K n) X)) (sampleLaw f n))
    (ho : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (B n (K n) X) ∂sampleLaw f n) atTop (𝓝 (capG f l))) :
    Tendsto (fun n : ℕ => ∫ X, |(runs (B n (K n) X):ℝ) / scale n - l| ∂sampleLaw f n)
      atTop (𝓝 0) := by
  have := h.prob
  unfold CriticalRatio at hk
  have hh := (((ho.sub (priced_sample_mean h ht.le)).div_const t).add
    (((hk.sub_const l).abs.const_mul 2).add_const l))
  rw [capG_eq ht.le hm, show (runG f t - l*t - runG f t)/t + (2*|l-l|+l) = 0 by
    simp only [sub_self,abs_zero]; field_simp; ring] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hf,hi,eventually_gt_atTop 0] with n hb hn hp
  have hs := scale_pos hp
  have h1 := hn.const_mul ((n:ℝ)^(2/3:ℝ))
  have h2 := (runPricedLoss_int h ht.le hp).div_const (scale n)
  have h3 := ((h1.sub h2).div_const t).add (integrable_const (2*|(K n:ℝ)/scale n-l|+l))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) h3
    (ae_of_all _ fun X => ?_)).trans_eq ?_
  · have h4 := div_le_div_of_nonneg_right (runPricedLoss_le f ht.le X (hb X).1) hs.le
    rw [add_div,← scale_cube n,pow_succ,mul_right_comm,mul_div_cancel_right₀ _ hs.ne',
      scale_sq,mul_div_assoc] at h4
    have h5 := div_le_div_of_nonneg_right
      (show (runs (B n (K n) X):ℝ) ≤ K n by exact_mod_cast (hb X).2) hs.le
    simp only [Pi.add_apply, Pi.sub_apply]
    have h6 := (le_div_iff₀ ht).mpr (show -(runs (B n (K n) X):ℝ) / scale n * t ≤
      (n:ℝ)^(2/3:ℝ)*histLoss f X (B n (K n) X) - runPricedLoss f t X / scale n by
      rw [neg_div]; linarith)
    rw [neg_div] at h6
    have h7 := le_abs_self ((K n:ℝ)/scale n-l)
    have h8 := abs_nonneg ((K n:ℝ)/scale n-l)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [integral_add' ((h1.sub h2).div_const t) (integrable_const _),
      integral_div, integral_sub' h1 h2, integral_const_mul, integral_div,
      integral_const,probReal_univ,one_smul]


/-- For each nonconstant density there is an interval of positive ratios
near zero on which the supporting price is positive, without a price estimate. -/
theorem gap_small (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), runG f 0 < capG f l :=
  (capG_tendsto_limitingC h).eventually_const_lt
    ((capG_ge_zero h one_pos).trans_lt (capG_strict h hne one_pos))

/-- A strict excess over the free oracle suffices for the full mass law. -/
theorem starts_mass (h : H1Density f) (hl : 0 < l) (hk : CriticalRatio K l)
    (gap : runG f 0 < capG f l)
    (hc : ∀ n k, CountableRule (B n k))
    (hf : ∀ᶠ n in atTop, ∀ X, FreePartition (B n (K n) X) ∧ runs (B n (K n) X) ≤ K n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n (K n) X)) (sampleLaw f n))
    (ho : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (B n (K n) X) ∂sampleLaw f n) atTop (𝓝 (capG f l))) :
    Tendsto (fun n : ℕ => ∫ X, |(runs (B n (K n) X):ℝ) / scale n - l| ∂sampleLaw f n)
      atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | ε ≤ |(runs (B n (K n) X):ℝ) / scale n - l|}) atTop (𝓝 0) := by
  have := h.prob
  obtain ⟨t,ht,hm⟩ := runG_max h hl
  rcases ht.eq_or_lt with rfl|ht
  · rw [capG_eq le_rfl hm,mul_zero,sub_zero] at gap
    exact (lt_irrefl _ gap).elim
  have hh := starts_total_l1 h hk ht hm hf hi ho
  refine ⟨hh,fun ε he => ?_⟩
  have hu := hh.div_const ε
  rw [zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hf,eventually_gt_atTop 0] with n hb hn
  have hs := scale_pos hn
  have hh' : Integrable (fun X => |(runs (B n (K n) X):ℝ) / scale n - l|) (sampleLaw f n) := by
    apply Integrable.of_bound ((hc n (K n)).measurable_comp
      (φ := fun _ b => |(runs b:ℝ)/scale n-l|) (fun _ => measurable_const)).aestronglyMeasurable
      ((K n:ℝ)/scale n + l)
    refine ae_of_all _ fun X => ?_
    rw [Real.norm_eq_abs,abs_abs]
    have hb' := div_le_div_of_nonneg_right
      (show (runs (B n (K n) X):ℝ) ≤ K n by exact_mod_cast (hb X).2) hs.le
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤
      (runs (B n (K n) X):ℝ)/scale n),abs_of_pos hl]; exact add_le_add_left hb' _)
  rw [le_div_iff₀ he,mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hh' ε

end OracleCount.PseudoRegular
