module

public import TwoNormal.PinSBall
import Mathlib.Tactic

/-!
# The gain near the bump is not small with a fixed probability

We take one bin, from the left end of the bump to its middle. The mean of its centred number of
observations is just the number for which the gain of this bin is greatest. The number is near its
mean with a fixed probability (`count_ball`). Then the gain is at least a constant, and `relief`
is at least this gain (`relief_large`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open CantorBins
open OracleCount (iidLaw inside mem_inside)
open TameBins.FlatPiece (uniformLaw)
open FreeCuts (below)

variable {n m : ℕ}

/-- The mass of the left half of the bump. -/
def halfBump : ℝ := ∫ t in (0 : ℝ)..1 / 2, Bumps.bump t

theorem halfBump_pos : 0 < halfBump := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (Bumps.bump_int _ _) (fun x hx => ?_)
    (by norm_num)
  have h1 := expNegInvGlue.pos_of_pos hx.1
  have h2 := expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith [hx.2])
  have h3 : 0 < 1 - 2 * x := by linarith [hx.2]
  unfold Bumps.bump; positivity

/-- The places of the left half of the bump. -/
def halfZone (n : ℕ) : Set ℝ := Ico (1 / 2) (1 / 2 + θ n / 2)

/-- The probability of the left half of the bump. -/
theorem half_real (h : Zoned n 1) : (flatLaw n 1).real (halfZone n) =
    θ n / 2 + θ n / √(n * θ n) * halfBump := by
  have h0 := h.width
  have h1 := h.small
  have hr := one_pos.trans_le h.root
  have hc : Continuous fun t : ℝ => 1 + Bumps.bump ((t - 1 / 2) * 1 / θ n) / √(n * θ n) := by
    have := Bumps.bump_smooth.continuous; fun_prop
  have hle : (1 : ℝ) / 2 ≤ 1 / 2 + θ n / 2 := by linarith
  have e : flatLaw n 1 (halfZone n) =
      ENNReal.ofReal (θ n / 2 + θ n / √(n * θ n) * halfBump) := by
    rw [halfZone, flatLaw_apply measurableSet_Ico (Ico_subset_Ico (by norm_num) (by linarith)),
      ← ofReal_integral_eq_lintegral_ofReal
        ((hc.integrableOn_Icc (a := 1 / 2) (b := 1 / 2 + θ n / 2)).mono_set Ico_subset_Icc_self)
        (.of_forall fun x => h.dens_nonneg _),
      integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle]
    congr 1
    have e1 : (fun t : ℝ => 1 + Bumps.bump ((t - 1 / 2) * 1 / θ n) / √(n * θ n)) =
        fun t => (fun x => 1 + Bumps.bump x / √(n * θ n)) (t / θ n - 1 / 2 / θ n) := by
      funext t; simp only [mul_one, sub_div]
    rw [e1, intervalIntegral.integral_comp_div_sub (fun x => 1 + Bumps.bump x / √(n * θ n)) h0.ne',
      sub_self, show (1 / 2 + θ n / 2) / θ n - 1 / 2 / θ n = 1 / 2 by field_simp; ring,
      intervalIntegral.integral_add (by simp) ((Bumps.bump_int _ _).div_const _),
      intervalIntegral.integral_div, ← halfBump, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [measureReal_def, e, ENNReal.toReal_ofReal]
  have := halfBump_pos
  positivity

/-- The number of observations in the left half of the bump is a difference of two counts. -/
theorem half_card (h0 : 0 < θ n) (Y : Fin m → ℝ) :
    (below Y (1 / 2 + θ n / 2) : ℝ) = below Y (1 / 2) + (inside Y (halfZone n)).card := by
  have h := below_inside (a := 1 / 2) (b := 1 / 2 + θ n / 2) (t := 1 / 2 + θ n / 2) (by linarith)
    le_rfl Y
  have e : (inside Y (halfZone n)).filter (fun i => Y i < 1 / 2 + θ n / 2) =
      inside Y (halfZone n) := Finset.filter_eq_self.2 fun i hi => (mem_inside.1 hi).2
  rw [← halfZone, e] at h
  exact_mod_cast h

/-- **Near the mean the gain is at least a constant.** -/
theorem relief_ge (h : Zoned n 1) (Y : Fin n → ℝ)
    (hY : |((inside Y (halfZone n)).card : ℝ) - n * (flatLaw n 1).real (halfZone n)| <
      halfBump / 2 * √(n * θ n)) : 3 / 2 * halfBump ^ 2 ≤ relief n 1 Y := by
  have h0 := h.width
  have hB := halfBump_pos
  have hM : 0 < n * θ n := one_pos.trans_le h.mass
  have hr := one_pos.trans_le h.root
  have hs : √(n * θ n) ^ 2 = n * θ n := Real.sq_sqrt hM.le
  have hrow : [(0 : ℚ), 1 / 2] ∈ Rows n := by
    have h1 : 1 ≤ θ n ^ (-(3 / 4) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h.small.le (by norm_num)
    refine ⟨by norm_num, fun u hu => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · simpa using zero_le_one.trans h1
    · refine le_trans ?_ h1; norm_num [abs_of_pos]
  refine le_trans ?_ (gain_le_relief Y hrow)
  have hn : (n : ℝ) * (flatLaw n 1).real (halfZone n) =
      n * θ n / 2 + √(n * θ n) * halfBump := by
    rw [half_real h, mul_add]
    have : (n : ℝ) * (θ n / √(n * θ n) * halfBump) = n * θ n / √(n * θ n) * halfBump := by ring
    rw [this, Real.div_sqrt]; ring
  set w := ((inside Y (halfZone n)).card : ℝ) - n * (flatLaw n 1).real (halfZone n) with hw
  have e : gain n 1 Y [0, 1 / 2] =
      (√(n * θ n) * halfBump + w) * (√(n * θ n) * halfBump - w) / (n * θ n / 2) := by
    have e1 : gain n 1 Y [0, 1 / 2] = step n 1 Y 0 (1 / 2) + 0 := rfl
    have e2 : (1 : ℝ) / 2 + ((1 / 2 : ℚ) : ℝ) * θ n / 1 = 1 / 2 + θ n / 2 := by push_cast; ring
    have e3 : (1 : ℝ) / 2 + ((0 : ℚ) : ℝ) * θ n / 1 = 1 / 2 := by push_cast; ring
    rw [e1, add_zero, step, e2, e3, half_card h0]
    have e4 : ((inside Y (halfZone n)).card : ℝ) = w + (n * θ n / 2 + √(n * θ n) * halfBump) := by
      rw [hw, hn]; ring
    rw [e4]
    simp only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    rw [← halfBump]
    congr 1 <;> ring
  rw [e, le_div_iff₀ (by positivity)]
  have h2 : w ^ 2 ≤ (halfBump / 2 * √(n * θ n)) ^ 2 := sq_le_sq' (abs_lt.1 hY).1.le (abs_lt.1 hY).2.le
  rw [mul_pow, hs] at h2
  nlinarith

theorem mass_tendsto : Tendsto (fun n : ℕ => √(n * θ n)) atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp ?_
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero,
      ?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx using div_pos (Real.log_pos hx) (by linarith)
  refine (h1.inv_tendsto_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp [θ, div_eq_mul_inv]

/-- **The greatest gain near the bump is not small with a fixed probability.** -/
theorem relief_large : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c ≤ (iidLaw (flatLaw n 1) n).real {Y | c ≤ relief n 1 Y} := by
  classical
  have hz : ∀ᶠ n in atTop, Zoned n 1 := zoned_eventually one_pos le_rfl
  let μ (n : ℕ) : Measure ℝ := if Zoned n 1 then flatLaw n 1 else uniformLaw
  have hμ (n) : IsProbabilityMeasure (μ n) := by
    by_cases h : Zoned n 1
    · simp only [μ, h, ite_true]; exact flatLaw_prob h
    · simp only [μ, h, ite_false]; infer_instance
  have hB := halfBump_pos
  have hi : Tendsto (fun n : ℕ => (√(n * θ n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp mass_tendsto
  have hq : Tendsto (fun n => (μ n).real (halfZone n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => θ n / 2 + θ n * (√(n * θ n))⁻¹ * halfBump) atTop (𝓝 0) := by
      simpa using (theta_tendsto.div_const 2).add ((theta_tendsto.mul hi).mul_const halfBump)
    refine h1.congr' ?_
    filter_upwards [hz] with n h
    simp only [μ, h, ite_true]; rw [half_real h, div_eq_mul_inv _ (√(n * θ n))]
  have hv : Tendsto (fun n : ℕ => n * (μ n).real (halfZone n) / √(n * θ n) ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ≥0) : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => 1 / 2 + (√(n * θ n))⁻¹ * halfBump) atTop
        (𝓝 ((1 / 2 : ℝ≥0) : ℝ)) := by simpa using (hi.mul_const halfBump).const_add (1 / 2 : ℝ)
    refine h1.congr' ?_
    filter_upwards [hz] with n h
    have hM : 0 < n * θ n := one_pos.trans_le h.mass
    have hn : (n : ℝ) ≠ 0 := left_ne_zero_of_mul hM.ne'
    have := h.width.ne'
    simp only [μ, h, ite_true]
    rw [half_real h, Real.sq_sqrt hM.le]; field_simp
  obtain ⟨c, c0, hc⟩ := count_ball (μ := μ) (S := halfZone) (fun _ => measurableSet_Ico) hq
    mass_tendsto (by norm_num) hv (half_pos hB)
  refine ⟨min c (3 / 2 * halfBump ^ 2), by positivity, ?_⟩
  filter_upwards [hc, hz] with n h1 h
  have := flatLaw_prob h
  simp only [μ, h, ite_true] at h1
  exact (min_le_left _ _).trans (h1.trans (measureReal_mono fun Y hY =>
    (min_le_right _ _).trans (relief_ge h Y hY)))

end TwoNormal
