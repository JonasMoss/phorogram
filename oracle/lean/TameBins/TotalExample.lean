module

public import TameBins.TotalMain
public import TameBins.ProfileExample
import Mathlib.Tactic

/-!
# The explicit orders for `(s - 1) / (x log^s x)`

For `1 < s < 3/2` the best histograms have about `(weight ρ s 0 / s) ((s - 1) n)^(1/s)` bins
(`ex_count`). For `s = 3/2` they have about `(2/3) κ (n/2)^(2/3) log n` bins (`ex_critical`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends
open OracleCount OracleCount.SharpCount

variable {ρ : ℕ → ℝ → ℝ} {D : Set ℝ} {s u : ℝ} {n : ℕ} {e : End}

/-- The right end of the line. -/
abbrev right : End := lineEnd 1 (.inl rfl)

theorem right_pt (u : ℝ) : right.pt u = Real.exp u := by simp [End.pt, lineEnd]

theorem right_psi (f : ℝ → ℝ) (u : ℝ) : right.psi f u = Real.exp u * f (Real.exp u) := by
  rw [End.psi, right_pt]; simp [lineEnd]

theorem ex_psi (hu : 1 ≤ u) : right.psi (Rho.ex s) u = (s - 1) / u ^ s := by
  rw [right_psi, Rho.ex_of_mem (Real.exp_le_exp.2 hu), Real.log_exp]
  have := Real.exp_pos u
  field_simp

theorem ex_poles (hs : 1 < s) : poles (Rho.ex s) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hz => hz ⟨s - 1, .of_forall (ex_le hs)⟩

/-- Only the right end can lead. -/
theorem ex_right (hs : 1 < s) (h : Live (Rho.ex s) e) : e = right := by
  obtain ⟨h1, a, -, hn, -⟩ := h
  rw [ex_poles hs] at h1
  replace h1 : e.ρ = 1 := h1.resolve_right (notMem_empty _)
  have hz : e.z = 0 := by
    rcases e.kind with h3 | h3
    · exact h3.2
    · rw [h1] at h3; norm_num at h3
  rcases e.dir with h2 | h2
  · exact End.ext hz h2 h1
  · have h3 := hn.pos _ (mem_image_of_mem e.pt (show a + 1 ∈ Ioi a by simp))
    have h4 : e.pt (a + 1) ∉ Ici (Real.exp 1) := by
      rw [End.pt, hz, h1, h2, mem_Ici]
      linarith [Real.exp_pos 1, Real.exp_pos (1 * (a + 1))]
    rw [Rho.ex, indicator_of_notMem h4] at h3
    exact (lt_irrefl _ h3).elim

/-- **The number of bins for `1 < s < 3/2`.** -/
theorem ex_count (hρ : IsProfile ρ) (hD : IsDomain (Rho.ex s) D) (hs : 1 < s) (hs' : s < 3 / 2)
    {ε : ℝ} (hε : 0 < ε) : Likely (Rho.ex s) D fun n c =>
      |(c.length : ℝ) / ((s - 1) * n) ^ (1 / s) - weight ρ s 0 / s| ≤ ε := by
  have hf := ex_shape hs
  have hl := ex_logShape hs
  have hs0 : 0 < s := by linarith
  have hc := sub_pos.2 hs
  have h1 : 1 < index (Rho.ex s) := by
    rw [ex_index hs, ← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hs0).2 hs
  have h2 : index (Rho.ex s) < 3 / 2 := by rw [ex_index hs]; exact ex_index_lt hs'
  obtain ⟨H, hH, hne, -⟩ := exists_level hf hl hD h1 h2
  have hidx : (index (Rho.ex s)).toReal = s := by rw [ex_index hs, ENNReal.toReal_ofReal hs0.le]
  obtain rfl : H = {right} := Finset.eq_singleton_iff_nonempty_unique_mem.2
    ⟨hne, fun e he => ex_right hs ((hH e).1 he).1⟩
  have hA : Level (Rho.ex s) right fun n => ((s - 1) * n) ^ (1 / s) := by
    have h3 : Tendsto (fun n : ℕ => (s - 1) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    refine ⟨(tendsto_rpow_atTop (by positivity)).comp h3, ?_⟩
    filter_upwards [h3.eventually_ge_atTop 1] with n hn
    have h4 : 0 < (s - 1) * n := by linarith
    rw [ex_psi (Real.one_le_rpow hn (by positivity)), ← Real.rpow_mul h4.le,
      one_div_mul_cancel hs0.ne', Real.rpow_one]
    have : (n : ℝ) ≠ 0 := fun h => by rw [h, mul_zero] at h4; exact lt_irrefl _ h4
    field_simp
  simpa only [hidx, Finset.sum_singleton] using low_count (A := fun _ n => ((s - 1) * n) ^ (1 / s))
    hρ hf hl hD h1 h2 hH hne (fun e he => by rwa [Finset.mem_singleton.1 he]) hε

/-! ### Index 3/2 -/

/-- Another scale with a known ratio. -/
theorem likely_scale {f : ℝ → ℝ} (hf : Density f) {A B : ℕ → ℝ} {κ L : ℝ} (hL : 0 ≤ L)
    (hκ : 0 ≤ κ) (h : ∀ ε : ℝ, 0 < ε → Likely f D fun n c => |(c.length : ℝ) / A n - κ| ≤ ε)
    (hA : ∀ᶠ n in atTop, 0 < A n) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hAB : Tendsto (fun n => A n / B n) atTop (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    Likely f D fun n c => |(c.length : ℝ) / B n - κ * L| ≤ ε := by
  have h1 := h (ε / (2 * (L + 1))) (by positivity)
  refine likely_of hf h1 h1 ?_
  filter_upwards [hA, hB, hAB.eventually (Metric.closedBall_mem_nhds _
    (show 0 < min 1 (ε / (2 * (κ + 1))) by positivity))] with n hA hB h2 c h3 _
  rw [Real.dist_eq] at h2
  have h4 := h2.trans (min_le_left _ _)
  have h5 := h2.trans (min_le_right _ _)
  have hq : 0 < A n / B n := div_pos hA hB
  have h6 : A n / B n ≤ L + 1 := by linarith [(abs_le.1 h4).2]
  rw [show (c.length : ℝ) / B n - κ * L =
    ((c.length : ℝ) / A n - κ) * (A n / B n) + κ * (A n / B n - L) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg hκ]
  have h7 := mul_le_mul h3 h6 hq.le (by positivity)
  have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ κ by exact hκ)
  have h9 : ε / (2 * (L + 1)) * (L + 1) = ε / 2 := by field_simp
  have h10 : κ * (ε / (2 * (κ + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  linarith

/-- The rate on the right end, in the coordinate `u`. -/
theorem ex_rate (hu : 1 < u) : right.psi (rate (Rho.ex (3 / 2))) u =
    (1 / 4 * ((u + 3 / 2) / u ^ 4)) ^ (1 / 3 : ℝ) := by
  have hu0 : 0 < u := by linarith
  have hx := Real.exp_pos u
  have hx1 : Real.exp 1 < Real.exp u := Real.exp_lt_exp.2 hu
  have h1 : HasDerivAt (Rho.ex (3 / 2)) (-((1 / 2) * (u ^ (3 / 2 : ℝ) + 3 / 2 * u ^ (1 / 2 : ℝ)) /
      (Real.exp u * u ^ (3 / 2 : ℝ)) ^ 2)) (Real.exp u) := by
    have h2 : HasDerivAt (fun x => ((3 / 2 : ℝ) - 1) / (x * Real.log x ^ (3 / 2 : ℝ))) _
        (Real.exp u) := (hasDerivAt_const _ _).div ((hasDerivAt_id _).mul
          ((Real.hasDerivAt_log hx.ne').rpow_const (p := 3 / 2)
            (.inl (by rw [Real.log_exp]; exact hu0.ne')))) (by
              simp only [Real.log_exp]; positivity)
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx1] with x hx using Rho.ex_of_mem (le_of_lt hx)
    · simp only [Real.log_exp]
      rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
      field_simp
      ring
  have h3 : u ^ (3 / 2 : ℝ) = u * u ^ (1 / 2 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0]; norm_num
  have h4 : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have h5 : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu0 _
  rw [right_psi, rate, h1.deriv, abs_neg, abs_of_nonneg (by positivity),
    Rho.ex_of_mem hx1.le, Real.log_exp, h3]
  set y := u ^ (1 / 2 : ℝ)
  have h6 : Real.exp u = (Real.exp u ^ 3) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  nth_rewrite 1 [h6]
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
  linear_combination (-4) * h4

/-- Bounds for the rate. -/
theorem ex_rate_bounds (hu : 1 < u) :
    (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * u⁻¹ ≤ right.psi (rate (Rho.ex (3 / 2))) u ∧
    right.psi (rate (Rho.ex (3 / 2))) u ≤
      (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (u⁻¹ + 1 / 2 * u ^ (-2 : ℝ)) := by
  have hu0 : 0 < u := by linarith
  have cube : ∀ y : ℝ, 0 ≤ y → y = (y ^ 3) ^ (1 / 3 : ℝ) := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have e : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
    rw [Real.rpow_neg hu0.le]; norm_cast
  rw [ex_rate hu, Real.mul_rpow (by norm_num) (by positivity), e]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (by positivity), mul_le_mul_of_nonneg_left ?_
    (by positivity)⟩
  · rw [cube u⁻¹ (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hu0 3]
  · rw [cube (u⁻¹ + 1 / 2 * (u ^ 2)⁻¹) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [show u⁻¹ + 1 / 2 * (u ^ 2)⁻¹ = (u + 1 / 2) / u ^ 2 by field_simp, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (u + 3 / 2) * u ^ 2 ≤ (u + 1 / 2) ^ 3 := by nlinarith
    nlinarith [pow_pos hu0 4, mul_le_mul_of_nonneg_right this (pow_pos hu0 4).le]

/-- `n d f` on the right end. -/
theorem ex_level (n : ℕ) (hu : 1 ≤ u) :
    level (Rho.ex (3 / 2)) n (right.pt u) = n * (1 / 2 / u ^ (3 / 2 : ℝ)) := by
  have h1 := ex_psi (s := 3 / 2) hu
  rw [right_psi] at h1
  rw [level, Sparse.Ends.gap, ex_poles (by norm_num), insert_empty_eq, Metric.infDist_singleton, dist_zero_right,
    right_pt, Real.norm_of_nonneg (Real.exp_pos u).le, h1]
  norm_num

/-- The scale at index 3/2 for the example. -/
theorem ex_top (hn : 2 ≤ n) : ∫ x, top (Rho.ex (3 / 2)) n x = (n : ℝ) ^ (2 / 3 : ℝ) *
    ∫ u in Ioc 1 ((1 / 2 * n : ℝ) ^ (2 / 3 : ℝ)), right.psi (rate (Rho.ex (3 / 2))) u := by
  have hd : Density (Rho.ex (3 / 2)) := Rho.density_ex (by norm_num)
  have hn1 : (1 : ℝ) ≤ 1 / 2 * n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set V := (1 / 2 * n : ℝ) ^ (2 / 3 : ℝ) with hV
  have h1 : ∫ x, top (Rho.ex (3 / 2)) n x = ∫ x in right.arm 1, top (Rho.ex (3 / 2)) n x := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (Real.exp 1))] with x hx hx'
    have h2 : x < Real.exp 1 := by
      refine lt_of_le_of_ne (not_lt.1 fun h => hx' ((right.mem_arm_top rfl).2 ?_)) hx
      simpa [lineEnd] using h
    have h3 : Rho.ex (3 / 2) x = 0 := indicator_of_notMem (not_le.2 h2) _
    rw [top, rate, h3]; simp
  rw [h1, End.arm, right.setIntegral_slice measurableSet_Ioi, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun u => ?_)
  by_cases h2 : 1 < u
  · have hu0 : 0 < u := by linarith
    have h3 : 1 ≤ level (Rho.ex (3 / 2)) n (right.pt u) ↔ u ≤ V := by
      have h4 : V ^ (3 / 2 : ℝ) = 1 / 2 * n := by
        rw [hV, ← Real.rpow_mul (by linarith)]; norm_num
      rw [ex_level n h2.le, ← Real.rpow_le_rpow_iff hu0.le (by positivity)
        (show (0 : ℝ) < 3 / 2 by norm_num), h4, mul_div_assoc',
        one_le_div (Real.rpow_pos_of_pos hu0 _), mul_comm]
    by_cases h5 : u ≤ V
    · simp only [indicator_of_mem (show u ∈ Ioi 1 from h2),
        indicator_of_mem (show u ∈ Ioc 1 V from ⟨h2, h5⟩)]
      rw [End.psi, top, ite_eq_left (h3.2 h5), End.psi]; ring
    · simp only [indicator_of_mem (show u ∈ Ioi 1 from h2),
        indicator_of_notMem (show u ∉ Ioc 1 V from fun h => h5 h.2)]
      rw [End.psi, top, ite_eq_right (fun h => h5 (h3.1 h)), mul_zero]
  · simp only [indicator_of_notMem (show u ∉ Ioi 1 from h2),
      indicator_of_notMem (show u ∉ Ioc 1 V from fun h => h2 h.1)]

theorem ex_not_integrable : ¬Integrable (rate (Rho.ex (3 / 2))) := fun h => by
  have h1 := integrableOn_psi h right (measurableSet_Ioi (a := 1))
  have hq : (0 : ℝ) < (1 / 4 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  refine not_integrableOn_Ioi_inv (a := 1) ((h1.const_mul ((1 / 4 : ℝ) ^ (1 / 3 : ℝ))⁻¹).mono'
    (by fun_prop) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : (0 : ℝ) < u := one_pos.trans hu
  rw [Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hq]
  exact (ex_rate_bounds hu).1

/-- The integral of the rate up to `V`. -/
theorem ex_rate_integral {V : ℝ} (hV : 1 ≤ V) :
    (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * Real.log V ≤
      ∫ u in Ioc 1 V, right.psi (rate (Rho.ex (3 / 2))) u ∧
    ∫ u in Ioc 1 V, right.psi (rate (Rho.ex (3 / 2))) u ≤
      (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (Real.log V + 1 / 2) := by
  have hpos : ∀ u ∈ Icc 1 V, (0 : ℝ) < u := fun u hu => one_pos.trans_le hu.1
  have i1 : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc 1 V) :=
    ((continuousOn_inv₀.mono fun u hu => (hpos u hu).ne').integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have i2 : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have i2' := i2.mono_set (show Ioc 1 V ⊆ Ioi 1 from Ioc_subset_Ioi_self)
  have e1 : ∫ u in Ioc 1 V, u⁻¹ = Real.log V := by
    rw [← intervalIntegral.integral_of_le hV, integral_inv_of_pos one_pos (by linarith), div_one]
  have e2 : ∫ u in Ioc 1 V, u ^ (-2 : ℝ) ≤ 1 := by
    refine (setIntegral_mono_set i2 ?_
      (show ∀ᵐ u : ℝ, u ∈ Ioc 1 V → u ∈ Ioi (1 : ℝ) from .of_forall fun _ h => h.1)).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact Real.rpow_nonneg (one_pos.trans hu).le _
    · rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num
  have i3 := (i1.add (i2'.const_mul (1 / 2))).const_mul ((1 / 4 : ℝ) ^ (1 / 3 : ℝ))
  have hd : Density (Rho.ex (3 / 2)) := Rho.density_ex (by norm_num)
  have i4 : IntegrableOn (right.psi (rate (Rho.ex (3 / 2)))) (Ioc 1 V) := by
    refine i3.mono' (measurable_psi (measurable_rate hd) right).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h1 : 0 ≤ right.psi (rate (Rho.ex (3 / 2))) u :=
      mul_nonneg (Real.exp_pos _).le (rate_nonneg hd _)
    rw [Real.norm_of_nonneg h1]
    exact (ex_rate_bounds hu.1).2
  have h1 := setIntegral_mono_on (i1.const_mul ((1 / 4 : ℝ) ^ (1 / 3 : ℝ))) i4 measurableSet_Ioc
    fun u hu => (ex_rate_bounds hu.1).1
  have h2 := setIntegral_mono_on i4 i3 measurableSet_Ioc fun u hu => (ex_rate_bounds hu.1).2
  rw [integral_const_mul] at h1 h2
  rw [integral_add' i1 (i2'.const_mul _), integral_const_mul, e1] at h2
  rw [e1] at h1
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩

/-- **The number of bins for `1 / (2 x log^(3/2) x)`.** -/
theorem ex_critical (hD : IsDomain (Rho.ex (3 / 2)) D) {ε : ℝ} (hε : 0 < ε) :
    Likely (Rho.ex (3 / 2)) D fun n c => |(c.length : ℝ) / ((n : ℝ) ^ (2 / 3 : ℝ) * Real.log n) -
      countC * ((1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (2 / 3))| ≤ ε := by
  have hs : (1 : ℝ) < 3 / 2 := by norm_num
  have hf := ex_shape hs
  have hidx : index (Rho.ex (3 / 2)) = 3 / 2 := by
    rw [ex_index hs, ENNReal.ofReal_div_of_pos two_pos]; norm_num
  set q := (1 / 4 : ℝ) ^ (1 / 3 : ℝ)
  have hq : 0 < q := by positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogV : ∀ n : ℕ, 2 ≤ n → Real.log ((1 / 2 * n : ℝ) ^ (2 / 3 : ℝ)) =
      2 / 3 * (Real.log n - Real.log 2) := fun n hn => by
    have : (0 : ℝ) < n := by positivity
    rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) this.ne', one_div, Real.log_inv]
    ring
  have hV : ∀ n : ℕ, 2 ≤ n → (1 : ℝ) ≤ (1 / 2 * n : ℝ) ^ (2 / 3 : ℝ) := fun n hn => by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hlow : ∀ C : ℝ, Tendsto (fun n : ℕ => q * (2 / 3 + C / Real.log n)) atTop
      (𝓝 (q * (2 / 3))) := fun C => by
    simpa using ((hlog.const_div_atTop C).const_add (2 / 3)).const_mul q
  have hratio : Tendsto (fun n : ℕ => (∫ x, top (Rho.ex (3 / 2)) n x) /
      ((n : ℝ) ^ (2 / 3 : ℝ) * Real.log n)) atTop (𝓝 (q * (2 / 3))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow (-(2 / 3 * Real.log 2)))
      (hlow (1 / 2 - 2 / 3 * Real.log 2)) ?_ ?_
    all_goals
      filter_upwards [eventually_ge_atTop 2, hlog.eventually_gt_atTop 0] with n hn hl
      have h0 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      obtain ⟨h1, h2⟩ := ex_rate_integral (hV n hn)
      rw [hlogV n hn] at h1 h2
      rw [ex_top hn, mul_div_mul_left _ _ h0.ne']
    · rw [le_div_iff₀ hl]
      refine le_trans (le_of_eq ?_) h1
      field_simp; ring
    · rw [div_le_iff₀ hl]
      refine h2.trans (le_of_eq ?_)
      field_simp; ring
  have hcount := fun ε hε => critical_count (ε := ε) hf (ex_logShape hs) hD hidx ex_not_integrable hε
  obtain ⟨G, -, harms⟩ := exists_arms hf (ex_logShape hs) hidx ex_not_integrable
  obtain ⟨a, ha⟩ := harms.exists
  refine likely_scale hf.density (by positivity) countC_pos.le hcount
    ((ha.size hf.density le_rfl one_pos).mono fun n h => h.1) ?_ hratio hε
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with n hn hl
  exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) hl

end TameBins.Total
