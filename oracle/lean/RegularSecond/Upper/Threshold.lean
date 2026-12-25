module

public import RegularSecond.Upper.Main

/-! # A log-moment of order 1/4 caps the gain -/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

open Upper

variable {f f' : ℝ → ℝ}

/-- A density in H¹ is bounded. -/
theorem density_bounded (hf : Density f f') : ∃ F, ∀ x, f x ≤ F := by
  refine ⟨8 * 1 * (∫ x, (f x ^ 2 + f' x ^ 2)) + 1, fun x => ?_⟩
  set i := ⌊x⌋
  have hx : f x ≤ peak f i :=
    le_peak hf ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  have h1 := peak_cube hf i
  have h2 : pm f i ≤ 1 := by
    rw [← hf.mass]; exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)
  have h3 : energy f f' i ≤ ∫ x, (f x ^ 2 + f' x ^ 2) :=
    setIntegral_le_integral (energy_integrable hf) (.of_forall fun _ => by positivity)
  have h4 := energy_nonneg f f' i
  have h5 := pm_nonneg hf i
  have h6 := peak_nonneg hf i
  have h7 : peak f i ^ 3 ≤ 8 * 1 * ∫ x, (f x ^ 2 + f' x ^ 2) := h1.trans (by gcongr)
  have h8 : peak f i ≤ peak f i ^ 3 + 1 := by
    rcases le_total (peak f i) 1 with h | h
    · linarith [pow_nonneg h6 3]
    · linarith [le_self_pow₀ h (n := 3) (by norm_num)]
  linarith

theorem gain_upper (hf : Density f f') (hm : LogMoment f (1/4)) {𝒢 : Set (ℝ × ℝ)}
    (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ)))) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, gain 𝒢 f n ≤ C * scale n := by
  obtain ⟨F, hF⟩ := density_bounded hf
  set A := (∫ t, f' t ^ 2) + 1
  have hA : 1 ≤ A := le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  have hA0 : 0 < A := by linarith
  set κ := 1 / (2 * A)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨C, hC⟩ := exists_dominating hf hm hF hκ hκ1
  refine ⟨C + 2, ?_⟩
  have hu : Tendsto (fun n : ℕ => (n:ℝ) ^ (1/6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, tendsto_natCast_atTop_atTop.eventually_ge_atTop F,
    hu.eventually_ge_atTop (2 * A)] with n hn3 hnF hnA
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set u := (n:ℝ) ^ (1/6 : ℝ) with hudef
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hnu : (n:ℝ) = u ^ 6 := by
    rw [hudef, ← rpow_natCast, ← rpow_mul hn'.le]; norm_num
  have hpow (k : ℕ) : u ^ k = (n:ℝ) ^ ((k:ℝ) / 6) := by
    rw [hudef, ← rpow_natCast, ← rpow_mul hn'.le]; congr 1; ring
  have hL : 1 ≤ log n := by
    rw [le_log_iff_exp_le hn']
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn3
    linarith [exp_one_lt_d9]
  have hLu : log n ≤ 3 * u ^ 2 := by
    have := log_le_rpow_div hn'.le (show (0:ℝ) < 1/3 by norm_num)
    rw [hpow 2]
    norm_num at this ⊢
    linarith
  have hκu : 1 ≤ κ * u ^ 4 := by
    calc 1 = κ * (2 * A) := by simp only [κ]; field_simp
      _ ≤ κ * u := by gcongr
      _ ≤ _ := by gcongr; exact le_self_pow₀ hu1 (by norm_num)
  obtain ⟨ξ, h1, h2, h3, h4⟩ := hC hn hu1 hnu rfl hL hLu hnF hκu
  have hr : bestRisk 𝒢 f n ≤ 1 / (n * (2 * (κ / u ^ 2))) := by
    refine (bestRisk_upper hf h𝒢 hn).trans (le_of_eq ?_)
    have e1 : (n:ℝ) ^ (-(2/3) : ℝ) = 1 / u ^ 4 := by
      rw [rpow_neg hn'.le, hpow 4, one_div]; norm_num
    rw [e1, hnu]
    simp only [κ]
    field_simp
    rfl
  have hw : 2 * (κ / u ^ 2) ≤ 1 / u := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hu0]
    have h5 : 2 * κ ≤ u := by linarith
    nlinarith
  have h6 := gain_le hf hn h𝒢 (H := κ / u ^ 2) (H' := 1 / u) (by positivity) hw hr h2 h1
    fun X h a hh hh' => h4 X h a hh (hh'.trans ((div_le_one hu0).mpr hu1))
  have hs : scale n = √(log n) / u ^ 5 := by
    rw [scale, rpow_neg hn'.le, hpow 5]
    push_cast
    ring
  have h7 : 2 / (n * (1 / u)) ≤ 2 * (√(log n) / u ^ 5) := by
    have h8 : 1 ≤ √(log n) := by
      rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt hL
    calc _ = 2 * (1 / u ^ 5) := by rw [hnu]; field_simp
      _ ≤ _ := by gcongr
  rw [hs, add_mul]
  linarith

/-- **A log-moment of order 1/4 caps what hindsight is worth**, for grids with a free and with a
fixed origin. -/
theorem threshold_upper : ThresholdUpper := fun _ _ hf hm _ h𝒢 =>
  ⟨aemeasurable_bestLoss hf h𝒢, gain_upper hf hm h𝒢⟩

end OracleCount.RegularSecond
