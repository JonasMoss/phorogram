module

public import RegularSecond.LineFormula.Cheap
public import RegularSecond.LineFormula.Transfer

/-! # Only a bounded region matters

The pieces outside [-R,R) lower the noise by a random amount of mean at most η γ_n, and the pieces
inside by at most C γ_n outside an event of probability O(1/n), where C does not depend on R. -/

open MeasureTheory Set Real Filter
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- The pieces of [-R,R). -/
def LineFormula.mid (R : ℕ) : Finset ℤ := Finset.Ico (-R) R

/-- The arithmetic behind `mid_crude`. -/
theorem LineFormula.mid_alg {n : ℕ} {b h C A B F Q sp : ℝ} (hn : 0 < n) (hb1 : 1 < b)
    (hl : 1 ≤ log b) (hbn : b * b ≤ n) (hh : 0 < h) (hh2 : 1 ≤ 2 * b * h) (hlog : log n ≤ 4 * log b)
    (hL : 0 ≤ log n) (hC : 0 ≤ C) (hF0 : 0 ≤ F) (hQ : 0 < Q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (k3 : √sp ≤ 3 * (n * √h * A) + 2 * (√n * B) + 1) :
    C * h * √(log n * sp) + 4 * n * h ^ 2 * F ≤
      (C * 2 * (3 * √2 * A + 2 * 2 * B + 2) + 4 * F) / √Q * (√Q * √(b * log b) / n) * (n * h) ^ 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 < b := by linarith
  have sL : √(log n) ≤ 2 * √(log b) := by
    refine (sqrt_le_sqrt hlog).trans (le_of_eq ?_)
    rw [sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have sb1 : 1 ≤ √b := one_le_sqrt.mpr hb1.le
  have sl1 : 1 ≤ √(log b) := one_le_sqrt.mpr (by linarith)
  have sn : √(n:ℝ) ≤ n / √b := by
    rw [le_div_iff₀ (by positivity), ← sqrt_mul hn'.le]
    refine sqrt_le_iff.mpr ⟨hn'.le, ?_⟩
    have : b ≤ n := by nlinarith
    nlinarith
  have k4 : 3 * (n * √h * A) + 2 * (√n * B) + 1 ≤
      n * √b * h * (3 * √2 * A + 2 * 2 * B + 2) := by
    have e0 : √b * √b = b := mul_self_sqrt hb0.le
    have a1 : √h ≤ √b * h * √2 := by
      have h1 : 1 ≤ √(2 * b * h) := one_le_sqrt.mpr hh2
      have h2 : √(2 * b * h) = √2 * √b * √h := by
        rw [sqrt_mul (by positivity), sqrt_mul (by norm_num)]
      calc √h ≤ √h * √(2 * b * h) := le_mul_of_one_le_right (sqrt_nonneg _) h1
        _ = √b * (√h * √h) * √2 := by rw [h2]; ring
        _ = _ := by rw [mul_self_sqrt hh.le]
    have a2 : √(n:ℝ) ≤ n * √b * h * 2 := by
      refine sn.trans ?_
      rw [div_le_iff₀ (by positivity)]
      calc (n:ℝ) ≤ n * (2 * b * h) := le_mul_of_one_le_right hn'.le hh2
        _ = n * √b * h * 2 * √b := by linear_combination (-2 * n * h) * e0
    have a3 : (1:ℝ) ≤ n * √b * h * 2 := le_trans (one_le_sqrt.mpr (by exact_mod_cast hn)) a2
    calc _ ≤ 3 * (n * (√b * h * √2) * A) + 2 * (n * √b * h * 2 * B) + n * √b * h * 2 := by
          gcongr
      _ = _ := by ring
  set W := 3 * √2 * A + 2 * 2 * B + 2
  have hW : 0 ≤ W := by positivity
  have k5 : C * h * √(log n * sp) ≤ n * h ^ 2 * (√b * √(log b)) * (C * 2 * W) := by
    rw [sqrt_mul (by linarith)]
    calc _ ≤ C * h * (2 * √(log b) * (n * √b * h * W)) := by gcongr; exact k3.trans k4
      _ = _ := by ring
  have k6 : 4 * n * h ^ 2 * F ≤ n * h ^ 2 * (√b * √(log b)) * (4 * F) := by
    calc _ = n * h ^ 2 * 1 * (4 * F) := by ring
      _ ≤ _ := by gcongr; nlinarith
  refine (add_le_add k5 k6).trans (le_of_eq ?_)
  have : 0 < √Q := by positivity
  rw [sqrt_mul hb0.le]; field_simp

namespace LineH1
open LineFormula Upper
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- γ_n in terms of u = n^{1/6}. -/
theorem scale_u : ∃ c > (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, 0 < u → (n:ℝ) = u ^ 6 →
    lineCount f' n = d * u ^ 2 ∧ √(log n) / u ^ 5 ≤ c * lineScale f f' n := by
  obtain ⟨C₀, hC₀, hcube⟩ := cube_le hΩ hf
  have hQ := sq_pos hf
  set d := C₀ ^ (1/3 : ℝ)
  have hd : 0 < d := by positivity
  have hd3 : d ^ 3 = C₀ := by rw [← rpow_natCast, ← rpow_mul hC₀.le]; norm_num
  refine ⟨2 / (√(∫ x, f x ^ 2) * √d), by positivity, d, hd, ?_⟩
  filter_upwards [scale_facts hΩ hf 1, log_le hΩ hf] with n ⟨hn, hb1, _, hl, hγ⟩ hlog u hu hnu
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : lineCount f' n = d * u ^ 2 := by
    refine (pow_left_inj₀ (by linarith) (by positivity) (show 3 ≠ 0 by norm_num)).mp ?_
    rw [hcube, mul_pow, hd3, hnu]; ring
  refine ⟨hb, ?_⟩
  set L := log (lineCount f' n)
  have h1 : √(log n) ≤ 2 * √L := by
    refine (sqrt_le_sqrt hlog).trans (le_of_eq ?_)
    rw [sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h2 : lineScale f f' n = √(∫ x, f x ^ 2) * (√d * u * √L) / u ^ 6 := by
    rw [lineScale, sqrt_mul (by linarith), hb, sqrt_mul hd.le, sqrt_sq hu.le, ← hb, ← hnu]
  rw [h2]
  calc _ ≤ 2 * √L / u ^ 5 := by gcongr
    _ = _ := by
        have : 0 < √d := by positivity
        have : 0 < √(∫ x, f x ^ 2) := by positivity
        field_simp

/-- **The pieces far out.** -/
theorem far_xi (hm : LogMoment f (1/4)) {η : ℝ} (hη : 0 < η) (R₀ : ℕ) : ∃ R : ℕ, R₀ ≤ R ∧
    ∀ᶠ n : ℕ in atTop, ∃ ξ : (Fin n → ℝ) → ℝ, Integrable ξ (sampleLaw f n) ∧ (∀ X, 0 ≤ ξ X) ∧
      ∫ X, ξ X ∂sampleLaw f n ≤ η * lineScale f f' n ∧
      ∀ X h a, 0 < h → 1 / h ≤ 2 * lineCount f' n → lineCount f' n ≤ 2 * (1 / h) →
        1 / (n * h) - noise f h a X ≤ (∑ i ∈ mid R, ∫ x in piece i, dens f h a X x) + ξ X := by
  have hw := weak hΩ hf
  have hF := le_bound hΩ hf
  obtain ⟨C, hC, H⟩ := exists_far hw hF
  set F := 1 + √(∫ t, f' t ^ 2)
  obtain ⟨c, hc, d, hd, hsc⟩ := scale_u hΩ hf
  set κ := min 1 (1 / (2 * d))
  have hκ : 0 < κ := by positivity
  set τ := min 1 (η * κ / (C * c))
  have hτ : 0 < τ := by positivity
  have hτη : C * τ / κ * c ≤ η := by
    calc _ ≤ C * (η * κ / (C * c)) / κ * c := by gcongr; exact min_le_right _ _
      _ = η := by field_simp
  have sz := summable_cost_dom hΩ hf hm
  have sp : Summable (pm f) := summable_wide hw.integrable
  obtain ⟨N₀, hN₀⟩ := cheap hΩ hf
  obtain ⟨N₁, hN₁⟩ := summable_iff_vanishing_norm.mp sz (τ ^ 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := summable_iff_vanishing_norm.mp sp (τ ^ 2) (by positivity)
  obtain ⟨R, hR, hRN⟩ : ∃ R : ℕ, R₀ ≤ R ∧ N₀ ∪ N₁ ∪ N₂ ⊆ mid R := by
    refine ⟨R₀ + ∑ i ∈ N₀ ∪ N₁ ∪ N₂, (i.natAbs + 1), Nat.le_add_right _ _, fun i hi => ?_⟩
    have h1 := Finset.single_le_sum (f := fun i : ℤ => i.natAbs + 1) (fun _ _ => Nat.zero_le _) hi
    rw [mid, Finset.mem_Ico]
    constructor <;> omega
  refine ⟨R, hR, ?_⟩
  have hu : Tendsto (fun n : ℕ => (n:ℝ) ^ (1/6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlu : ∀ᶠ n : ℕ in atTop, (6 + F) * log n ≤ τ * (n:ℝ) ^ (1/6 : ℝ) := by
    have h1 := tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop
      (show (0:ℝ) < 1/6 by norm_num)).bound (show 0 < τ / (6 + F) by positivity))
    filter_upwards [h1, eventually_ge_atTop 1] with n h1 h2
    have h3 : (1:ℝ) ≤ n := by exact_mod_cast h2
    rw [Real.norm_of_nonneg (log_nonneg h3), Real.norm_of_nonneg (by positivity)] at h1
    calc _ ≤ (6 + F) * (τ / (6 + F) * (n:ℝ) ^ (1/6 : ℝ)) := by gcongr
      _ = _ := by
          have : 6 + F ≠ 0 := by positivity
          field_simp
  filter_upwards [hsc, hlu, hu.eventually_ge_atTop (max 1 (1 / κ)), eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop F, (count_tendsto hΩ hf).eventually_ge_atTop 2]
    with n h1 h2 h3 hn h4 h5 h6
  simp only [Function.comp] at h4
  set u := (n:ℝ) ^ (1/6 : ℝ) with hud
  have hu1 : 1 ≤ u := (le_max_left _ _).trans h3
  have hu2 : 1 / κ ≤ u := (le_max_right _ _).trans h3
  have hu0 : 0 < u := by linarith
  have hnu : (n:ℝ) = u ^ 6 := by
    rw [hud, ← rpow_natCast, ← rpow_mul n.cast_nonneg]; norm_num
  obtain ⟨hb, hs⟩ := h1 u hu0 hnu
  have hsum (g : ℤ → ℝ) {N' N : Finset ℤ} (hN : N ⊆ mid R) (hd' : Disjoint N' (mid R))
      (h : ∀ t, Disjoint t N → ‖∑ i ∈ t, g i‖ < τ ^ 2) : ∑ i ∈ N', g i ≤ τ ^ 2 :=
    (le_norm_self _).trans (h _ (hd'.mono_right hN)).le
  obtain ⟨ξ, x1, x2, x3, x4⟩ := H (cost f f') (cost_nonneg_c hw) sz (mid R)
    (fun i hi => hN₀ i fun h => hi (hRN (by simp [h]))) (τ ^ 2)
    (fun N' hN' => ⟨hsum _ ((by grind : N₁ ⊆ N₀ ∪ N₁ ∪ N₂).trans hRN) hN' hN₁,
      hsum _ ((by grind : N₂ ⊆ N₀ ∪ N₁ ∪ N₂).trans hRN) hN' hN₂⟩) τ κ hτ (min_le_left _ _) hκ
    (min_le_left _ _) le_rfl hn hu1 hnu rfl h4 h5
    (by
      rw [div_le_iff₀ hκ] at hu2
      calc 1 ≤ u * κ := hu2
        _ = κ * u ^ 1 := by ring
        _ ≤ _ := by gcongr; norm_num) h2
  refine ⟨ξ, x1, x2, x3.trans ?_, fun X h a hh h7 h8 => x4 X h a ?_ ?_⟩
  · have hγ : 0 ≤ lineScale f f' n :=
      le_of_mul_le_mul_left (by rw [mul_zero]; exact (by positivity : 0 ≤ √(log n) / u ^ 5).trans hs) hc
    calc _ ≤ C * τ / κ * (c * lineScale f f' n) := by gcongr
      _ = C * τ / κ * c * lineScale f f' n := by ring
      _ ≤ _ := by gcongr
  · rw [hb] at h7
    calc κ / u ^ 2 ≤ 1 / (2 * d) / u ^ 2 := by gcongr; exact min_le_right _ _
      _ = 1 / (2 * (d * u ^ 2)) := by field_simp
      _ ≤ 1 / (1 / h) := by gcongr
      _ = h := one_div_one_div h
  · have : 1 ≤ 1 / h := by linarith
    rwa [le_div_iff₀ hh, one_mul] at this

/-- **All pieces of a bounded region.** -/
theorem mid_crude : ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ R : ℕ, ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∃ h a, 0 < h ∧ 1 / h ≤ 2 * lineCount f' n ∧ lineCount f' n ≤ 2 * (1 / h) ∧
      C * lineScale f f' n < ∑ i ∈ mid R, ∫ x in piece i, dens f h a X x} ≤
        ENNReal.ofReal (K / n) := by
  have hw := weak hΩ hf
  have hF := le_bound hΩ hf
  obtain ⟨C, hC, H⟩ := block_weak hw hF
  set F := 1 + √(∫ t, f' t ^ 2)
  have hF0 : 0 < F := by positivity
  have hQ := sq_pos hf
  set Q := ∫ x, f x ^ 2 with hQd
  have sp : Summable (pm f) := summable_wide hw.integrable
  set M := ∑' i, pm f i
  have hM : 0 ≤ M := tsum_nonneg (pm_nonneg_weak hw)
  obtain ⟨C₀, hC₀, hcube⟩ := cube_le hΩ hf
  refine ⟨(C * 2 * (3 * √2 * √(F * M) + 2 * 2 * √M + 2) + 4 * F) / √Q, by positivity, C, by linarith,
    fun R => ?_⟩
  filter_upwards [scale_facts hΩ hf (max 2 C₀), log_le hΩ hf,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop F,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (R:ℝ)]
    with n ⟨hn, hb1, hbC, hl, hγ⟩ hlog hL hFn hRn
  simp only [Function.comp] at hL
  have hprob := hw.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hexp : exp (log n) = n := exp_log hn'
  have hcu := hcube n
  have hb2 := (le_max_left _ _).trans hbC
  have hbC := (le_max_right _ _).trans hbC
  have hl := (le_max_left _ _).trans hl
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have hbn : b * b ≤ n := by
    have : C₀ * (b * b) ≤ C₀ * n := by
      rw [← hcu]
      calc C₀ * (b * b) ≤ b * (b * b) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hC₀
  have hpeak (i : ℤ) : peak f i ≤ F :=
    csSup_le ⟨_, mem_image_of_mem f (left_mem_Icc.mpr (by linarith))⟩ (by rintro _ ⟨y, _, rfl⟩; exact hF y)
  obtain ⟨A, hA, hpA, hbA⟩ := H (I := mid R) (c := 0) (R := R) (s := log n) (Φ := F) hn hL hexp.ge
    (by positivity) (hRn.trans hexp.ge) (hFn.trans hexp.ge) (fun i hi => by
      rw [mid, Finset.mem_Ico] at hi
      have h1 : (-R:ℝ) ≤ i := by exact_mod_cast hi.1
      have h2 : (i:ℝ) + 1 ≤ R := by exact_mod_cast hi.2
      constructor <;> linarith) (fun i _ => hpeak i) hF0.le
  rw [exp_neg, hexp, ← div_eq_mul_inv] at hpA
  refine (measure_mono ?_).trans ((ofReal_measureReal (measure_ne_top _ A)).symm.le.trans
    (ENNReal.ofReal_le_ofReal hpA))
  rintro X ⟨h, a, hh, h7, h8, hX⟩
  by_contra hXA
  refine absurd hX (not_lt.mpr ?_)
  have hh1 : h ≤ 1 := by
    have : 1 ≤ 1 / h := by linarith
    rwa [le_div_iff₀ hh, one_mul] at this
  have hh2 : 1 ≤ 2 * b * h := by rwa [div_le_iff₀ hh] at h7
  have hh3 : 1 / (n:ℝ) ≤ h := by
    rw [div_le_iff₀ hn']
    have : 2 * b ≤ n := by nlinarith
    calc 1 ≤ 2 * b * h := hh2
      _ ≤ h * n := by rw [mul_comm]; gcongr
  have k1 := hbA X hXA h a hh3 hh1
  have k2 : ∑ i ∈ mid R, ∫ x in piece i, dens f h a X x = shortfall f h a X (region (mid R)) / (n * h) ^ 2 := by
    rw [← setIntegral_dens hh hn, region, integral_biUnion_finset _
      (fun i _ => measurableSet_piece i) (fun i _ j _ hij => ?_)
      fun i _ => (dens_integrable_weak hw hh X).integrableOn]
    refine Set.disjoint_left.mpr fun x hx hx' => hij ?_
    have a1 := hx.1.trans_le hx'.2
    have a2 := hx'.1.trans_le hx.2
    have a3 : i < j + 1 := by exact_mod_cast a1
    have a4 : j < i + 1 := by exact_mod_cast a2
    omega
  rw [k2, div_le_iff₀ (by positivity)]
  refine k1.trans ?_
  have hP : ∑ i ∈ mid R, pm f i ≤ M := sp.sum_le_tsum _ fun i _ => pm_nonneg_weak hw i
  have hA' : ∑ i ∈ mid R, peak f i * pm f i ≤ F * M := by
    calc _ ≤ ∑ i ∈ mid R, F * pm f i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hpeak i) (pm_nonneg_weak hw i)
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  have k3 : √(spread f n (mid R) h) ≤ 3 * (n * √h * √(F * M)) + 2 * (√n * √M) + 1 :=
    (sqrt_spread_le_weak hw hh.le).trans (by gcongr)
  exact mid_alg hn hb1 (by linarith) hbn hh hh2 hlog (by linarith) (by linarith) hF0.le hQ
    (by positivity) (by positivity) k3

end LineH1
end OracleCount.RegularSecond
