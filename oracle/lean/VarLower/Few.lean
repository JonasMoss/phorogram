module

public import VarLower.Slope
public import TameBins.EnvelopeZone
import Mathlib.Tactic

/-!
# Short intervals in a window

`ell n = n^(-5/24)` is long compared with the bins and short compared with the window. In the interval
of half length `ell n` around a point of a window, all best histograms have `o(√n)` bins
(`few_near`). All count errors are small compared with `(ell n)²` (`tight_small`), so that
`knot_short` applies at this scale.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace VarLower
open TameBins TameBins.Rest
open OracleCount.LineCount (LWHP)

variable {n : ℕ} {f : ℝ → ℝ} {D : Set ℝ} {lo hi x c ε : ℝ}

/-- The root `n^(1/24)`. -/
def tick (n : ℕ) : ℝ := (n : ℝ) ^ (1/24 : ℝ)

/-- The half length `n^(-5/24)` of the short intervals. -/
def ell (n : ℕ) : ℝ := (tick n ^ 5)⁻¹

theorem tick_top : Tendsto tick atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

theorem tick_pos (hn : 0 < n) : 0 < tick n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem tick_pow (n k : ℕ) : tick n ^ k = (n : ℝ) ^ ((k : ℝ) / 24) := by
  rw [tick, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf

theorem tick_all (n : ℕ) : tick n ^ 24 = n := by rw [tick_pow]; norm_num

theorem tick_sqrt (n : ℕ) : √(n : ℝ) = tick n ^ 12 := by
  rw [tick_pow, Real.sqrt_eq_rpow]; norm_num

theorem tick_third (n : ℕ) : (n : ℝ) ^ (1/3 : ℝ) = tick n ^ 8 := by rw [tick_pow]; norm_num

theorem ell_pos (hn : 0 < n) : 0 < ell n := by have := tick_pos hn; unfold ell; positivity

theorem ell_lim : Tendsto ell atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp tick_top)

/-- Small probabilities, from a bound for large `n`. -/
theorem lwhp_of_le (hf : Density f) {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, (samples f n).real {X | ¬ P n X} ≤ g n) : LWHP f P := by
  have h2 := ENNReal.tendsto_ofReal hg
  rw [ENNReal.ofReal_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [h] with n hn
  have := hf.prob_samples n
  change samples f n _ ≤ _
  rw [← ofReal_measureReal (μ := samples f n)]
  exact ENNReal.ofReal_le_ofReal hn

/-- **All count errors are small** compared with `(ell n)²`. -/
theorem tight_small (hf : Density f) (hc : 0 < c) :
    LWHP f fun n X => Tight f (c * ell n ^ 2) X := by
  have lim : Tendsto (fun n : ℕ => 2 * (4 / c + 1) * (tick n ^ 10 *
      Real.exp (-(c ^ 2 / 8 * tick n)))) atTop (𝓝 0) := by
    have k := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 10 (c ^ 2 / 8) (by positivity)).comp
      tick_top
    have k2 := k.const_mul (2 * (4 / c + 1))
    rw [mul_zero] at k2
    refine k2.congr fun n => ?_
    have e1 : tick n ^ (10 : ℝ) = tick n ^ 10 := by exact_mod_cast Real.rpow_natCast (tick n) 10
    simp only [Function.comp, e1, neg_mul]
  refine lwhp_of_le hf lim ?_
  filter_upwards [eventually_gt_atTop 0, tick_top.eventually_ge_atTop 1] with n hn hy
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set y := tick n with hydef
  have y0 : 0 < y := by linarith
  have e24 : y ^ 24 = n := tick_all n
  set ε := c * ell n ^ 2 with hε
  have eε : ε = c / y ^ 10 := by rw [hε, ell, ← hydef]; field_simp
  have hε0 : 0 < ε := by rw [eε]; positivity
  set N := ⌊4 / ε⌋₊ + 1 with hN
  have N1 : 4 / ε < N := by rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  have N2 : (N : ℝ) ≤ (4 / c + 1) * y ^ 10 := by
    have k1 := Nat.floor_le (show 0 ≤ 4 / ε by positivity)
    have k2 : 4 / ε = 4 / c * y ^ 10 := by rw [eε]; field_simp
    have k3 : 1 ≤ y ^ 10 := one_le_pow₀ hy
    rw [hN]; push_cast; rw [k2] at k1 ⊢; linarith
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) N1
  have := hf.tail
  have := hf.prob_samples n
  have h1 := cdf_uniform hf n (N := N) (by exact_mod_cast hN0) (show 0 ≤ ε / 4 by positivity)
  have h2 : 1 / (N : ℝ) ≤ ε / 4 := by
    rw [div_lt_iff₀ hε0] at N1
    rw [div_le_iff₀ hN0]; linarith
  have h3 : (samples f n).real {X | ¬ Tight f ε X} ≤ 2 * N * Real.exp (-2 * n * (ε / 4) ^ 2) := by
    refine le_trans ?_ h1
    change _ ≤ (samples f n).real _
    refine measureReal_mono (fun X hX hgood => hX fun l r hlr => ?_) (measure_ne_top _ _)
    have h3 := massErr_below hf hn X hlr
    refine le_of_mul_le_mul_left ?_ hn'
    rw [← abs_of_pos hn', ← abs_mul, abs_of_pos hn', h3]
    refine (abs_sub _ _).trans ((add_le_add (hgood r) (hgood l)).trans ?_)
    have : (n : ℝ) * (1 / N + ε / 4) ≤ n * (ε / 2) := by gcongr; linarith
    linarith
  refine h3.trans ?_
  have h4 : Real.exp (-2 * n * (ε / 4) ^ 2) ≤ Real.exp (-(c ^ 2 / 8 * y)) := by
    refine Real.exp_le_exp.2 ?_
    have e : -2 * (n : ℝ) * (ε / 4) ^ 2 = -(c ^ 2 / 8 * y ^ 4) := by rw [eε, ← e24]; field_simp; ring
    have k : y ≤ y ^ 4 := le_self_pow₀ hy (by norm_num)
    rw [e, neg_le_neg_iff]; gcongr
  calc _ ≤ 2 * ((4 / c + 1) * y ^ 10) * Real.exp (-(c ^ 2 / 8 * y)) := by gcongr
    _ = _ := by ring

/-- **Few bins near a point**: all best histograms have `o(√n)` bins within `ell n` of `x`. -/
theorem few_near (hf : Density f) (hw : IsWindow f lo hi) (hD : Icc lo hi ⊆ D) (hx : x ∈ Ioo lo hi)
    (hε : 0 < ε) : LWHP f fun n X => ∀ s, Gap.IsBest f D X s →
      (inside (Icc (x - ell n) (x + ell n)) s : ℝ) ≤ ε * √n := by
  obtain ⟨C, hC, henv⟩ := Envelope.zoneEnvelope
  obtain ⟨κ, S, -, hS, -, hlip⟩ := window_slope hw
  have hx' : x ∈ Icc lo hi := Ioo_subset_Icc_self hx
  have fx : 0 < f x := by
    obtain ⟨ρ, -, k1, -, k3⟩ := hw.sub
    exact (k3 x (k1 hx')).1
  set φ := 2 * f x with hφ
  have φ0 : 0 < φ := by positivity
  set d := (φ / S ^ 2) ^ (1/3 : ℝ) with hd
  have d0 : 0 < d := Real.rpow_pos_of_pos (by positivity) _
  set K := C * (1 + 2 / d) * (2 * φ) / ε ^ 2 with hK
  have lim : Tendsto (fun n : ℕ => K / tick n ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp tick_top)
  refine lwhp_of_le hf lim ?_
  have small (b : ℝ) (hb : 0 < b) : ∀ᶠ n in atTop, ell n ≤ b := ell_lim.eventually_le_const hb
  filter_upwards [henv, eventually_gt_atTop 0, tick_top.eventually_ge_atTop 1,
    small (x - lo) (by linarith [hx.1]), small (hi - x) (by linarith [hx.2]),
    small (f x / (2 * S)) (by positivity), small (1 / (4 * φ)) (by positivity)]
    with n henv hn hy s1 s2 s3 s4
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ := ell_pos hn
  rw [le_div_iff₀ (by positivity)] at s3 s4
  have hsub : Icc (x - ell n) (x + ell n) ⊆ Icc lo hi := Icc_subset_Icc (by linarith) (by linarith)
  have hrange : ∀ z ∈ Icc (x - ell n) (x + ell n), φ / 4 ≤ f z ∧ f z ≤ φ := fun z hz => by
    have k1 := hlip z (hsub hz) x hx'
    have k2 : |z - x| ≤ ell n := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have k3 : S * |z - x| ≤ S * ell n := by gcongr
    have k4 := abs_le.1 (k1.trans k3)
    constructor <;> rw [hφ] <;> linarith [k4.1, k4.2]
  have := hf.prob
  have := law_noAtoms f
  have hmass : (law f).real (Icc (x - ell n) (x + ell n)) ≤ 1 / 2 := by
    rw [← measureReal_congr Ico_ae_eq_Icc, TameBins.Normal.law_mass hf (by linarith)]
    have k := intervalIntegral.integral_mono_on (a := x - ell n) (b := x + ell n) (by linarith)
      hf.integrable.intervalIntegrable (intervalIntegrable_const (c := φ)) fun z hz => (hrange z hz).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at k
    linarith
  obtain ⟨Y, y0, y1, y2, -, y3⟩ := henv f φ S _ _ hf (by linarith : x - ell n < x + ell n) φ0 hS
    (by rw [hφ]; linarith) hrange (fun a ha b hb => hlip a (hsub ha) b (hsub hb)) hmass
  have hprob := hf.prob_samples n
  have hY : MemLp Y 2 (samples f n) := y1.mono_exponent (by norm_num)
  set t := tick n with ht
  have t0 : 0 < t := by linarith
  have e24 : t ^ 24 = n := tick_all n
  have e12 : √(n : ℝ) = t ^ 12 := tick_sqrt n
  have eℓ : ell n = (t ^ 5)⁻¹ := rfl
  have eu : Zone.unit n φ S = d / t ^ 8 := by
    rw [Zone.unit, ← tick_third, hd, ← Real.div_rpow (by positivity) hn'.le]
    congr 1; field_simp
  have hint : ∫ X, Y X ^ 2 ∂samples f n ≤ C * (1 + 2 / d) * (2 * φ) * t ^ 22 := by
    refine y2.trans ?_
    have k1 : Zone.units n φ S (x - ell n) (x + ell n) = 2 / d * t ^ 3 := by
      rw [Zone.units, eu, eℓ]; field_simp; ring
    have k2 : (n : ℝ) * φ * (x + ell n - (x - ell n)) = 2 * φ * t ^ 19 := by
      rw [← e24, eℓ]; field_simp; ring
    rw [k1, k2]
    have k3 : 1 ≤ t ^ 3 := one_le_pow₀ hy
    calc C * (1 + 2 / d * t ^ 3) * (2 * φ * t ^ 19) ≤
        C * (t ^ 3 + 2 / d * t ^ 3) * (2 * φ * t ^ 19) := by gcongr
      _ = _ := by ring
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := samples f n)
    (.of_forall fun X => sq_nonneg (Y X)) hY.integrable_sq ((ε * √n) ^ 2)
  have hsq : 0 < (ε * √(n : ℝ)) ^ 2 := by positivity
  rw [← le_div_iff₀' hsq] at hm
  have hle : (samples f n).real {X | ¬ ∀ s, Gap.IsBest f D X s →
      (inside (Icc (x - ell n) (x + ell n)) s : ℝ) ≤ ε * √n} ≤
      (samples f n).real {X | (ε * √n) ^ 2 ≤ Y X ^ 2} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [y3] with X hX hbad
    by_contra hlt
    refine hbad fun s hs => (hX.core D (hsub.trans hD) s hs).trans ?_
    exact (abs_le_of_sq_le_sq' (not_le.1 hlt).le (by positivity)).2
  refine hle.trans (hm.trans ?_)
  calc _ ≤ C * (1 + 2 / d) * (2 * φ) * t ^ 22 / (ε * √n) ^ 2 := by gcongr
    _ = K / t ^ 2 := by rw [e12, hK]; field_simp

end VarLower
