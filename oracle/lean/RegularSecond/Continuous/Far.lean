module

public import RegularSecond.Continuous.FarRegion
public import RegularSecond.LineFormula.NearXi

/-! # A uniform one-sided bound for far noise

In the two log-moment cases of §6.1 of `regular-exact-line.md`, the
noise reduction from the far pieces is bounded above by a single
random variable with mean o(n^(-5/6)) or o(n^(-5/6)/√(log n)).
The cutoff is the nearest enclosing whole number of unit pieces. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open Upper LineFormula

namespace Far

theorem lg_out {n : ℕ} (hn : 0 < n) {i : ℤ} (hi : i ∉ mid ⌈(n:ℝ)^(1/300:ℝ)⌉₊) :
    log (n:ℝ) ≤ 300 * lg i := by
  let R := ⌈(n:ℝ)^(1/300:ℝ)⌉₊
  have hR : (n:ℝ)^(1/300:ℝ) ≤ R := Nat.le_ceil _
  have ha : (R:ℝ) ≤ |(i:ℝ)| := by
    rw [mid,Finset.mem_Ico,not_and_or,not_le,not_lt] at hi
    rcases hi with hi | hi
    · have : (i:ℝ) < -(R:ℝ) := by exact_mod_cast hi
      linarith [neg_le_abs (i:ℝ)]
    · exact le_trans (by exact_mod_cast hi) (le_abs_self _)
  have h1 := log_le_log (show 0 < (n:ℝ)^(1/300:ℝ) by positivity)
    (show (n:ℝ)^(1/300:ℝ) ≤ |(i:ℝ)|+2 by linarith)
  rw [log_rpow (by positivity)] at h1
  unfold lg
  linarith

theorem mid_contains (N : Finset ℤ) :
    ∀ᶠ n : ℕ in atTop, N ⊆ mid ⌈(n:ℝ)^(1/300:ℝ)⌉₊ := by
  let B := ∑ i ∈ N, (i.natAbs+1)
  have h : Tendsto (fun n : ℕ => (n:ℝ)^(1/300:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (B:ℝ)] with n hn i hi
  have h1 : i.natAbs+1 ≤ B := Finset.single_le_sum (f := fun i : ℤ => i.natAbs + 1)
    (fun _ _ => Nat.zero_le _) hi
  have h2 : B ≤ ⌈(n:ℝ)^(1/300:ℝ)⌉₊ := by exact_mod_cast hn.trans (Nat.le_ceil _)
  rw [mid,Finset.mem_Ico]
  constructor <;> omega

theorem small_log {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, log (n:ℝ) ≤ c * (n:ℝ)^(1/6:ℝ) := by
  have h := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).bound hc)
  filter_upwards [h] with n hn
  rw [Real.norm_of_nonneg (show 0 ≤ (n:ℝ)^(1/6:ℝ) by positivity)] at hn
  exact (le_norm_self _).trans hn

end Far

variable {Ω : Set ℝ} {f v : ℝ → ℝ} {θ : ℝ}

/-- Far pieces have negligible noise reduction, uniformly over widths and origins.
At θ = 2 the error is smaller than the spacing of the best losses. -/
theorem far_xi (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hθ : θ = 3/4 ∨ θ = 2)
    (hm : LogMoment f θ) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ ξ : (Fin n → ℝ) → ℝ, Integrable ξ (sampleLaw f n) ∧
      (∀ X, 0 ≤ ξ X) ∧
      ∫ X, ξ X ∂sampleLaw f n ≤ η * ((n:ℝ)^(-(5/6):ℝ) / (if θ = 2 then √(log n) else 1)) ∧
      ∀ X h a, κ / (n:ℝ)^(1/3:ℝ) ≤ h → h ≤ 1 →
        1 / (n*h) - noise f h a X ≤
          (∑ i ∈ mid ⌈(n:ℝ)^(1/300:ℝ)⌉₊, ∫ x in piece i, dens f h a X x) + ξ X := by
  have hw := LineH1.weak hΩ hf
  let F := 1 + √(∫ t, v t ^ 2)
  have hF : ∀ x, f x ≤ F := LineH1.le_bound hΩ hf
  have hF0 : 0 < F := by unfold F; positivity
  obtain ⟨C,hC,H⟩ := Far.exists_region hw hF
  have hC0 : 0 < C := by linarith
  let k := min κ 1
  have hk : 0 < k := by unfold k; positivity
  let τ := min 1 (η*k/C)
  have hτ : 0 < τ := by unfold τ; positivity
  have hτη : C * τ ≤ η*k := by
    rw [mul_comm,← le_div_iff₀ hC0];exact min_le_right _ _
  have sz := Far.summable_toll hf (by rcases hθ with h | h <;> linarith) hm
  obtain ⟨N,hN⟩ := summable_iff_vanishing_norm.mp sz (τ^2) (by positivity)
  have hu : Tendsto (fun n : ℕ => (n:ℝ)^(1/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hu.eventually_ge_atTop (1/k),hl.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop F,Far.small_log one_pos,
    Far.small_log (show 0 < τ^2 / (2*(5+F)^2) by positivity),
    Far.mid_contains N,Far.mid_contains (Finset.Icc (-2) 0)]
      with n hn hu1 hL hFn hLu he hsub hIc
  set u := (n:ℝ)^(1/6:ℝ) with hud
  set L := log (n:ℝ)
  let r := Far.factor θ L
  rw [one_mul] at hLu
  have hu0 : 0 < u := by positivity
  have hu2 : 1 ≤ u := hL.trans hLu
  have hku : 1 ≤ k * u^4 := by
    rw [div_le_iff₀ hk,mul_comm] at hu1
    exact hu1.trans (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ hu2 (by decide : (1:ℕ) ≤ 4)) hk.le)
  have herr : 2*L * (5+F)^2 ≤ u * τ^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
    linarith
  have hnu : (n:ℝ) = u^6 := by
    rw [hud,← rpow_natCast,← rpow_mul n.cast_nonneg];norm_num
  have hr : 0 < r := Far.factor_pos θ hL
  let B := mid ⌈(n:ℝ)^(1/300:ℝ)⌉₊
  have hδ (J : Finset ℤ) (hJ : Disjoint J B) : ∑ i ∈ J, Far.toll f v θ i ≤ τ^2 :=
    (le_norm_self _).trans (hN _ (hJ.mono_right hsub)).le
  obtain ⟨ξ,h1,h2,h3,h4⟩ := H hn hu2 hnu rfl hL hLu hFn hk (min_le_right _ _) hku
    hr (Far.factor_sq θ hL) hτ (min_le_left _ _) herr (Far.toll_nonneg hw v θ) sz
    hδ (Far.pm_le_toll hw v θ) (fun _ hi => Far.outer hw v hθ hL hLu hi)
    (fun _ hi => Far.lg_out hn hi) (fun _ hi _ hs hs' =>
      Far.main_bound hΩ hf hθ hL hs hs' (fun h => hi (hIc h)))
  refine ⟨ξ,h1,h2,h3.trans ?_,fun X h a hh hh' => h4 X h a (le_trans ?_ hh) hh'⟩
  · have hpow : (n:ℝ)^(-(5/6):ℝ) = (u^5)⁻¹ := by
      rw [hud,rpow_neg (by positivity),← rpow_natCast,← rpow_mul n.cast_nonneg]
      norm_num
    rw [hpow]
    change C * τ / (k * u^5 * r) ≤ η * ((u^5)⁻¹ / r)
    exact (div_le_div_of_nonneg_right hτη (by positivity)).trans_eq (by field_simp)
  · have hpow : (n:ℝ)^(1/3:ℝ) = u^2 := by
      rw [hud,← rpow_natCast,← rpow_mul n.cast_nonneg];norm_num
    rw [hpow]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)

/-- The uniform bound in outer probability. -/
theorem far_probability (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hθ : θ = 3/4 ∨ θ = 2)
    (hm : LogMoment f θ) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ h a : ℝ,
      κ / (n:ℝ)^(1/3:ℝ) ≤ h ∧ h ≤ 1 ∧
      (∑ i ∈ mid ⌈(n:ℝ)^(1/300:ℝ)⌉₊, ∫ x in piece i, dens f h a X x) +
        η * ((n:ℝ)^(-(5/6):ℝ) / (if θ = 2 then √(log n) else 1)) <
        1 / (n*h) - noise f h a X}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨t,ht,hε⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | h
    · exact ⟨1,one_pos,le_top⟩
    · exact ⟨ε.toReal,ENNReal.toReal_pos hε.ne' h,ENNReal.ofReal_toReal_le⟩
  filter_upwards [far_xi hΩ hf hθ hm hκ (mul_pos ht hη),eventually_gt_atTop 1]
    with n ⟨ξ,hi,hp,he,hx⟩ hn
  have := (LineH1.weak hΩ hf).isProbability_sample n
  let w := (n:ℝ)^(-(5/6):ℝ) / (if θ = 2 then √(log n) else 1)
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have hw : 0 < w := by unfold w;split <;> positivity
  refine le_trans (b := sampleLaw f n {X | η*w ≤ ξ X}) (measure_mono ?_) (le_trans ?_ hε)
  · rintro X ⟨h,a,hh,hh',hbad⟩
    exact le_of_lt (lt_of_add_lt_add_left (hbad.trans_le (hx X h a hh hh')))
  · rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ?_ (mul_pos hη hw))
    exact ((mul_meas_ge_le_integral_of_nonneg (.of_forall hp) hi _).trans he).trans_eq
      (by unfold w; ring)

end OracleCount.RegularSecond.Continuous
