module

public import PhiFinite.SumsMain
import Mathlib.Tactic

/-! # The local law for all small penalties

`LocalLaw` gives one penalty e for each tolerance. For the limit of the kinks as e → 0 it is needed
for all small e. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- **Proposition 4 for all small e.** The proof is that of `local_law_of`, which keeps only one
e. -/
theorem local_law_small (hw : WindowSums) (hs : EndsSmall) : ∀ ε : ℝ, 0 < ε → ∃ e₀ : ℝ, 0 < e₀ ∧
    e₀ ≤ 1 ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∃ (δ₀ : ℝ) (N : ℕ), 0 < δ₀ ∧ 0 < N ∧ Even N ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ m : ℕ in atTop,
      |dgap (1 / (2*δ)) - 2 * √(1/2) * gammaTwo *
        ∫ θ in (0:ℝ)..1, winMean m θ fun T => beta δ e (odds N T) (N*m)| ≤ ε := by
  intro ε hε
  let x := min 1 (ε/22)
  have hx : 0 < x := lt_min one_pos (by positivity)
  have hx1 : 22*x ≤ ε := by linarith [min_le_right 1 (ε/22)]
  obtain ⟨θ₀, e₀, hθ₀, hθ₁, hθx, he₀, he₀1, δ₁, L, hδ₁, -, hs⟩ := hs x hx
  obtain ⟨e₁, he₁, -, hw⟩ := slope_law_of hw θ₀ x hθ₀ hθ₁ hx
  refine ⟨min (min e₀ e₁) (x^2), by positivity,
    ((min_le_left _ _).trans (min_le_left _ _)).trans he₀1, fun e he hee => ?_⟩
  have hee₀ : e ≤ e₀ := hee.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he1 : e ≤ 1 := hee₀.trans he₀1
  have hse : √e ≤ x := Real.sqrt_le_iff.2 ⟨hx.le, hee.trans (min_le_right _ _)⟩
  obtain ⟨δ₀, N, hδ₀, hN, hN2, hw⟩ := hw e he
    (hee.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨min δ₀ δ₁, N, lt_min hδ₀ hδ₁, hN, hN2, fun δ hδ hδ' => ?_⟩
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 hN
  have t1 : Tendsto (fun m : ℕ => δ * ((N*m : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hN)).const_mul_atTop hδ
  filter_upwards [hw δ hδ (hδ'.trans (min_le_left _ _)), dgap_cost hδ he he1 hx hN hN2,
    t1.eventually_ge_atTop L, eventually_gt_atTop 0] with m hw hd hL hm
  obtain ⟨s1, s2⟩ := hs e δ N m he hee₀ hδ (hδ'.trans (min_le_right _ _)) hN hN2 hL
  dsimp only at hw s1 s2
  have hmr : (0:ℝ) < m := Nat.cast_pos.2 hm
  have hq : 0 < √δ := Real.sqrt_pos.2 hδ
  have e0 : odds N ∅ = ∅ := by ext k; simp [odds]
  have m1 := (winMean_ends hδ he hN2 m hθ₀.le (by linarith)).1
  have m2 := (winMean_ends hδ he hN2 m (θ := 1-θ₀) (by linarith) (by linarith)).2
  set ℓ := δ * ((N*m : ℕ) : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by rw [hℓ]; push_cast; positivity
  let F (T : Finset ℕ) : ℝ := meanCost δ e (odds N T) (N*m)
  let b (T : Finset ℕ) : ℝ := beta δ e (odds N T) (N*m)
  let f' (θ : ℝ) : ℝ := ∑ c ∈ Finset.range m, winMean m θ fun T => F (insert c T) - F (T.erase c)
  let β (θ : ℝ) : ℝ := winMean m θ b
  have cb : Continuous β := winMean_continuous m b
  have cf : Continuous f' := continuous_finsetSum _ fun c _ => winMean_continuous m _
  have ib (u v : ℝ) : IntervalIntegrable β volume u v := cb.intervalIntegrable u v
  let a := 2*gammaTwo*√δ*ℓ
  have hg := gammaTwo_pos
  have hg1 := gammaTwo_le
  have ha : 0 < a := by positivity
  have haz : a ≤ 2*1*√δ*ℓ := by
    have h1 := mul_le_mul_of_nonneg_right hg1 (mul_nonneg hq.le hℓ0.le)
    simp only [a]; linarith
  -- the inner part
  have i1 : ∫ θ in θ₀..(1-θ₀), f' θ = winMean m (1-θ₀) F - winMean m θ₀ F :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => winMean_deriv m F θ)
      (cf.intervalIntegrable _ _)
  have i2 : |∫ θ in θ₀..(1-θ₀), (f' θ - a * β θ)| ≤ x*√δ*ℓ := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := x*√δ*ℓ)
      fun θ hθ => ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at hθ
      exact hw θ ⟨hθ.1.le, hθ.2⟩
    · refine mul_le_of_le_one_right (by positivity) ?_
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) ((ib _ _).const_mul a),
    intervalIntegral.integral_const_mul, i1] at i2
  -- the ends
  have hβ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : 0 ≤ β θ ∧ β θ ≤ 3 := by
    have h2 (T : Finset ℕ) : 0 ≤ b T ∧ b T ≤ 3 :=
      beta_bound hδ he he1 (S := odds N T) (fun k hk => hk.1) (N*m)
    have h3 := winMean_mono (m := m) h0 h1 fun T _ => (h2 T).1
    have h4 := winMean_mono (m := m) h0 h1 fun T _ => (h2 T).2
    rw [winMean_const] at h3 h4
    exact ⟨h3, h4⟩
  have i3 {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1) :
      0 ≤ ∫ θ in u..v, β θ ∧ ∫ θ in u..v, β θ ≤ 3*(v-u) := by
    constructor
    · exact intervalIntegral.integral_nonneg huv fun θ hθ =>
        (hβ θ (h0.trans hθ.1) (hθ.2.trans h1)).1
    · refine (intervalIntegral.integral_mono_on huv (ib _ _)
        (intervalIntegrable_const (c := (3:ℝ))) fun θ hθ =>
          (hβ θ (h0.trans hθ.1) (hθ.2.trans h1)).2).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  obtain ⟨b1, b2⟩ := i3 le_rfl hθ₀.le (by linarith)
  obtain ⟨b3, b4⟩ := i3 (u := 1-θ₀) (v := 1) (by linarith) (by linarith) le_rfl
  have i4 : ∫ θ in (0:ℝ)..1, β θ = (∫ θ in (0:ℝ)..θ₀, β θ) + (∫ θ in θ₀..(1-θ₀), β θ) +
      ∫ θ in (1-θ₀)..1, β θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ib _ _) (ib _ _),
      intervalIntegral.integral_add_adjacent_intervals (ib _ _) (ib _ _)]
  let I := ∫ θ in (0:ℝ)..1, β θ
  let D := F (Finset.range m) - F ∅
  let z := √δ*ℓ
  have hz : 0 < z := by positivity
  have k1 : |D - a*I| ≤ 15*x*z := by
    have h1 : a*(∫ θ in (0:ℝ)..θ₀, β θ) ≤ 6*x*z := by
      calc a*(∫ θ in (0:ℝ)..θ₀, β θ) ≤ (2*1*√δ*ℓ)*(3*x) := by
            refine mul_le_mul haz (b2.trans (by linarith)) b1 (by positivity)
        _ = _ := by ring
    have h2 : a*(∫ θ in (1-θ₀)..1, β θ) ≤ 6*x*z := by
      calc a*(∫ θ in (1-θ₀)..1, β θ) ≤ (2*1*√δ*ℓ)*(3*x) := by
            refine mul_le_mul haz (b4.trans (by linarith)) b3 (by positivity)
        _ = _ := by ring
    have h3 := mul_nonneg ha.le b1
    have h4 := mul_nonneg ha.le b3
    have h5 : a*I = a*(∫ θ in (0:ℝ)..θ₀, β θ) + a*(∫ θ in θ₀..(1-θ₀), β θ) +
        a*(∫ θ in (1-θ₀)..1, β θ) := by
      change a*(∫ θ in (0:ℝ)..1, β θ) = _
      rw [i4]; ring
    have h6 : x*√δ*ℓ = x*z := by ring
    have h7 : 0 ≤ x*z := by positivity
    rw [h6] at i2 s1 s2
    change F ∅ ≤ winMean m θ₀ F at m1
    change winMean m (1-θ₀) F ≤ F (Finset.range m) at m2
    change winMean m θ₀ F - F ∅ ≤ x*z at s1
    change F (Finset.range m) - winMean m (1-θ₀) F ≤ x*z at s2
    rw [abs_le] at i2 ⊢
    change -(15*x*z) ≤ F (Finset.range m) - F ∅ - a*I ∧ F (Finset.range m) - F ∅ - a*I ≤ 15*x*z
    rw [h5]
    constructor <;> linarith [i2.1, i2.2]
  have k2 : |D/z - 2*gammaTwo*I| ≤ 15*x := by
    have h1 : D/z - 2*gammaTwo*I = (D - a*I)/z := by simp only [a, z]; field_simp
    rw [h1, abs_div, abs_of_pos hz, div_le_iff₀ hz]
    exact k1
  have hr : √(1/2:ℝ) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  have k3 : |√(1/2)*(D/z) - 2*√(1/2)*gammaTwo*I| ≤ 15*x := by
    rw [show √(1/2)*(D/z) - 2*√(1/2)*gammaTwo*I = √(1/2)*(D/z - 2*gammaTwo*I) by ring, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans k2
  have k4 : |dgap (1/(2*δ)) - √(1/2)*(D/z)| ≤ 7*x := by
    have h1 : D = meanCost δ e (odds N (Finset.range m)) (N*m) - meanCost δ e ∅ (N*m) := by
      simp only [D, F, e0]
    rw [h1]
    exact hd.trans (by linarith)
  change |dgap (1/(2*δ)) - 2*√(1/2)*gammaTwo*I| ≤ ε
  rw [abs_le] at k3 k4 ⊢
  constructor <;> linarith [k3.1, k3.2, k4.1, k4.2]

end OracleCount.PhiFinite
