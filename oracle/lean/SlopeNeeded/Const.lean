module

public import SlopeNeeded.Count
import Mathlib.Tactic

/-! # The constants, short bins with a small loss, and Lebesgue points -/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
open NoUniform FrequencyRule PilotFine

variable {f g φ : ℝ → ℝ} {a t lo hi H x : ℝ}

/-- The constants of a window exist if the two slopes differ. -/
theorem exists_size (ha : a ≠ 0) (ht : t ≠ a) (hlo : 0 < lo) (hhi : 1 ≤ hi) (hH : 1 ≤ H) :
    ∃ σ θ L h κ ϑ d μ, ∃ M : ℕ, 0 < θ ∧ θ ≤ 1 ∧ θ*(t-a) = σ ∧ Size a σ lo hi H L h κ ϑ d μ M := by
  have ha' := abs_pos.mpr ha
  have hta := abs_pos.mpr (sub_ne_zero.mpr ht)
  let L := 1 + 32*H*hi^2/|a|
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL2 : 32*H*hi^2 ≤ |a| * L := by
    simp only [L]; rw [mul_add, mul_div_cancel₀ _ ha'.ne']; linarith
  let μ := (2*L+hi)/lo
  have hμ : 0 < μ := by positivity
  let ℓ := 2000*μ
  have hℓ : 0 < ℓ := by positivity
  let θ := 1/(1+|t-a| * ℓ^2)
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  let σ := θ*(t-a)
  have hσ0 : σ ≠ 0 := mul_ne_zero hθ.ne' (sub_ne_zero.mpr ht)
  have hσ := abs_pos.mpr hσ0
  have hσ1 : |σ| * ℓ^2 ≤ 1 := by
    simp only [σ, θ]
    rw [abs_mul, abs_of_pos hθ, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div,
      div_le_one (by positivity)]
    linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (max (max 1 ℓ) (300*(|a|+|σ|)/|σ|))
  have hM1 : (1:ℝ) ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hM2 : ℓ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM3 : 300*(|a|+|σ|)/|σ| ≤ M := (le_max_right _ _).trans hM
  have hM0 : (0:ℝ) < M := by linarith
  let h := ℓ/(2*M)
  have hh : 0 < h := by positivity
  have eℓ : 2*(M:ℝ)*h = ℓ := by simp only [h]; field_simp
  let κ := min 1 (|σ| * ℓ*h/1200)
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  let d := 4*L + 2*(hi*h) + hi*(2*M*h)
  have hd : 0 < d := by positivity
  let ϑ := min (|a|/4) (|σ| * ℓ*lo/(1200*d))
  have hϑ : 0 < ϑ := lt_min (by positivity) (by positivity)
  refine ⟨σ, θ, L, h, κ, ϑ, d, μ, M, hθ, hθ1, rfl, ⟨⟨ha, hL, hhi, hH, ?_, ?_⟩, hlo, hσ0,
    by exact_mod_cast hM1, hh, ?_, hκ, min_le_left _ _, hϑ, min_le_left _ _, rfl, rfl, ?_, ?_, ?_⟩⟩
  · nlinarith [sq_nonneg hi]
  · nlinarith [mul_pos ha' (show 0 < L by linarith)]
  · simp only [h]; rw [div_le_one (by positivity)]; linarith
  · rw [eℓ]; simp only [ℓ]; linarith
  · rw [eℓ]
    have k1 : 2*(|a|+|σ|)*h ≤ |σ| * ℓ/300 := by
      rw [div_le_iff₀ hσ] at hM3
      have := mul_le_mul_of_nonneg_right hM3 hh.le
      have e : |σ| * ℓ = 2*(M*|σ| * h) := by rw [← eℓ]; ring
      rw [e]; linarith
    have k2 : 4*κ/h ≤ |σ| * ℓ/300 := by
      rw [div_le_iff₀ hh]
      have : κ ≤ |σ| * ℓ*h/1200 := min_le_right _ _
      linarith
    have k3 : 4*(ϑ*(d/lo)) ≤ |σ| * ℓ/300 := by
      have h1 : ϑ ≤ |σ| * ℓ*lo/(1200*d) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ d/lo by positivity)
      have e : |σ| * ℓ*lo/(1200*d)*(d/lo) = |σ| * ℓ/1200 := by field_simp
      rw [e] at this; linarith
    linarith
  · rw [eℓ]; exact hσ1

/-- Bins of length at most β/T with a small loss. -/
theorem exists_short (hD : Dens f g) {c : ℝ} (hc : 0 < c) : ∃ β₀ > 0, ∀ β ≥ β₀, ∀ᶠ T : ℝ in atTop,
    ∀ (n : ℕ) (X : Fin n → ℝ), (n:ℝ) = T^3 → Reg f X → (∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ T) →
      ∃ C, Short (β/T) C ∧ lossOf f X C ≤ c := by
  have hϱ := Real.sqrt_pos.mpr hc
  set ϱ := √c with hϱd
  refine ⟨12/ϱ, by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ) 1) hD.cont.continuousOn)
    (ϱ/2) (half_pos hϱ)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop β, eventually_ge_atTop (β/δ)]
    with T hT1 hTβ hTδ n X hn hX hg
  have hT : 0 < T := by linarith
  have hh : 0 < β/T := by positivity
  have hh1 : β/T ≤ 1 := (div_le_one hT).mpr hTβ
  have hhδ : β/T ≤ δ := by
    rw [div_le_iff₀ hδ] at hTδ; rw [div_le_iff₀ hT]; linarith
  have ht (x) (h0 : 0 ≤ x) (h1 : x ≤ 1) : T*prim f x ∈ Icc (0:ℝ) T := by
    have a1 := mul_le_mul_of_nonneg_left (hD.mono h0) hT.le
    have a2 := mul_le_mul_of_nonneg_left (hD.mono h1) hT.le
    rw [prim_zero, mul_zero] at a1
    rw [hD.prim_one, mul_one] at a2
    exact ⟨a1, a2⟩
  obtain ⟨C, hC⟩ := fit_equal (X := X) (w := β/T) (ϱ := ϱ) (u := 0) (v := 1) hD.cont hh
    (by linarith) fun l r hl hr h1 h2 => by
      have hlr : l < r := by linarith
      refine ⟨hlr, h2, ϱ/2, 6/β, by positivity, by positivity, ?_, fun x hx => ?_, ?_⟩
      · have : 6/β ≤ ϱ/2 := by
          rw [ge_iff_le, div_le_iff₀ hϱ] at hβ
          rw [div_le_iff₀ hβ0]; linarith
        linarith
      · have := hu x ⟨hl.trans hx.1, hx.2.trans hr⟩ l ⟨hl, hlr.le.trans hr⟩ (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
        rwa [Real.dist_eq] at this
      · have b1 := abs_le.mp (hD.discr_close' hT hn hX l)
        have b2 := abs_le.mp (hD.discr_close' hT hn hX r)
        have b3 := abs_le.mp (hg _ (ht r (by linarith) hr) _ (ht l hl (by linarith)))
        have b4 : 1/T ≤ 1 := (div_le_one hT).mpr hT1
        have b5 : |T^2*massErr f X l r| ≤ 3*T := by
          rw [discr_mass hlr.le, abs_le]; constructor <;> linarith
        rw [abs_mul, abs_of_pos (by positivity : 0 < T^2)] at b5
        have b6 : |massErr f X l r| ≤ 3/T := by
          rw [le_div_iff₀ hT]; exact le_of_mul_le_mul_left (by linarith) hT
        refine b6.trans ?_
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6/β by positivity)
        refine le_of_eq_of_le ?_ this
        field_simp; norm_num
  refine ⟨C, ⟨⟨hC.patch.proper, hC.patch.knots, hC.patch.sep, hC.patch.covers⟩, hC.short⟩, ?_⟩
  have := hC.loss
  rwa [sub_zero, one_mul, hϱd, Real.sq_sqrt hc.le] at this

/-- Means of |φ - φ(x)| over small intervals around x are small. -/
def LebPoint (φ : ℝ → ℝ) (x : ℝ) : Prop := ∀ ω > 0, ∃ δ > 0, ∀ A B, A ≤ x → x ≤ B → A < B →
  x-δ < A → B < x+δ → ∫ y in A..B, |φ y - φ x| ≤ ω*(B-A)

theorem ae_lebPoint (hφ : SqInt φ) : ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → LebPoint φ x := by
  filter_upwards [(hφ.int 0 1).ae_hasDerivAt_integral, (hφ.sq 0 1).ae_hasDerivAt_integral]
    with x h1 h2 hx ω hω
  rw [uIcc_of_le zero_le_one] at h1 h2
  have d1 := h1 hx 0 (by simp)
  have d2 := h2 hx 0 (by simp)
  set a := φ x
  have hsq (u v : ℝ) : IntervalIntegrable (fun y => (φ y - a)^2) volume u v := by
    have : (fun y => (φ y - a)^2) = fun y => φ y ^ 2 - 2*a*φ y + a^2 := by ext y; ring
    rw [this]
    exact ((hφ.sq _ _).sub ((hφ.int _ _).const_mul _)).add intervalIntegrable_const
  have d3 : HasDerivAt (fun u => ∫ y in (0:ℝ)..u, (φ y - a)^2) 0 x := by
    have e : (fun u => ∫ y in (0:ℝ)..u, (φ y - a)^2) =
        fun u => (∫ y in (0:ℝ)..u, φ y ^ 2) - 2*a*(∫ y in (0:ℝ)..u, φ y) + u*a^2 := by
      funext u
      have : (fun y => (φ y - a)^2) = fun y => φ y ^ 2 - 2*a*φ y + a^2 := by ext y; ring
      rw [this, intervalIntegral.integral_add ((hφ.sq _ _).sub ((hφ.int _ _).const_mul _))
        intervalIntegrable_const, intervalIntegral.integral_sub (hφ.sq _ _)
        ((hφ.int _ _).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [e]
    refine ((d2.sub (d1.const_mul (2*a))).add ((hasDerivAt_id' x).mul_const (a^2))).congr_deriv ?_
    ring
  obtain ⟨δ, hδ, h⟩ := deriv_bound d3 (show 0 < ω^2 by positivity)
  refine ⟨δ, hδ, fun A B hA hB hAB hA' hB' => ?_⟩
  have h3 := h A B hA hB hA' hB'
  rw [zero_mul, sub_zero, intervalIntegral.integral_interval_sub_left (hsq _ _) (hsq _ _)] at h3
  have i1 : IntervalIntegrable (fun y => |φ y - a|) volume A B :=
    ((hφ.int A B).sub intervalIntegrable_const).abs
  have h4 := integral_cauchy hAB i1 (by simpa only [sq_abs] using hsq A B)
  simp only [sq_abs] at h4
  have hw := sub_pos.mpr hAB
  refine le_of_sq_le_sq (h4.trans ?_) (by positivity)
  have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3) hw.le
  linarith

end OracleCount.SlopeNeeded
