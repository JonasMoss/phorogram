import CountCurve.PackedMean
import HistogramAIC.Support

/-! # Supporting prices and the packed end of the limiting curve -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local

/-- The mean cost of the grid of unit bins. -/
def flat (θ F : ℝ → ℝ) (q : ℝ) : ℝ := ∫ y in (0:ℝ)..1, F y * unit (θ y) q

variable {θ F : ℝ → ℝ} {m M Θ p q : ℝ} (P : Profile θ F m M Θ)
include P

theorem Profile.unit_cont (hq : |q| ≤ 1/2) : Continuous fun y => F y * unit (θ y) q := by
  have h1 : Continuous fun y => ((θ y, 0) : ℝ × ℝ) := P.slope_cont.prodMk continuous_const
  have h3 := CountCurve.mean_cont hq 1
  have h2 := h3.comp h1
  simp only [Function.comp_def] at h2
  exact P.height_cont.mul h2

theorem Profile.flat_affine (hq : |q| ≤ 1/2) :
    flat θ F q + flat θ F (-q) = 2*flat θ F 0 := by
  have hq' : |-q| ≤ 1/2 := by rwa [abs_neg]
  unfold flat
  rw [← intervalIntegral.integral_add ((P.unit_cont hq).intervalIntegrable _ _)
    ((P.unit_cont hq').intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have := unit_affine (θ y) hq
  rw [← mul_add, this]; ring

theorem Profile.curve_packed (hq : |q| ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, 0 ≤ B ∧ ∀ p, B ≤ p → flat θ F q - ε ≤ curve θ F (-p) q + p := by
  have hlim : Tendsto (fun p : ℝ => curve θ F (-p) q + p) atTop (𝓝 (flat θ F q)) := by
    have e : ∀ p : ℝ, curve θ F (-p) q + p =
        ∫ y in (0:ℝ)..1, F y * (H (θ y) (-(p/F y)) q + p/F y) := fun p => by
      have h1 : (∫ y in (0:ℝ)..1, (F y * H (θ y) (-p/F y) q + p)) = curve θ F (-p) q + p := by
        rw [intervalIntegral.integral_add (P.H_int (-p) hq) intervalIntegrable_const]
        simp [curve]
      rw [← h1]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have := (P.F_pos y).ne'
      simp only [neg_div]; field_simp
    simp only [e]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => M*(Θ^2 + 1800*V) + |(0:ℝ)|) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun p => ?_
      have h1 := P.H_meas (-p) hq
      have : (fun y => F y * (H (θ y) (-(p/F y)) q + p/F y)) =
          fun y => F y * H (θ y) (-p/F y) q + p := by
        funext y
        have := (P.F_pos y).ne'
        rw [neg_div]; field_simp
      rw [this]
      exact (h1.add_const p).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 0] with p hp
      refine ae_of_all _ fun y _ => ?_
      have hF := P.F_pos y
      have hpF : 0 ≤ p/F y := by positivity
      rw [Real.norm_eq_abs]
      have a1 := H_price_le (θ y) 0 (-(p/F y)) hq
      rw [zero_sub, neg_neg, abs_of_nonneg hpF] at a1
      have a2 := H_low (θ y) 0 hq
      have a3 := packed_high (θ y) (p/F y) hq
      have a4 := mean_one (θ y) 0 hq one_pos
      norm_num at a4 a2
      refine P.bound 0 y (by simp; linarith) ?_
      simp only [zero_div, abs_zero, add_zero]
      exact a3.trans a4
    · refine ae_of_all _ fun y _ => Tendsto.const_mul _ ?_
      have hF := P.F_pos y
      refine Metric.tendsto_atTop.mpr fun r hr => ?_
      obtain ⟨B, _, hB⟩ := packed_low (θ y) hq (half_pos hr)
      refine ⟨B*F y, fun p hp => ?_⟩
      have h1 := hB (p/F y) ((le_div_iff₀ hF).mpr hp)
      have h2 := packed_high (θ y) (p/F y) hq
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨B, hB⟩ := (hlim.eventually (lt_mem_nhds (show flat θ F q - ε < flat θ F q by
    linarith))).exists_forall_of_atTop
  exact ⟨max B 0, le_max_right _ _, fun p hp => (hB p ((le_max_left _ _).trans hp)).le⟩

/-- A supporting price for each interior number of bins, in a bounded range. -/
theorem Profile.support {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) : ∃ B, 0 ≤ B ∧
    ∀ z, δ ≤ z → z ≤ 1-ρ → ∃ p, |p| ≤ B ∧ ∀ s, curve θ F s 0 ≤ curve θ F p 0 + (s-p)*z := by
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hM : 0 < M := (P.F_pos 0).trans_le (P.high 0)
  have hV := V_nonneg
  have up : ∀ (k : ℕ), 0 < k → ∀ s, curve θ F s 0 ≤ M*(Θ^2*k^2 + 1800*V) + s/k := by
    intro k hk s
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have h := intervalIntegral.integral_mono_on zero_le_one (P.H_int s h0)
      (intervalIntegrable_const (c := M*(Θ^2*k^2 + 1800*V) + s/k)) fun y _ => by
        have hF := P.F_pos y
        have a1 := mul_le_mul_of_nonneg_left (HistogramAIC.price_upper (θ y) (s/F y) hk) hF.le
        have a2 : θ y^2 ≤ Θ^2 := by
          rw [← sq_abs (θ y)]; exact pow_le_pow_left₀ (abs_nonneg _) (P.slope y) 2
        have a3 : F y * (θ y^2*k^2/6 + 1800*V) ≤ M*(Θ^2*k^2 + 1800*V) := by
          refine mul_le_mul (P.high y) ?_ (by positivity) hM.le
          have := mul_le_mul_of_nonneg_right a2 (sq_nonneg (k:ℝ))
          have : 0 ≤ Θ^2*(k:ℝ)^2 := by positivity
          linarith
        have a4 : F y * (s/F y/k) = s/k := by field_simp
        rw [mul_add, a4] at a1
        linarith
    simpa [curve] using h
  have low : -(M*(Θ^2 + 1800*V)) ≤ curve θ F 0 0 := by
    have h := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (c := -(M*(Θ^2 + 1800*V)))) (P.H_int 0 h0) fun y _ => by
        have := (abs_le.mp (P.bound 0 y (H_low (θ y) (0/F y) h0) (H_high _ _ h0))).1
        simpa using this
    simpa [curve] using h
  set L := M*(Θ^2 + 1800*V) with hL
  have hL0 : 0 ≤ L := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (2/δ)
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1/(k:ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ hk0]; rw [div_lt_iff₀ hδ] at hk; linarith
  set A := M*(Θ^2*k^2 + 1800*V)
  have hA : 0 ≤ A := by positivity
  let B := (A+L)/(δ/2) + 2*L/ρ
  have hB : 0 ≤ B := by positivity
  refine ⟨B, hB, fun z hz hz' => ?_⟩
  let G := fun s => curve θ F s 0 - s*z
  have hc : Continuous fun s => curve θ F s 0 := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    have a := P.curve_price x y h0
    have b := P.curve_price y x h0
    rw [abs_sub_comm] at b
    rw [abs_le]; constructor <;> linarith
  have hG : Continuous G := hc.sub (continuous_id.mul continuous_const)
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show -B ≤ B by linarith)) hG.continuousOn
  refine ⟨p, abs_le.mpr hp, fun s => ?_⟩
  suffices G s ≤ G p by simp only [G] at this; linarith
  by_cases hs : s ∈ Icc (-B) B
  · exact hmax hs
  refine le_trans ?_ (hmax (show (0:ℝ) ∈ Icc (-B) B from ⟨by linarith, hB⟩))
  have g0 : -L ≤ G 0 := by simpa [G] using low
  refine le_trans ?_ g0
  simp only [G]
  rcases le_or_gt B s with h | h
  · have h1 := up k (by exact_mod_cast hk0) s
    have hs0 := hB.trans h
    have h2 : s/k ≤ s*(δ/2) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hk1 hs0
    have h3 : (A+L)/(δ/2) ≤ s := le_trans (le_add_of_nonneg_right (by positivity)) h
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 := mul_le_mul_of_nonneg_left hz hs0
    linarith
  · have h5 : s ≤ -B := by
      by_contra hn; exact hs ⟨(not_le.mp hn).le, h.le⟩
    have h1 := up 1 one_pos s
    norm_num at h1
    have h6 : 2*L/ρ ≤ B := le_add_of_nonneg_left (by positivity)
    have h3 : 2*L/ρ ≤ -s := h6.trans (by linarith)
    rw [div_le_iff₀ hρ] at h3
    have h4 := mul_le_mul_of_nonneg_left hz' (show 0 ≤ -s by linarith)
    linarith

end OracleCount.CountCurve
