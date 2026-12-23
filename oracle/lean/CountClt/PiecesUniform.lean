module

public import CountClt.PiecesCutter
public import CountClt.DefectVar
public import CountClt.OuterCuts
import CountClt.PiecesDefect
import CountClt.RunProb
import Mathlib.Tactic

/-! # The variance of a count, with constants for a family of densities

`window_variance_unif`: the variance of the count of an interval is at most C times its length times
n. The constants C, b and the first n serve all densities with the same bounds for the values, the
slopes and the steep parts of the bins. The proof is that of `defect_variance`, with cuts from
`exists_local_cutter` and sizes from `envelope_at`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open AlmostSure GeneralPilot

/-- `exists_tools` for all densities with the same bounds. -/
theorem exists_tools_unif {lo hi S κ Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hκ : 0 < κ)
    (hΛ : 1 ≤ Λ) : ∃ (b C c : ℝ) (M : ℕ → ℝ), 0 < b ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ f : ℝ → ℝ, Bounds f lo hi S → Continuous f → H1Density f → KinkedAt f κ Λ univ →
        [IsProbabilityMeasure (densLaw f)] → Tools f b C c M n := by
  obtain ⟨B, hB, hrun⟩ := run_prob_two_unif hhi.le 0
  obtain ⟨b, p, G, τ, hb, hp, hK⟩ := exists_local_cutter (S := S) hlo hhi hκ hΛ hB
  obtain ⟨C, c, hC, hc, hr⟩ := hrun b p hb hp 0 le_rfl
  have hT' : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨b, C, c, fun q => 8^q*|envCell lo hi S (b/4) q|, hb, hC, hc, ?_⟩
  filter_upwards [hK, eventually_gt_atTop 0, hT'.eventually_ge_atTop (max 1 (1/(lo*(b/4))))]
    with n hK hn hT1 f hbd hf hd hU _
  have hK := hK f univ hbd hf hd hU
  have hself : densLaw f ≤ 2 • densLaw f := by
    rw [two_smul]; exact Measure.le_add_right le_rfl
  have hC' : Cutter f b B p (G f univ) (τ f univ) n :=
    ⟨fun c d h => hK.event c d h (subset_univ _), fun c d h => hK.likely c d h (subset_univ _),
      fun c d h => hK.own c d h (subset_univ _), fun c d h => hK.middle c d h (subset_univ _),
      fun c d h => hK.cut c d h (subset_univ _)⟩
  refine tools_at hf hd hb hn hC' (fun k y hy _ _ Q _ W W' hW hW' he =>
    hr n hn f hd hbd.high (G f univ) hC'.event k y hy (densLaw f) hself (fun x _ => by simp)
      (fun j hj => hC'.likely _ _ (hy j hj)) (densLaw f) hself (fun x _ => by simp)
      Q W W' hW hW' he) fun k y h0 h1 h2 h3 => ?_
  have e : (n:ℝ)^(-(1/3):ℝ) = ((n:ℝ)^(1/3:ℝ))⁻¹ := Real.rpow_neg (by positivity) _
  have hn' : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := (cube_scale n).2.1
  rw [e] at h3
  simp only [e] at h2 ⊢
  set T := (n:ℝ)^(1/3:ℝ)
  have hT2 : 1 ≤ T := (le_max_left _ _).trans hT1
  have hT3 : 1/(lo*(b/4)) ≤ T := (le_max_right _ _).trans hT1
  have hT0 : 0 < T := by linarith
  have hlarge : 1 ≤ lo*(b/4)*T^2 := by
    rw [div_le_iff₀ (by positivity)] at hT3
    nlinarith [mul_pos hlo hb]
  obtain ⟨Y, hY, hw⟩ := envelope_at hbd hf hd (show 0 < b/4 by positivity) hT2 hn' hlarge h0 h1
    (by rwa [← div_eq_mul_inv] at h3)
  have h4 : 0 ≤ y k - y 0 := le_trans (by positivity) h3
  have h5 : y k - y 0 ≤ k*(2*b*T⁻¹) := by
    rw [← Finset.sum_range_sub y k]
    exact (Finset.sum_le_sum fun j hj => h2 j (Finset.mem_range.mp hj)).trans (by simp)
  have h6 : T^2*(y k - y 0)/(b/4) ≤ 8*(k*T) := by
    rw [div_le_iff₀ (by positivity)]
    calc T^2*(y k - y 0) ≤ T^2*(k*(2*b*T⁻¹)) := by gcongr
      _ = 2*b*k*T*(T*T⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hT0.ne']; ring
  refine ⟨Y, hY.weaken fun q => ?_, ?_⟩
  · calc _ ≤ (T^2*(y k - y 0)/(b/4))^q*|envCell lo hi S (b/4) q| := by gcongr; exact le_abs_self _
      _ ≤ (8*(k*T))^q*|envCell lo hi S (b/4) q| := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · filter_upwards [hw] with w hw a c ha hc hac win hwin
    have hac' : b/4 ≤ T*(c-a) := by
      rw [← div_eq_mul_inv, div_le_iff₀' hT0] at hac; exact hac
    have h7 : 0 < T*(c-a) := lt_of_lt_of_le (by positivity) hac'
    have hlt : a < c := by linarith [pos_of_mul_pos_right h7 hT0.le]
    have := (seg_le_env hwin hf hn hT0 (show 0 < b/4 by positivity) (hY.nonneg w) hw ha hc
      (.inr hac')).2
    rwa [seg_pos hlt] at this

/-- **The variance of the count of an interval**, for all densities with the same bounds. -/
theorem window_variance_unif {lo hi S κ Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hκ : 0 < κ)
    (hΛ : 1 ≤ Λ) : ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ f : ℝ → ℝ, Bounds f lo hi S → Continuous f → H1Density f → KinkedAt f κ Λ univ →
        ∀ u v, 0 ≤ u → v ≤ 1 → b ≤ (n:ℝ)^(1/3:ℝ)*(v - u) → ∀ win, IsWin win →
          Var[win f n u v; poissonSample (densLaw f) n] ≤ C*(v-u)*n := by
  obtain ⟨b, C, c, M, hb, hC, hc, h⟩ := exists_tools_unif (S := S) hlo hhi hκ hΛ
  refine ⟨b, |defectConst C c M / b|, hb, abs_nonneg _, ?_⟩
  filter_upwards [h] with n h f hbd hf hd hU u v hu hv huv win hw
  have := hd.prob
  have hT := h f hbd hf hd hU
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hT.npos) _
  have h3 : 0 < v - u := pos_of_mul_pos_right (hb.trans_le huv) hT0.le
  refine (window_variance_at hT hf hb hC.le hc hw hu hv huv).trans ?_
  gcongr
  exact le_abs_self _

end OracleCount.CLT
