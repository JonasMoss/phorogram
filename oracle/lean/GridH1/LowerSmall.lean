module

public import GridH1.FewLoss
public import GridH1.LowerPath

/-! # The lower bound for G between n^{1/3} and a multiple of it

A partition of loss of order n^{-2/3} exists on the grid, and a partition into m bins has loss at
least c/m². Hence m is at least of order n^{1/3}. Here f may have zeros. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ}

theorem lower_small (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {D δ : ℝ} (hD1 : 1 ≤ D)
    (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ D*(n:ℝ)^(1/3:ℝ) →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*gridOrder n G} ≤ δ := by
  obtain ⟨c₂, hc₂, hfew⟩ := few_bins_loss hD hne
  let C₁ := 4*(∫ x in (0:ℝ)..1, g x ^ 2) + 4
  have hC₁ : 0 < C₁ := by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one' ℝ)
      fun x => sq_nonneg (g x)
    unfold C₁; positivity
  let κ := √(c₂*δ/(2*C₁))
  have hκ : 0 < κ := by positivity
  have hκ2 : κ^2 = c₂*δ/(2*C₁) := sq_sqrt (by positivity)
  have hD0 : 0 < D := by linarith
  refine ⟨κ/(4*D), by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (2/κ)] with n hT1 hTκ G hG hGD
  obtain ⟨-, hn, -⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by linarith
  have hn' : (0:ℝ) < n := by rw [hn]; positivity
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  obtain ⟨Y, -, hY0, hYi, hYm, hYc⟩ := grid_cheap_all (n := n) (G := G) hD hT1 hn hG
  refine dens_markov hD (E := univ) (by simp; positivity) hYi hY0
    (by positivity : 0 < 2*C₁/δ*T) (hYm.trans (le_of_eq (by change C₁*T = _; field_simp))) ?_
  refine Eventually.of_forall fun X _ hYX => ?_
  obtain ⟨B, hB, hcount, hne'⟩ := min_no_empty hD.cont X hG0
  obtain ⟨m, t, s⟩ := hB.1.gridSeq hG0
  have hm := seq_le_twice s hG0 X hne'
  have hm' : (m:ℝ) ≤ 2*gridMinOf f G X + 1 := by rw [hcount]; exact_mod_cast hm
  obtain ⟨C, hC, hl⟩ := hYc X
  have h1 := hfew n X B hB.1.free m (s.pos hG0) (seq_card s)
  have h2 : (n:ℝ)*lossOf f X B ≤ 2*C₁/δ*T :=
    ((mul_le_mul_of_nonneg_left (gridFit_lossOf hD.cont hB hC) hn'.le).trans hl).trans hYX.le
  have h3 : κ*T ≤ m := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Nat.cast_nonneg m) ?_
    have h4 : T^3*c₂ ≤ (m:ℝ)^2*(2*C₁/δ*T) := by
      calc T^3*c₂ = n*c₂ := by rw [hn]
        _ ≤ n*((m:ℝ)^2*lossOf f X B) := by gcongr
        _ = (m:ℝ)^2*(n*lossOf f X B) := by ring
        _ ≤ _ := by gcongr
    have h5 : 0 < 2*C₁/δ*T := by positivity
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h4) h5
    rw [mul_pow, hκ2]; field_simp
  have hJ : gridOrder n G ≤ D*T := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have hq := criticalSize_pos hn0 hG0
    have hq1 : 1 ≤ criticalSize n G := by
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hq.le ?_
      rw [criticalSize_pow, one_pow, le_div_iff₀ hn', one_mul, hn]; gcongr
    have h4 := gridOrder_sq hn0 hG0 hT hn
    calc gridOrder n G^2 = gridOrder n G^2*1 := (mul_one _).symm
      _ ≤ gridOrder n G^2*criticalSize n G := by gcongr
      _ = T*G := h4
      _ ≤ T*(D*T) := by gcongr
      _ = D*T^2 := by ring
      _ ≤ D^2*T^2 := by
        have : D ≤ D^2 := by nlinarith
        gcongr
      _ = _ := by ring
  rw [div_le_iff₀ hκ] at hTκ
  have h6 : κ/(4*D)*gridOrder n G ≤ κ/(4*D)*(D*T) := by gcongr
  have h7 : κ/(4*D)*(D*T) = κ*T/4 := by field_simp
  linarith

end OracleCount.GridH1
