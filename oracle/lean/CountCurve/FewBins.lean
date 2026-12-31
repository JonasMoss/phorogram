import CountCurve.FewLoss

/-! # A small number of bins has a small loss if n^(1/3) w is small -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

/-- The arithmetic of `few_bins`. -/
theorem few_arith {n w m k A z D τ c : ℝ} (hn : 0 < n) (hw : 0 < w) (hm : 0 < m) (hD : 0 < D)
    (hA : A = 16*1008*(1+2*D)) (hz : z = 1/(16*1008*A^3)) (h1 : m*w ≤ 1/A)
    (h2 : 1/(m*w) ≤ 2*A) (hk : z/2 ≤ k*w) (hkz : k*w ≤ z) (hc : n*w^3 ≤ 2*c^3) (hc0 : 0 ≤ c)
    (hcz : c ≤ z/4) (hτ : n*w*τ ≤ 1/32) :
    n*w*(1/(6*k^2) + 2*τ + 112*(9*m*((1 + D/4)/n) + 3/w*(3*k*(A^3*w/n) +
      (3*(1/m/w))/(4*(A^3*w/n))*(D/(m*n^2))))) ≤ 1/2 := by
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hA0 : 0 < A := by linarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one (by positivity)]
    have := one_le_pow₀ hA1 (n := 3)
    linarith
  have hk0 : 0 < k := (mul_pos_iff_of_pos_right hw).mp (lt_of_lt_of_le (by positivity) hk)
  have e : n*w*(1/(6*k^2) + 2*τ + 112*(9*m*((1 + D/4)/n) + 3/w*(3*k*(A^3*w/n) +
      (3*(1/m/w))/(4*(A^3*w/n))*(D/(m*n^2))))) =
      n*w^3/(6*(k*w)^2) + 2*(n*w*τ) + 1008*(1+D/4)*(m*w) + 1008*A^3*(k*w) +
        252*D*(1/(m*w))^2/A^3 := by
    field_simp; ring
  rw [e]
  have t1 : n*w^3/(6*(k*w)^2) ≤ 1/16 := by
    rw [div_le_iff₀ (by positivity)]
    have a1 := pow_le_pow_left₀ (by positivity) hk 2
    have a2 := pow_le_pow_left₀ hc0 hcz 3
    have a3 : z^3 ≤ z^2 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
    nlinarith
  have t2 : 1008*(1+D/4)*(m*w) ≤ 1/16 := by
    calc _ ≤ 1008*(1+D/4)*(1/A) := by gcongr
      _ ≤ _ := by rw [mul_one_div, div_le_iff₀ hA0, hA]; linarith
  have t3 : 1008*A^3*(k*w) ≤ 1/16 := by
    calc _ ≤ 1008*A^3*z := by gcongr
      _ = _ := by rw [hz]; field_simp
  have t4 : 252*D*(1/(m*w))^2/A^3 ≤ 1/16 := by
    calc _ ≤ 252*D*(2*A)^2/A^3 := by gcongr
      _ = 1008*D/A := by field_simp; norm_num
      _ ≤ _ := by rw [div_le_iff₀ hA0, hA]; linarith
  linarith

/-- **For small n^(1/3) w a small number of bins has mean loss at most 1/(2 n w).** The density is
1/2 + x. The largest number of bins has mean loss at least 1/(n w), up to a smaller term. -/
theorem few_bins : ∃ c₀ z : ℝ, 0 < c₀ ∧ 0 < z ∧ z ≤ 1/2 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ w : ℕ → ℝ,
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c) → ∀ᶠ n : ℕ in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d →
      n*w n*τ ≤ 1/32 → ∀ k : Numbers (w n), z/2 ≤ k*w n → k*w n ≤ z →
        n*w n*∫ X, listLoss lin d k X ∂sampleLaw lin n ≤ 1/2 := by
  obtain ⟨D, hD, w₀, hw₀, H⟩ := lin_mean
  let A := 16*1008*(1+2*D)
  have hA1 : 1 ≤ A := by simp only [A]; linarith
  have hA0 : 0 < A := by linarith
  let z := 1/(16*1008*A^3)
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1/2 := by
    simp only [z]
    rw [div_le_iff₀ (by positivity)]
    have := one_le_pow₀ hA1 (n := 3)
    linarith
  refine ⟨z/4, z, by positivity, hz0, hz1, fun c hc hcz w hw => ?_⟩
  filter_upwards [width_window hc (show 0 < min (w₀/(2*A)) (1/(2*A)) by positivity) hw,
    (cube_limit hw).eventually (gt_mem_nhds (show c^3 < 2*c^3 by
      have := pow_pos hc 3; linarith))] with n h1 h2
  obtain ⟨n2, hpos, hle, hone, -⟩ := h1
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  change (n:ℝ)*w n^3 < 2*c^3 at h2
  generalize w n = w at *
  intro τ d hd hτ k hk hkz
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ (by positivity)] at w1 w2
  let m := ⌊1/(A*w)⌋₊
  have hAw : 0 < A*w := by positivity
  have hx : 2 ≤ 1/(A*w) := by rw [le_div_iff₀ hAw]; linarith
  have m1 : (m:ℝ) ≤ 1/(A*w) := Nat.floor_le (by positivity)
  have m2 : 1/(A*w) < m+1 := Nat.lt_floor_add_one _
  have hm0 : (0:ℝ) < m := by linarith
  have m3 : m*w ≤ 1/A := by
    rw [le_div_iff₀ hA0]; rw [le_div_iff₀ hAw] at m1; linarith
  have m4 : 1/(m*w) ≤ 2*A := by
    rw [div_le_iff₀ (by positivity)]
    have : 1/(A*w)/2 ≤ m := by linarith
    rw [div_div, div_le_iff₀ (by positivity)] at this
    linarith
  have m5 : 1/(m:ℝ) ≤ 2*A*w := by
    have : 1/(m:ℝ) = 1/(m*w)*w := by field_simp
    rw [this]; gcongr
  have m6 : w ≤ 1/(m:ℝ) := by
    rw [le_div_iff₀ hm0]
    have : 1/A ≤ 1 := by rw [div_le_one hA0]; exact hA1
    linarith
  have m7 : (m:ℝ) ≤ n := by
    have : m*w ≤ n*w := by
      have : 1/A ≤ 1 := by rw [div_le_one hA0]; exact hA1
      linarith
    exact le_of_mul_le_mul_right this hpos
  have h3 := H n n2 m (by exact_mod_cast hm0) (m5.trans (by linarith)) m7 w τ (A^3*w/n) hpos m6
    (by positivity) k k.2.1 k.2.2 (d k) (hd.near k)
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans
    (few_arith hn0 hpos hm0 hD rfl rfl m3 m4 hk hkz h2.le hc.le hcz hτ)

end OracleCount.CountCurve
