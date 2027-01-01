import ClassRisk.Block

/-! # No estimator sees a block of mass 1/n

`block_lower`: for 0 ≤ b < 1/2, b = 1/p - α, every estimator has at some density in the class a mean squared error of
at least c n^(-(1-2b)/(1-b)), for all large n. The constant c and the size of n depend on α, p and L only. -/

open Set MeasureTheory Function Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.ClassRisk
open GeneralPilot LocalMinimax NoUniform

variable {α p L : ℝ}

/-- For n ≥ 2 the number (1-1/n)^n is at least 1/4. -/
theorem quarter {n : ℕ} (hn : 2 ≤ n) : (1/4:ℝ) ≤ (1 - 1/n)^n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h1 : (1:ℝ)/n ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hn'
  have h2 : (0:ℝ) < 1/n := by positivity
  -- (1-x)^(1/x) is at least 1/4 for x ≤ 1/2, as log(1-x) is concave
  have h3 : -(2*Real.log 2) * (1/n) ≤ Real.log (1 - 1/n) := by
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ) ∈ Ioi 0 by simp) (show (1/2:ℝ) ∈ Ioi 0 by simp)
      (show 0 ≤ 1 - 2*(1/n:ℝ) by linarith) (show 0 ≤ 2*(1/n:ℝ) by positivity) (by ring)
    rw [show (1/2:ℝ) = 2⁻¹ by norm_num] at hc
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, Real.log_inv] at hc
    rw [show (1 - 2*(1/n:ℝ))*1 + 2*(1/n)*2⁻¹ = 1 - 1/n by ring] at hc
    linarith
  have h4 : 0 < 1 - (1:ℝ)/n := by linarith
  rw [← Real.exp_log (pow_pos h4 n), Real.log_pow, show (1/4:ℝ) = Real.exp (-(2*Real.log 2)) by
    rw [show -(2*Real.log 2) = Real.log (1/4) by
      rw [show (1/4:ℝ) = (2^2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_left h3 hn0.le
  calc _ = (n:ℝ) * (-(2*Real.log 2) * (1/n)) := by field_simp
    _ ≤ _ := this

/-- One of the two losses is at least a quarter of their bound. -/
theorem one_large {a b c : ℝ≥0∞} (h : 4 * c ≤ 2 * (a + b)) : c ≤ a ∨ c ≤ b := by
  by_contra! hc
  have hct : c ≠ ⊤ := fun h1 => by
    rw [h1, ENNReal.mul_top (by norm_num), top_le_iff] at h
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hc.1.ne_top, hc.2.ne_top⟩) h
  have h1 : a + b < c + c := ENNReal.add_lt_add hc.1 hc.2
  have h2 : 2 * (a + b) < 2 * (c + c) := ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) h1
  exact absurd h (not_le.mpr (h2.trans_eq (by ring)))

theorem block_pair {h H : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1/2) (hH : 0 ≤ H) {n : ℕ} (hn : 2 ≤ n) (hm : H*h = 1/n)
    {est : (Fin n → ℝ) → ℝ → ℝ} (hest : Measurable (uncurry est)) :
    ENNReal.ofReal (H^2*h/64) ≤ risk est (fun _ => 1) ∨ ENNReal.ofReal (H^2*h/64) ≤ risk est (block h H) := by
  have hq := quarter hn
  have hn1 : (1:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have l1 : ENNReal.ofReal ((1-H*h)^n) • (Measure.pi fun _ : Fin n => unif) ≤ sampleLaw (fun _ => 1) n := by
    rw [one_law]
    refine Measure.le_iff.mpr fun s _ => ?_
    rw [smul_apply, smul_eq_mul]
    refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by rw [hm]; linarith) ?_))
    linarith [mul_nonneg hH hh]
  have h2 := two_points hest (measurable_const (a := (1:ℝ))) l1 (block_law hh hH (hm.trans_le hn1) n) (Ioc 0 1)
  refine one_large (le_trans ?_ h2)
  rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
  refine le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.ofReal_le_ofReal (hq.trans_eq (by rw [hm])))
    (block_dist hh h1 hH))
  rw [← ENNReal.ofReal_mul (by norm_num), show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- **The lower bound from one block.** -/
theorem block_lower (hα : 0 ≤ α) (hp : 0 < p) (hL : 0 < L) (hb : 0 ≤ 1/p - α) (hb1 : 1/p - α < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ est : (Fin n → ℝ) → ℝ → ℝ, Measurable (uncurry est) →
      ∃ f, InClass α p L f ∧
        ENNReal.ofReal (c * (n:ℝ)^(-((1-2*(1/p-α))/(1-(1/p-α))))) ≤ risk est f := by
  set b := 1/p - α with hbd
  have hb2 : 0 < 1 - b := by linarith
  refine ⟨L^2 * L^(-((1-2*b)/(1-b))) / 64, by positivity, ?_⟩
  have hlim : Tendsto (fun n : ℕ => (L*(n:ℝ))^(-(1/(1-b)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hL)
  filter_upwards [hlim.eventually_le_const (show (0:ℝ) < 1/2 by norm_num), eventually_ge_atTop 2] with n hn hn2 est hest
  have hn0 : (0:ℝ) < n := by positivity
  have hy : 0 < L * n := mul_pos hL hn0
  set h := (L*(n:ℝ))^(-(1/(1-b))) with hh
  have h0 : 0 < h := by positivity
  have hm : L * h^(-b) * h = 1/n := by
    have : h^(-b) * h = (L*n)⁻¹ := by
      nth_rewrite 2 [← Real.rpow_one h]
      rw [← Real.rpow_add h0, hh, ← Real.rpow_mul hy.le, ← Real.rpow_neg_one]
      congr 1; field_simp; ring
    rw [mul_assoc, this]; field_simp
  have hv : (L * h^(-b))^2 * h / 64 = L^2 * L^(-((1-2*b)/(1-b))) / 64 * (n:ℝ)^(-((1-2*b)/(1-b))) := by
    have e1 : (h^(-b))^2 * h = h^(1-2*b) := by
      nth_rewrite 2 [← Real.rpow_one h]
      rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_add h0]; congr 1; push_cast; ring
    have e2 : h^(1-2*b) = L^(-((1-2*b)/(1-b))) * (n:ℝ)^(-((1-2*b)/(1-b))) := by
      rw [hh, ← Real.rpow_mul hy.le, ← Real.mul_rpow hL.le hn0.le]; congr 1; ring
    rw [mul_pow, mul_assoc (L^2), e1, e2]; ring
  have hn1 : (1:ℝ)/n ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast (by omega : 1 ≤ n))
  rw [← hv]
  rcases block_pair h0.le hn (by positivity) hn2 hm hest with h1 | h1
  · exact ⟨_, one_class hp, h1⟩
  · exact ⟨_, block_class hα hp hL hb h0 (by linarith) (hm.trans_le hn1), h1⟩

end OracleCount.ClassRisk
