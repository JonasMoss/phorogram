module

public import SquareRisk.Facts.Above

/-! # Lemma 6 at one point

`stepSum f K m x` goes to 0 as m grows, if f has a slope at x, or if f x = 0 and f² has the slope 0
at x. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {f : ℝ → ℝ} {x d : ℝ} {K m j : ℕ}

/-- The intervals of the sum are short. -/
theorem start_small (hm : 0 < m) (hK : 0 < K) (hj : start K m ≤ j) :
    (1/2:ℝ)^j ≤ 2*K/(m:ℝ)^(1/3:ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h1 := Nat.lt_pow_succ_log_self one_lt_two ⌊(m:ℝ)^(1/3:ℝ) / K⌋₊
  have h2 : (m:ℝ)^(1/3:ℝ) / K < 2^(start K m + 1) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h1)
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj).trans ?_
  rw [div_lt_iff₀ hK', pow_succ] at h2
  rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  linarith

/-- All intervals of the sum are shorter than r, for large m. -/
theorem short (hK : 0 < K) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, ∀ j, start K m ≤ j → (1/2:ℝ)^j < r := by
  have h1 : Tendsto (fun m : ℕ => 2*(K:ℝ)/(m:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [h1.eventually (gt_mem_nhds hr), eventually_gt_atTop 0] with m h2 hm j hj
  exact (start_small hm hK hj).trans_lt h2

theorem exists_radius {φ : ℝ → ℝ} (h : Tendsto φ (𝓝[>] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ ∀ s, 0 < s → s < r → φ s ≤ ε := by
  obtain ⟨r, hr, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.eventually (gt_mem_nhds hε))
  exact ⟨r, hr, fun s h2 h3 => (h1 ⟨h2, h3⟩).le⟩

/-- **Lemma 6 where f has a slope.** -/
theorem vanish_slope (h : Nice f) (hK : 0 < K) (hs : SlopeAt f x d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, stepSum f K m x ≤ ENNReal.ofReal η := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  obtain ⟨r, hr, h1⟩ := exists_radius hs (by positivity : 0 < η/(24*K^2))
  filter_upwards [short hK hr, eventually_gt_atTop 0] with m h2 hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set M := (m:ℝ)^(1/3:ℝ) with hM
  have hM0 : 0 < M := by positivity
  have h3 := two_two_sum (c := 2*K/M) (by positivity)
  calc stepSum f K m x ≤ ∑' j : ℕ, ENNReal.ofReal (η/6) * ENNReal.ofReal (two (2*K/M*2^j)) := by
        refine tsum_le_tsum fun j => ?_
        split_ifs with hj
        swap
        · exact zero_le
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        set w : ℝ := (1/2)^j with hw
        have hw0 : 0 < w := by positivity
        have hwj : w * 2^j = 1 := by rw [hw, ← mul_pow]; norm_num
        have l1 := lo_lt j x
        have l2 := le_hi j x
        have i1 : IntervalIntegrable (fun y => (f y - f x - d*(y-x))^2) volume (x-w) (x+w) := by
          simpa only [sub_sub] using
            sub_sq_ii h.one (v := fun y => f x + d*(y-x)) (by fun_prop) (x-w) (x+w)
        have h4 : lineErr f (lo j x) (lo j x + w) ≤ η/(24*K^2) * w^3 := by
          refine (lineErr_le hw0.le (f x - d*x) d).trans ?_
          have e : ∀ y, f y - (f x - d*x) - d*y = f y - f x - d*(y-x) := fun y => by ring
          simp only [e]
          refine (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
            (ae_of_all _ fun _ => sq_nonneg _) i1).trans ?_
          exact (div_le_iff₀ (by positivity)).mp (h1 w hw0 (h2 j hj))
        have e1 : (2*K/M*2^j)⁻¹ = M*w/(2*K) := by
          rw [inv_eq_iff_eq_inv, inv_div, div_mul_eq_mul_div, div_eq_div_iff hM0.ne'
            (by positivity)]
          linear_combination (2*K*M) * hwj
        have h5 : M*w/(2*K) ≤ 1 := by
          rw [div_le_one (by positivity), mul_comm, ← le_div_iff₀ hM0]
          exact start_small hm hK hj
        have h6 : two (2*K/M*2^j) = M*w/(2*K) := by
          rw [two, e1]
          refine min_eq_right (h5.trans ?_)
          rw [← inv_le_one₀ (by positivity), e1]; exact h5
        rw [h6, ← (pow_third m).2.1, ← hM]
        calc _ ≤ M^2*2^j*(η/(24*K^2) * w^3) := by gcongr; exact (min_le_left _ _).trans h4
          _ = η/6*(M*w/(2*K))^2*(w*2^j) := by field_simp; ring
          _ = η/6*(M*w/(2*K))^2 := by rw [hwj, mul_one]
          _ ≤ η/6*(M*w/(2*K)) := by
            have : 0 ≤ M*w/(2*K) := by positivity
            gcongr; nlinarith
    _ ≤ ENNReal.ofReal (η/6) * ENNReal.ofReal 6 := by
        rw [ENNReal.tsum_mul_left]; gcongr
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **Lemma 6 at a zero of f.** -/
theorem vanish_zero (h : Nice f) (hK : 0 < K) (hL : Leb (sq f) x) (hx : f x = 0)
    (hs : SlopeAt (sq f) x 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, stepSum f K m x ≤ ENNReal.ofReal η := by
  have h1 : Tendsto (fun A : ℝ => 72*K*(1 + Real.log (1 + 3*A^2))*A^2) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun A : ℝ => 72*K*(1 + Real.log (1 + 3*A^2))*A^2) 0 := by
      have : ContinuousAt (fun A : ℝ => Real.log (1 + 3*A^2)) 0 :=
        ContinuousAt.log (by fun_prop) (by norm_num)
      fun_prop
    have h2 := this.tendsto
    norm_num at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, h2⟩ := exists_radius h1 hη
  set A := r/2
  have hA : 0 < A := by positivity
  have hA2 := h2 A hA (by simp only [A]; linarith)
  obtain ⟨ρ, hρ, h3⟩ := exists_radius hs (by positivity : 0 < A^6)
  have hF : Flat (sq f) (x-ρ/3) (x+ρ/3) (A^3) x := fun l r h4 h5 h6 h7 h8 => by
    have h9 := h3 (r-l) (by linarith) (by linarith)
    have e : ∀ y, sq f y - sq f x - 0*(y-x) = sq f y := fun y => by simp [sq, hx]
    simp only [e] at h9
    rw [div_le_iff₀ (pow_pos (sub_pos.mpr h5) 3)] at h9
    have h10 := h.two.bias_le h5 0
    simp only [sub_zero] at h10
    refine h10.trans ((intervalIntegral.integral_mono_interval (by linarith) h5.le (by linarith)
      (ae_of_all _ fun _ => sq_nonneg _) (h.two.sq _ _)).trans (h9.trans_eq (by ring)))
  filter_upwards [short hK (by positivity : 0 < ρ/3), eventually_gt_atTop 0] with m h4 hm
  refine (step_sum h hL hA hF hm hK fun j hj => ?_).trans (ENNReal.ofReal_le_ofReal hA2)
  have := h4 j hj
  exact ⟨by linarith [le_hi j x], by linarith [lo_lt j x]⟩

end OracleCount.SquareRisk.Facts
