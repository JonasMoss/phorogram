import RandomCuts.Moments

/-! # The growth of the moments of the best pruning -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
variable {m n : ℕ} {l a η p : ℝ}

/-- The sum of the powers of the two fractions. -/
def two (a p : ℝ) : ℝ := p^a + (1-p)^a

theorem two_mem (ha : 1 < a) (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ two a p ∧ two a p < 1 := by
  have h1 := sub_pos.mpr hp.2
  have h2 := Real.rpow_lt_rpow_of_exponent_gt hp.1 hp.2 ha
  have h3 := Real.rpow_lt_rpow_of_exponent_gt h1 (by linarith [hp.1]) ha
  rw [Real.rpow_one] at h2 h3
  have h4 := Real.rpow_nonneg hp.1.le a
  have h5 := Real.rpow_nonneg h1.le a
  unfold two
  constructor <;> linarith

theorem two_meas (a : ℝ) : Measurable (two a) := by unfold two; fun_prop

/-- For a high power the two pieces are small in the mean, even after a sum over the candidates. -/
theorem contract (m : ℕ) (ha : 1 < a) : ∀ᶠ n : ℕ in atTop, ∃ η : ℝ, 0 < η ∧
    ((m:ℝ≥0∞)+1) * ∫⁻ p, ENNReal.ofReal ((two a p + η)^n) ∂uniform ≤ ENNReal.ofReal (1/2) := by
  have h1 : Tendsto (fun n : ℕ => ∫ p, two a p^n ∂uniform) atTop (𝓝 (∫ _, (0:ℝ) ∂uniform)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ((two_meas a).pow_const n).aestronglyMeasurable)
      (integrable_const _) (fun n => uniform_ae.mono fun p hp => ?_) (uniform_ae.mono fun p hp => ?_)
    · have := two_mem ha hp
      rw [Real.norm_of_nonneg (pow_nonneg this.1 n)]
      exact pow_le_one₀ this.1 this.2.le
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (two_mem ha hp).1 (two_mem ha hp).2
  rw [integral_zero] at h1
  have hc : (0:ℝ) < 1/(4*(m+1)) := by positivity
  filter_upwards [h1.eventually_lt_const hc] with n hn
  have h2 : Tendsto (fun k : ℕ => ∫ p, (two a p + 1/((k:ℝ)+1))^n ∂uniform) atTop (𝓝 (∫ p, (two a p + 0)^n ∂uniform)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2^n)
      (fun k => (((two_meas a).add_const _).pow_const n).aestronglyMeasurable) (integrable_const _)
      (fun k => uniform_ae.mono fun p hp => ?_) (ae_of_all _ fun p => ?_)
    · have h3 := two_mem ha hp
      have h4 : 1/((k:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have h5 : 0 ≤ 1/((k:ℝ)+1) := by positivity
      rw [Real.norm_of_nonneg (pow_nonneg (by linarith [h3.1]) n)]
      exact pow_le_pow_left₀ (by linarith [h3.1]) (by linarith [h3.2]) n
    · exact (tendsto_one_div_add_atTop_nhds_zero_nat.const_add _).pow n
  simp only [add_zero] at h2
  obtain ⟨k, hk⟩ := (h2.eventually_lt_const hn).exists
  refine ⟨1/((k:ℝ)+1), by positivity, ?_⟩
  have hp0 : 0 ≤ᵐ[uniform] fun p => (two a p + 1/((k:ℝ)+1))^n := uniform_ae.mono fun p hp => by
    have := (two_mem ha hp).1; positivity
  have hi : Integrable (fun p => (two a p + 1/((k:ℝ)+1))^n) uniform := by
    refine (integrable_const ((2:ℝ)^n)).mono' (((two_meas a).add_const _).pow_const n).aestronglyMeasurable
      (uniform_ae.mono fun p hp => ?_)
    have h3 := two_mem ha hp
    have h4 : 1/((k:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h5 : 0 ≤ 1/((k:ℝ)+1) := by positivity
    rw [Real.norm_of_nonneg (pow_nonneg (by linarith [h3.1]) n)]
    exact pow_le_pow_left₀ (by linarith [h3.1]) (by linarith [h3.2]) n
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp0, show ((m:ℝ≥0∞)+1) = ENNReal.ofReal ((m:ℝ)+1) by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one],
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left hk.le (show (0:ℝ) ≤ m+1 by positivity)
  refine this.trans ?_
  rw [show ((m:ℝ)+1)*(1/(4*(m+1))) = 1/4 by field_simp]
  norm_num

theorem nrm_le {C : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C) (h : mom m n l ≤ ENNReal.ofReal (C^n)) : nrm m n l ≤ ENNReal.ofReal C := by
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_pow hC, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hn0, ENNReal.rpow_one]

/-- **Growth of the moments.** -/
theorem mom_growth (m : ℕ) (ha : 1 < a) : ∀ᶠ n : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ l, 1 ≤ l →
    mom m n l ≤ ENNReal.ofReal ((C*l^a)^n) := by
  filter_upwards [contract m ha, eventually_ge_atTop 1] with n ⟨η, hη, hc⟩ hn
  have hn0 : n ≠ 0 := by omega
  -- a constant for bounded lengths
  let K (X : ℝ) : ℝ := max 1 (momBound n (X^3/12))
  have K1 (X : ℝ) : 1 ≤ K X := le_max_left _ _
  have hK {X l : ℝ} (hl : 0 < l) (h : l ≤ X) : mom m n l ≤ ENNReal.ofReal (K X^n) := by
    refine (mom_bound hl n).trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ ≤ momBound n (X^3/12) := momBound_mono (by gcongr)
      _ ≤ K X := le_max_right _ _
      _ ≤ _ := le_self_pow₀ (K1 X) hn0
  set c₀ := K 1
  set L₀ := 2*c₀/η + 1
  set C₀ := K L₀
  have hC₀ : 1 ≤ C₀ := K1 _
  have hL₀ : 1 ≤ L₀ := by have : 0 ≤ 2*c₀/η := by have := K1 1; positivity
                          linarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ θ^n = 1/2 := by
    refine ⟨(1/2)^(1/(n:ℝ)), by positivity, Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity), Real.rpow_one]
  refine ⟨C₀, by linarith, fun X hX => ?_⟩
  have pw {l : ℝ} (hl : 1 ≤ l) : l ≤ l^a := by
    have := Real.rpow_le_rpow_of_exponent_le hl ha.le
    rwa [Real.rpow_one] at this
  -- a bound on [1,X] improves itself
  have step {C : ℝ} (hC : C₀ ≤ C) (h : ∀ l, 1 ≤ l → l ≤ X → mom m n l ≤ ENNReal.ofReal ((C*l^a)^n)) :
      ∀ l, 1 ≤ l → l ≤ X → mom m n l ≤ ENNReal.ofReal ((max C₀ (C*θ)*l^a)^n) := by
    intro l h1 h2
    have l0 : 0 < l := by linarith
    have la := pw h1
    rcases le_total l L₀ with h3 | h3
    · refine (hK l0 h3).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) ?_ n))
      calc C₀ ≤ max C₀ (C*θ) * 1 := by rw [mul_one]; exact le_max_left _ _
        _ ≤ _ := by gcongr; linarith
    have C0 : 0 < C := by linarith
    have piece {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : nrm m n (y*l) ≤ ENNReal.ofReal (C*l^a*y^a + c₀) := by
      have hyl := mul_pos hy.1 l0
      have hc0 : 1 ≤ c₀ := K1 1
      have e : C*l^a*y^a = C*(y*l)^a := by rw [Real.mul_rpow hy.1.le l0.le]; ring
      have p0 : 0 ≤ C*l^a*y^a := by have := Real.rpow_nonneg hy.1.le a; positivity
      rcases le_total (y*l) 1 with h4 | h4
      · refine nrm_le hn (by positivity) ((hK hyl h4).trans (ENNReal.ofReal_le_ofReal ?_))
        exact pow_le_pow_left₀ (by linarith) (by linarith) n
      · refine nrm_le hn (by positivity) ((h _ h4 ((mul_le_of_le_one_left l0.le hy.2.le).trans h2)).trans (ENNReal.ofReal_le_ofReal ?_))
        rw [e] at p0 ⊢
        exact pow_le_pow_left₀ p0 (by linarith) n
    have both {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : (nrm m n (p*l) + nrm m n ((1-p)*l))^n ≤
        ENNReal.ofReal ((C*l^a)^n) * ENNReal.ofReal ((two a p + η)^n) := by
      have hq : 1-p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
      have hc0 : 1 ≤ c₀ := K1 1
      have t0 := (two_mem ha hp).1
      have hs : 2*c₀ ≤ C*l^a*η := by
        have h5 : 2*c₀/η ≤ l := by linarith
        rw [div_le_iff₀ hη] at h5
        have h6 : 1*l ≤ C*l^a := by gcongr; linarith
        nlinarith
      have s1 : nrm m n (p*l) + nrm m n ((1-p)*l) ≤ ENNReal.ofReal (C*l^a*(two a p + η)) := by
        refine (add_le_add (piece hp) (piece hq)).trans ?_
        have q1 := Real.rpow_nonneg hp.1.le a
        have q2 := Real.rpow_nonneg hq.1.le a
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold two; linarith
      refine (pow_le_pow_left₀ zero_le s1 n).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity), mul_pow]
    calc mom m n l ≤ (m+1) * ∫⁻ p, (nrm m n (p*l) + nrm m n ((1-p)*l))^n ∂uniform := mom_step hn l0
      _ ≤ (m+1) * ∫⁻ p, ENNReal.ofReal ((C*l^a)^n) * ENNReal.ofReal ((two a p + η)^n) ∂uniform := by
          exact mul_le_mul_right (lintegral_mono_ae (uniform_ae.mono fun p hp => both hp)) _
      _ = ENNReal.ofReal ((C*l^a)^n) * ((m+1) * ∫⁻ p, ENNReal.ofReal ((two a p + η)^n) ∂uniform) := by
          rw [lintegral_const_mul _ (((two_meas a).add_const _).pow_const n).ennreal_ofReal]; ring
      _ ≤ ENNReal.ofReal ((C*l^a)^n) * ENNReal.ofReal (1/2) := by gcongr
      _ = ENNReal.ofReal ((C*θ*l^a)^n) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← hθ, ← mul_pow]; congr 2; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ n)
          gcongr; exact le_max_right _ _
  -- repeat it
  set C₁ := K X
  have it (j : ℕ) : ∀ l, 1 ≤ l → l ≤ X → mom m n l ≤ ENNReal.ofReal ((max C₀ (C₁*θ^j)*l^a)^n) := by
    induction j with
    | zero =>
      intro l h1 h2
      refine (hK (by linarith) h2).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith [K1 X]) ?_ n))
      have la := pw h1
      calc C₁ ≤ max C₀ (C₁*θ^0) * 1 := by rw [mul_one, pow_zero, mul_one]; exact le_max_right _ _
        _ ≤ _ := by gcongr; linarith
    | succ j ih =>
      intro l h1 h2
      refine (step (le_max_left _ _) ih l h1 h2).trans (ENNReal.ofReal_le_ofReal ?_)
      have la := pw h1
      have hC1 : 0 < C₁ := by linarith [K1 X]
      have hm : max C₀ (max C₀ (C₁*θ^j)*θ) ≤ max C₀ (C₁*θ^(j+1)) := by
        refine max_le (le_max_left _ _) ?_
        rw [max_mul_of_nonneg _ _ hθ0.le]
        refine max_le_max ?_ (by rw [pow_succ]; linarith)
        exact mul_le_of_le_one_right (by linarith) hθ1.le
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hm (by linarith)) n
  have lim : Tendsto (fun j : ℕ => C₁*θ^j) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul C₁
    rwa [mul_zero] at this
  obtain ⟨j, hj⟩ := (lim.eventually_lt_const (show 0 < C₀ by linarith)).exists
  have := it j X hX le_rfl
  rwa [max_eq_left hj.le] at this

end OracleCount.RandomCuts
