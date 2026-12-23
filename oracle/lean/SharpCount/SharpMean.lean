module

public import SharpCount.SharpCountMain
public import SharpCount.UpsLimitTail
import Mathlib.Tactic

/-! # Theorem C: the sharp count in the mean

On an event of large probability Theorem B applies. Off this event the count is at most a constant
times n^{2/3} plus a random variable of small mean, by the tails of the up-crossings and of the
oracle loss. This gives one integrable bound for the error of all near fits at once, with mean tending to
zero. The last theorem collects what holds for one rule computed from the sample. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {τ : ℕ → ℝ}

/-- The constant of the count of f. -/
def countLim (f : ℝ → ℝ) : ℝ := countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)

theorem countLim_nonneg (h : H1Density f) : 0 ≤ countLim f :=
  mul_nonneg countC_pos.le (intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    Real.rpow_nonneg (mul_nonneg (h.nonneg x hx) (abs_nonneg _)) _)

/-- Bounds with small means, one for each accuracy, give one sequence of bounds. -/
theorem exists_diag {Q : ∀ n : ℕ, ((Fin n → ℝ) → ℝ) → Prop}
    (H : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable R (sampleLaw f n) ∧ (∫ X, R X ∂sampleLaw f n) ≤ η ∧ Q n R) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ᶠ n in atTop, Integrable (R n) (sampleLaw f n)) ∧
      Tendsto (fun n => ∫ X, R n X ∂sampleLaw f n) atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Q n (R n) := by
  let Good (n : ℕ) (R : (Fin n → ℝ) → ℝ) : Prop :=
    (∀ X, 0 ≤ R X) ∧ Integrable R (sampleLaw f n) ∧ Q n R
  let S (n : ℕ) : Set ℝ := {v | ∃ R, Good n R ∧ (∫ X, R X ∂sampleLaw f n) = v}
  have hS (n : ℕ) : BddBelow (S n) := ⟨0, by rintro v ⟨R, hR, rfl⟩; exact integral_nonneg hR.1⟩
  have hc (n : ℕ) : ∃ R : (Fin n → ℝ) → ℝ, (S n).Nonempty →
      Good n R ∧ (∫ X, R X ∂sampleLaw f n) < sInf (S n) + 1/((n:ℝ)+1) := by
    by_cases hn : (S n).Nonempty
    · obtain ⟨v, ⟨R, hR, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hn
        (lt_add_of_pos_right (sInf (S n)) (by positivity : 0 < 1/((n:ℝ)+1)))
      exact ⟨R, fun _ => ⟨hR, hv⟩⟩
    · exact ⟨fun _ => 0, fun h => (hn h).elim⟩
  choose R hR using hc
  have hne : ∀ᶠ n in atTop, (S n).Nonempty := by
    filter_upwards [H 1 one_pos] with n hn
    obtain ⟨R, h1, h2, -, h4⟩ := hn
    exact ⟨_, R, ⟨h1, h2, h4⟩, rfl⟩
  refine ⟨R, hne.mono fun n hn => (hR n hn).1.2.1, ?_,
    hne.mono fun n hn => (hR n hn).1.2.2⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hne, H (ε/2) (half_pos hε),
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hε)]
    with n hn ⟨R', h1, h2, h3, h4⟩ h5
  have h6 := (hR n hn).2
  have h7 : sInf (S n) ≤ ε/2 := (csInf_le (hS n) ⟨R', ⟨h1, h2, h4⟩, rfl⟩).trans h3
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg (hR n hn).1.1)]
  linarith

/-- One accuracy. The hypotheses on the pilot are those of `PilotRisk` without joint
measurability. -/
theorem count_mean_step (h : H1Density f) (hg : CloseP f g) (hs : SlopeClose f g)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => sqDist (g n X) f) (sampleLaw f n))
    (hl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, sqDist (g n X) f ∂sampleLaw f n) atTop (𝓝 0))
    (h0 : ∀ n, 0 ≤ τ n) (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable R (sampleLaw f n) ∧ (∫ X, R X ∂sampleLaw f n) ≤ η ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B, PilotNear (g n X) X B (τ n) →
        |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) - countLim f| ≤ R X := by
  let ϱ := η/8
  have hϱ : 0 < ϱ := by positivity
  have hc := countLim_nonneg h
  obtain ⟨A₁, hA₁, hups⟩ := ups_tail h hϱ
  obtain ⟨A₂, hA₂, hloss⟩ := oracle_tail h (show 0 < ϱ/(2*(A₁+1)) by positivity)
  have hZA : 2*A₁*(ϱ/(2*(A₁+1))) ≤ ϱ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  let K := 2*A₁*A₂ + countLim f
  have hK : 0 ≤ K := by positivity
  let δ := ϱ/(K+1)
  have hδ : 0 < δ := by positivity
  have hKδ : K*δ ≤ ϱ := by
    simp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  -- the pilot error in the scale of the loss
  have hτ' : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (h0 n)) ?_ hτ
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by norm_num)) (h0 n)
  have hpe := ((hl.const_mul 2).add (hτ'.div_const 2)).const_mul (8*A₁)
  simp only [mul_zero, zero_div, add_zero] at hpe
  filter_upwards [hups, sharp_count h hg hs h0 hτ hϱ δ hδ, hi, hpe.eventually_le_const hϱ,
    eventually_gt_atTop 0] with n ⟨V, hV0, hVi, hVm, hV⟩ ⟨E, hE, hEδ, hEb⟩ hi hpe hn
  obtain ⟨Z, hZ0, hZi, hZm, hZ⟩ := hloss n hn
  have := sampleLaw_prob h n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, hn3, he⟩ := cube_scale n
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  rw [← he] at hVm hpe
  simp only [← he] at hEb ⊢
  set T := (n:ℝ)^(1/3:ℝ)
  let P (X : Fin n → ℝ) := 2*sqDist (g n X) f + τ n/2
  have hP0 (X) : 0 ≤ P X := add_nonneg (mul_nonneg zero_le_two (sqDist_nonneg _ _))
    (div_nonneg (h0 n) zero_le_two)
  have hPi : Integrable P (sampleLaw f n) := (hi.const_mul 2).add (integrable_const _)
  have hPm : 8*A₁*T^2*(∫ X, P X ∂sampleLaw f n) ≤ ϱ := by
    refine le_trans (le_of_eq ?_) hpe
    simp only [P]
    rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  let U (X : Fin n → ℝ) := V X/T^2 + 2*A₁/T*Z X + 8*A₁*T^2*P X
  have hU0 (X) : 0 ≤ U X := by
    have := hV0 X; have := hZ0 X; have := hP0 X
    simp only [U]; positivity
  have j1 := (hVi.div_const (T^2)).add (hZi.const_mul (2*A₁/T))
  have j2 := j1.add (hPi.const_mul (8*A₁*T^2))
  have hUm : (∫ X, U X ∂sampleLaw f n) ≤ 3*ϱ := by
    have e1 : (∫ X, U X ∂sampleLaw f n) = (∫ X, V X ∂sampleLaw f n)/T^2 +
        2*A₁/T*(∫ X, Z X ∂sampleLaw f n) + 8*A₁*T^2*(∫ X, P X ∂sampleLaw f n) := by
      refine (integral_add j1 (hPi.const_mul (8*A₁*T^2))).trans ?_
      rw [integral_const_mul]
      congr 1
      refine (integral_add (hVi.div_const (T^2)) (hZi.const_mul (2*A₁/T))).trans ?_
      rw [integral_const_mul, integral_div]
    have e2 : (∫ X, V X ∂sampleLaw f n)/T^2 ≤ ϱ := by rwa [div_le_iff₀ (by positivity)]
    have e3 : 2*A₁/T*(∫ X, Z X ∂sampleLaw f n) ≤ ϱ := by
      calc _ ≤ 2*A₁/T*(ϱ/(2*(A₁+1))*T) := by gcongr
        _ = 2*A₁*(ϱ/(2*(A₁+1))) := by field_simp
        _ ≤ ϱ := hZA
    rw [e1]; linarith
  have j3 : Integrable (Eᶜ.indicator fun _ => K) (sampleLaw f n) :=
    (integrable_const K).indicator hE.compl
  have j4 := (integrable_const (μ := sampleLaw f n) ϱ).add j3
  refine ⟨fun X => ϱ + Eᶜ.indicator (fun _ => K) X + U X, fun X => ?_, j4.add j2, ?_, ?_⟩
  · have := indicator_nonneg (fun _ _ => hK) (s := Eᶜ) X
    have := hU0 X
    positivity
  · refine (integral_add j4 j2).trans_le ?_
    have e1 := integral_add (integrable_const (μ := sampleLaw f n) ϱ) j3
    have e2 : (∫ X, Eᶜ.indicator (fun _ => K) X ∂sampleLaw f n) ≤ ϱ := by
      rw [integral_indicator_const _ hE.compl, smul_eq_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left hEδ hK).trans hKδ
    rw [integral_const, probReal_univ, one_smul] at e1
    have e3 : η = 8*ϱ := by simp only [ϱ]; ring
    refine (add_le_add e1.le hUm).trans ?_
    linarith
  · filter_upwards [hV, occupied_le_ups h n] with X k1 k2 B hB
    by_cases hX : X ∈ E
    · refine (hEb X hX B hB).trans ?_
      have := indicator_nonneg (fun _ _ => hK) (s := Eᶜ) X
      linarith [hU0 X]
    · rw [indicator_of_mem (show X ∈ Eᶜ from hX)]
      have k3 := (k2 B hB.1).trans (k1 B hB.1)
      have k4 := mul_le_mul_of_nonneg_left (hB.loss_le (h0 n) (h1_memLp h) (hg.1 n X)) hn'.le
      have k5 := hZ X
      have k6 : (n:ℝ)*histLoss f X B ≤ 2*(A₂*T + Z X) + 8*(T^3*P X) := by
        rw [← hn3]
        calc _ ≤ n*(2*oracleLoss f X + 8*P X) := k4
          _ = 2*(n*oracleLoss f X) + 8*(n*P X) := by ring
          _ ≤ _ := by linarith
      have k7 : (occupied X B : ℝ)/T^2 ≤ 2*A₁*A₂ + U X := by
        rw [div_le_iff₀ (by positivity)]
        refine k3.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left k6
          (mul_nonneg hA₁ hT.le))).trans (le_of_eq ?_))
        simp only [U]; field_simp; ring
      have k8 : 0 ≤ (occupied X B : ℝ)/T^2 := by positivity
      have k9 := hU0 X
      have k0 : 0 ≤ 2*A₁*A₂ := by positivity
      simp only [K]
      rw [abs_le]
      constructor <;> linarith

/-- **Theorem C.** The error of the count of all near fits at once has an integrable bound with mean
tending to zero. -/
theorem sharp_count_mean (h : H1Density f) (hg : PilotRisk f g) (hs : SlopeClose f g)
    (h0 : ∀ n, 0 ≤ τ n) (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ᶠ n in atTop, Integrable (R n) (sampleLaw f n)) ∧
      Tendsto (fun n => ∫ X, R n X ∂sampleLaw f n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B, PilotNear (g n X) X B (τ n) →
        |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) -
          countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ R n X :=
  exists_diag fun _ hη => count_mean_step h (closeP_of_risk h hg) hs hg.int hg.lim h0 hτ hη

/-- **Theorem C for the oracle.** -/
theorem oracle_sharp_count_mean (h : H1Density f) (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ᶠ n in atTop, Integrable (R n) (sampleLaw f n)) ∧
      Tendsto (fun n => ∫ X, R n X ∂sampleLaw f n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B, PilotNear f X B (τ n) →
        |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) -
          countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ R n X := by
  have e : sqDist f f = 0 := by simp [sqDist]
  exact exists_diag fun _ hη => count_mean_step h (closeP_self h) (slopeClose_self h)
    (by simp [e]) (by simp [e]) h0 hτ hη

/-- **Theorem C for the spline chosen by cross-validation.** -/
theorem cv_sharp_count_mean (h : H1Density f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)} (hs : ∀ n j, MeasurableSet {X | s n X = j})
    (hmin : ∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X) (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ᶠ n in atTop, Integrable (R n) (sampleLaw f n)) ∧
      Tendsto (fun n => ∫ X, R n X ∂sampleLaw f n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B, PilotNear (cvSpline n (s n) X) X B (τ n) →
        |(occupied X B : ℝ) / (n:ℝ)^(2/3:ℝ) -
          countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ R n X :=
  have hr := cvSpline_risk h hs hmin
  sharp_count_mean h hr
    (slopeClose_of_spline h top_range (fun n _ => cvSpline_coef (hs n) _) hr) h0 hτ

/-! ### One rule computed from the sample -/

/-- **One rule for risk, count and contents.** One histogram computed from the sample alone has, for
every density in H¹[0,1], the sharp risk of the oracle and the sharp number of occupied bins, in
probability and in the mean. For every such density that is not uniform its bin contents follow the
Borel law. -/
theorem data_driven_count : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
    (∀ n X, FreePartition (B n X)) ∧ ∀ f : ℝ → ℝ, H1Density f →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
      Tendsto (fun n : ℕ => (∫ X, (occupied X (B n X) : ℝ) ∂sampleLaw f n) / (n:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → WHP f fun n X => |(occupied X (B n X) : ℝ) / (n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε) ∧
      ((∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → ∀ ε : ℝ, 0 < ε → WHP f fun n X =>
        0 < occupied X (B n X) ∧
        Summable (fun k : ℕ =>
          |(sizeCount X (B n X) (k+1) : ℝ) / occupied X (B n X) - borelMass (k+1)|) ∧
        ∑' k : ℕ, |(sizeCount X (B n X) (k+1) : ℝ) / occupied X (B n X) - borelMass (k+1)|
          ≤ ε) := by
  obtain ⟨s, B, hs, -, -, hcv, hB, H⟩ := data_driven_histogram
  have hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * (n:ℝ)^(-3:ℝ)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [← Real.rpow_add hn']
    norm_num
  have hτ0 (n : ℕ) : 0 ≤ (n:ℝ)^(-3:ℝ) := by positivity
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Bins, FreePartition B₀ := ⟨_, (hB 1 le_rfl fun _ => 0).1⟩
  let B' (n : ℕ) (X : Fin n → ℝ) : Bins := if 1 ≤ n then B n X else B₀
  have hB' {n : ℕ} (hn : 1 ≤ n) (X : Fin n → ℝ) : B' n X = B n X := by
    simp only [B', ite_eq_left hn]
  -- a statement for all near fits holds for the rule
  have hrule {f : ℝ → ℝ} {P : ∀ n : ℕ, (Fin n → ℝ) → Bins → Prop}
      (hP : WHP f fun n X => ∀ C, PilotNear (cvSpline n (s n) X) X C ((n:ℝ)^(-3:ℝ)) → P n X C) :
      WHP f fun n X => P n X (B' n X) := by
    refine hP.transfer ?_
    filter_upwards [eventually_ge_atTop 1] with n hn X hX
    rw [hB' hn]; exact hX _ (hB n hn X)
  refine ⟨B', fun n X => ?_, fun f h => ⟨?_, ?_, fun ε hε => ?_, fun hne ε hε => ?_⟩⟩
  · simp only [B']
    split_ifs with hn
    · exact (hB n hn X).1
    · exact hB₀
  · obtain ⟨-, -, hl, hi, -⟩ := H f h
    have h1 := hl.add (oracle_tendsto h)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hi, eventually_ge_atTop 1] with n hn hn1
    simp only [hB' hn1]
    rw [integral_sub hn.1 hn.2]; ring
  · obtain ⟨-, -, -, -, C, -, hC⟩ := H f h
    obtain ⟨R, hRi, hRl, hR⟩ := cv_sharp_count_mean h hs hcv hτ0 hτ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRl
    filter_upwards [hC, hRi, hR, eventually_ge_atTop 1] with n hn hRi hR hn1
    have := sampleLaw_prob h n
    simp only [hB' hn1]
    have e1 := integral_sub (hn.1.div_const ((n:ℝ)^(2/3:ℝ))) (integrable_const (countC *
      ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)))
    rw [integral_div, integral_const, probReal_univ, one_smul] at e1
    rw [← e1]
    refine norm_integral_le_of_norm_le hRi ?_
    filter_upwards [hR] with X hX
    exact hX _ (hB n hn1 X)
  · exact hrule (P := fun n X C => |(occupied X C : ℝ) / (n:ℝ)^(2/3:ℝ) -
      countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε)
      (cv_sharp_count h hs hcv hτ0 hτ hε)
  · exact hrule (P := fun n X C => 0 < occupied X C ∧
      Summable (fun k : ℕ => |(sizeCount X C (k+1) : ℝ) / occupied X C - borelMass (k+1)|) ∧
      ∑' k : ℕ, |(sizeCount X C (k+1) : ℝ) / occupied X C - borelMass (k+1)| ≤ ε)
      (cv_contents h hne hs hcv hτ0 hτ hε)

end OracleCount.SharpCount
