module

public import LineRisk.LowerLimit
public import LineRisk.Upper
public import SharpRisk.Main

/-! # The sharp oracle risk on the line

`line_sharp_risk`: for every density in H¹(ℝ), n^{2/3} times the oracle risk tends to the constant
times ∫ (f |f'|)^{2/3}. `line_knots_uniform`: with one error that is o(n^{-2/3}) in mean, the best
histogram with knots in S is as good as the oracle, for all fine sets S at once. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ}

/-- The limit is positive. If f f' vanished almost everywhere, f² would be constant. -/
theorem lineLimit_pos (h : LineH1 f) : 0 < lineLimit f := by
  refine mul_pos sharpC_pos ?_
  refine lt_of_le_of_ne (integral_nonneg (risk_nonneg h)) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (risk_nonneg h) (risk_integrable h)).mp h0.symm
  have h2 : ∀ᵐ x, f x * deriv f x = 0 := by
    filter_upwards [h1] with x hx
    have h3 := (Real.rpow_eq_zero (mul_nonneg (h.density.nonneg x) (abs_nonneg _))
      (by norm_num)).mp hx
    rcases mul_eq_zero.mp h3 with h4 | h4
    · rw [h4, zero_mul]
    · rw [abs_eq_zero.mp h4, mul_zero]
  have hconst (x : ℝ) : f x * f x = f 0 * f 0 := by
    have h3 := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub (h.ac 0 x) (h.ac 0 x)
    have h4 : (∫ y in (0:ℝ)..x, (deriv f y * f y + f y * deriv f y)) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 0) (h2.mono fun y hy _ => by
        rw [mul_comm (deriv f y), hy, add_zero]), intervalIntegral.integral_zero]
    linarith
  have h3 : Integrable fun _ : ℝ => f 0 * f 0 :=
    h.density.sq.congr (Eventually.of_forall fun x => by simp only [pow_two]; exact hconst x)
  have h4 : f 0 * f 0 = 0 := by
    rcases integrable_const_iff.mp h3 with h4 | h4
    · exact h4
    · exact absurd h4.measure_univ_lt_top (by simp)
  have h5 : f = 0 := funext fun x => mul_self_eq_zero.mp ((hconst x).trans h4)
  have h6 := h.density.total
  rw [h5] at h6
  simp at h6

/-! ### Knots in S -/

theorem fine_univ_line {d K w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) : LineFine univ d K w :=
  ⟨fun z _ _ => ⟨z, mem_univ _, by linarith, le_rfl⟩, fun z => ⟨z, mem_univ _, by linarith, le_rfl⟩⟩

theorem lineKnotLoss_univ (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) :
    lineOracle f X ≤ lineKnotLoss f X univ := by
  have : Nonempty {C : Bins // LineFit X C ∧ KnotsIn univ C} :=
    (exists_lineFit X).elim fun B hB => ⟨⟨B, hB, fun _ _ => ⟨mem_univ _, mem_univ _⟩⟩⟩
  exact le_ciInf fun C => lineOracle_le f C.2.1

/-- The integral over [-L,L] is close to the limit. -/
theorem exists_window (h : LineH1 f) {a : ℝ} (ha : a < lineLimit f) :
    ∃ L : ℝ, 0 < L ∧ a < sharpC * ∫ x in -L..L, (f x * |deriv f x|)^(2/3:ℝ) := by
  have h1 := (intervalIntegral_tendsto_integral (risk_integrable h) tendsto_neg_atTop_atBot
    tendsto_id).const_mul sharpC
  obtain ⟨L, h2, h3⟩ := ((h1.eventually_const_lt ha).and (eventually_gt_atTop 0)).exists
  exact ⟨L, h3, h2⟩

/-- **The sharp oracle risk on the line**, for every density in H¹(ℝ). -/
theorem line_sharp_risk (h : LineH1 f) :
    Integrable (fun x => (f x * |deriv f x|)^(2/3:ℝ)) ∧ 0 < lineLimit f ∧
    (∀ n : ℕ, 1 ≤ n → Integrable (lineOracle f (n := n)) (sampleLaw n (tailLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f)) atTop
      (𝓝 (lineLimit f)) := by
  refine ⟨risk_integrable h, lineLimit_pos h, fun n _ => lineOracle_integrable h n,
    tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨L, hL, h1⟩ := exists_window h ha
    filter_upwards [line_lower h hL (half_pos (sub_pos.mpr h1))] with n h2
    linarith
  · have hδ : 0 < (a - lineLimit f)/2 := by linarith
    filter_upwards [line_upper h one_pos (d := fun _ => 0) (K := fun n => n) (fun _ => le_rfl)
      tendsto_natCast_atTop_atTop (by simp) hδ] with n ⟨U, hUi, hUe, hU⟩
    have h1 : ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f) ≤
        ∫ X, U X ∂sampleLaw n (tailLaw f) :=
      integral_mono_ae (lineOracle_integrable h n) hUi (hU.mono fun X hX =>
        (lineKnotLoss_univ f X).trans (hX _ (fine_univ_line le_rfl (by positivity))))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity)
    linarith

/-- **All fine knot sets at once, for the oracle.** One error R, a function of the sample with mean
o(n^{-2/3}), such that for almost every sample and every fine set S the best histogram with knots in
S has loss at most R above the oracle. -/
theorem line_knots_uniform (h : LineH1 f) {A : ℝ} (hA : 0 < A) {d K : ℕ → ℝ} (h0 : ∀ n, 0 ≤ d n)
    (hK : Tendsto K atTop atTop)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ R n X) ∧
      (∀ᶠ n in atTop, Integrable (R n) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, R n X ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ S : Set ℝ,
        LineFine S (d n) (K n) (A * (n:ℝ)^(-(1/3):ℝ)) →
          lineKnotLoss f X S ≤ lineOracle f X + R n X := by
  classical
  set ℓ := lineLimit f with hℓ
  have hor := (line_sharp_risk h).2.2.2
  let P (n : ℕ) (U : (Fin n → ℝ) → ℝ) : Prop := Integrable U (sampleLaw n (tailLaw f)) ∧
    ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ S : Set ℝ,
      LineFine S (d n) (K n) (A * (n:ℝ)^(-(1/3):ℝ)) → lineKnotLoss f X S ≤ U X
  have hup (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∃ U, P n U ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (tailLaw f) ≤ ℓ + δ :=
    (line_upper h hA h0 hK hd hδ).mono fun n ⟨U, h2, h3, h4⟩ => ⟨U, ⟨h2, h4⟩, h3⟩
  have hlow (n : ℕ) (U) (hU : P n U) : ∀ᵐ X ∂sampleLaw n (tailLaw f), lineOracle f X ≤ U X :=
    hU.2.mono fun X hX => (lineKnotLoss_univ f X).trans
      (hX _ (fine_univ_line (h0 n) (by positivity)))
  -- For each n an upper bound with nearly the smallest mean.
  have hch (n : ℕ) : ∃ U, (∃ V, P n V) → P n U ∧ ∀ V, P n V →
      ∫ X, U X ∂sampleLaw n (tailLaw f) ≤ ∫ X, V X ∂sampleLaw n (tailLaw f) + 1/(n+1) := by
    by_cases hne : ∃ V, P n V
    · let E : Set ℝ := {v | ∃ V, P n V ∧ ∫ X, V X ∂sampleLaw n (tailLaw f) = v}
      have hE : E.Nonempty := let ⟨V, hV⟩ := hne; ⟨_, V, hV, rfl⟩
      have hb : BddBelow E := by
        refine ⟨0, ?_⟩
        rintro _ ⟨V, hV, rfl⟩
        exact integral_nonneg_of_ae
          ((hlow n V hV).mono fun X hX => (lineOracle_nonneg f X).trans hX)
      obtain ⟨_, ⟨U, hU, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hE
        (lt_add_of_pos_right (sInf E) (show (0:ℝ) < 1/(n+1) by positivity))
      exact ⟨U, fun _ => ⟨hU, fun V hV => hlt.le.trans
        (add_le_add (csInf_le hb ⟨V, hV, rfl⟩) le_rfl)⟩⟩
    · exact ⟨0, fun h => absurd h hne⟩
  choose U hU using hch
  have hP : ∀ᶠ n in atTop, P n (U n) :=
    (hup 1 one_pos).mono fun n ⟨V, hV, _⟩ => (hU n ⟨V, hV⟩).1
  have hUlim : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw n (tailLaw f)) atTop
      (𝓝 ℓ) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [hor.eventually_const_lt ha, hP] with n h1 h2
      exact h1.trans_le (mul_le_mul_of_nonneg_left
        (integral_mono_ae (lineOracle_integrable h n) h2.1 (hlow n _ h2)) (by positivity))
    · have h2 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
        have h3 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
        refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h3
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0:ℝ) < n := by exact_mod_cast hn
        have h4 : (n:ℝ)^(-(1/3):ℝ) = (n:ℝ)^(2/3:ℝ) * (1/n) := by
          rw [one_div (n:ℝ), ← Real.rpow_neg_one (n:ℝ), ← Real.rpow_add hn']; norm_num
        rw [h4]
        gcongr
        linarith
      have hδ : 0 < (a-ℓ)/2 := by linarith
      filter_upwards [hup _ hδ, h2.eventually_lt_const hδ] with n ⟨V, hV, h3⟩ h4
      have h5 := mul_le_mul_of_nonneg_left ((hU n ⟨V, hV⟩).2 V hV)
        (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
      rw [mul_add] at h5
      linarith
  refine ⟨fun n X => max (U n X - lineOracle f X) 0, fun n X => le_max_right _ _, ?_, ?_, ?_⟩
  · filter_upwards [hP] with n h1
    exact (h1.1.sub (lineOracle_integrable h n)).pos_part
  · have h1 := hUlim.sub hor
    rw [← hℓ, sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [hP] with n h2
    rw [← mul_sub, ← integral_sub h2.1 (lineOracle_integrable h n)]
    refine congrArg _ (integral_congr_ae ((hlow n _ h2).mono fun X hX => ?_))
    exact (max_eq_left (sub_nonneg.mpr hX)).symm
  · filter_upwards [hP] with n h1
    filter_upwards [h1.2] with X hX S hS
    linarith [hX S hS, le_max_left (U n X - lineOracle f X) 0]

end OracleCount.LineRisk
