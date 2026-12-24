module

public import TautString.Point
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # The second moment of the slope at a point

`risk_point`: under the assumptions of `slope_tendsto`, and if the fourth moments of
n^{1/3}(slope - f(x)) are bounded, n^{2/3} E(slope - f(x))² tends to `tautG` (f(x)|f'(x)|)^{2/3}. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ} {f : ℝ → ℝ} {x d : ℝ}

/-- The second moment as an integral of the tails. -/
theorem sq_layer [IsFiniteMeasure μ] (hY : AEMeasurable Y μ) :
    ∫⁻ ω, ENNReal.ofReal (Y ω^2) ∂μ =
      ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (2*u*μ.real {ω | u < |Y ω|}) := by
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun ω => |Y ω|)
    (ae_of_all _ fun _ => abs_nonneg _) (continuous_abs.measurable.comp_aemeasurable hY)
    (p := 2) two_pos
  have e (ω : Ω) : |Y ω|^(2:ℝ) = Y ω^2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  simp only [e] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu : 0 < u := hu
  rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul two_pos.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  ring

/-- The bound for the tails from the fourth moment. -/
theorem tail_four [IsProbabilityMeasure μ] (hY : AEMeasurable Y μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ ω, ENNReal.ofReal (Y ω^4) ∂μ ≤ ENNReal.ofReal C) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | u < |Y ω|} ≤ C/u^4 := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun ω => ENNReal.ofReal (Y ω^4))
    ((by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (y^4)).comp_aemeasurable hY)
    (ENNReal.ofReal (u^4))
  have h2 : μ {ω | u < |Y ω|} ≤ μ {ω | ENNReal.ofReal (u^4) ≤ ENNReal.ofReal (Y ω^4)} := by
    refine measure_mono fun ω hω => ENNReal.ofReal_le_ofReal ?_
    have hω : u < |Y ω| := hω
    rw [← Even.pow_abs (by decide : Even 4) (Y ω)]
    exact pow_le_pow_left₀ hu.le hω.le 4
  have h3 := ((mul_le_mul_right h2 _).trans h1).trans h
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hC] at h4
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h4

/-- The second moment of the limit law. -/
theorem up_moment : ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (2*u*(2*upProb u)) =
    ENNReal.ofReal (∫ u in Ioi (0:ℝ), 4*u*upProb u) := by
  have hi : IntegrableOn (fun u => 4*u*upProb u) (Ioi 0) := by
    refine (upProb_integrable.const_mul 4).congr (ae_of_all _ fun u => ?_)
    exact (mul_assoc _ _ _).symm
  rw [ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu : 0 < u := hu
    exact mul_nonneg (by linarith) (upProb_mem u).1)]
  refine lintegral_congr fun u => ?_
  congr 1; ring

/-- Convergence of the second moments from the limits of the tails and a bound for the fourth
moments. -/
theorem second_moment {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] (P : (n : ℕ) → Measure (E n))
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → E n → ℝ}
    (hY : ∀ᶠ n in atTop, AEMeasurable (Y n) (P n)) {C : ℝ} (hC : 0 ≤ C)
    (h4 : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (Y n ω^4) ∂P n ≤ ENNReal.ofReal C)
    (h1 : ∀ u : ℝ, Tendsto (fun n => (P n).real {ω | u < Y n ω}) atTop (𝓝 (upProb u)))
    (h2 : ∀ u : ℝ, Tendsto (fun n => (P n).real {ω | Y n ω < u}) atTop (𝓝 (1 - upProb u))) :
    Tendsto (fun n => ∫ ω, Y n ω^2 ∂P n) atTop (𝓝 (∫ u in Ioi (0:ℝ), 4*u*upProb u)) := by
  have htail (u : ℝ) (hu : 0 < u) :
      Tendsto (fun n => (P n).real {ω | u < |Y n ω|}) atTop (𝓝 (2*upProb u)) := by
    have h3 := (h1 u).add (h2 (-u))
    rw [upProb_neg, sub_sub_cancel, ← two_mul] at h3
    refine h3.congr' (hY.mono fun n hn => ?_)
    have e : {ω | u < |Y n ω|} = {ω | u < Y n ω} ∪ {ω | Y n ω < -u} := by
      ext ω; simp only [mem_ofPred_eq, mem_union, lt_abs, lt_neg]
    beta_reduce
    rw [e, measureReal_union₀ (nullMeasurableSet_lt hn aemeasurable_const)]
    refine Disjoint.aedisjoint (disjoint_left.mpr fun ω h5 h6 => ?_)
    have h5 : u < Y n ω := h5
    have h6 : Y n ω < -u := h6
    linarith
  let b (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (if u ≤ 1 then 2 else 2*C*u^(-3:ℝ))
  have hb : ∫⁻ u in Ioi (0:ℝ), b u ≠ ∞ := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine ne_top_of_le_ne_top ?_ (lintegral_union_le _ _ _)
    refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
    · rw [setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal 2) measurableSet_Ioc
        fun u hu => by simp only [b, ite_eq_left hu.2]]
      simp
    · rw [setLIntegral_congr_fun (g := fun u => ENNReal.ofReal (2*C*u^(-3:ℝ))) measurableSet_Ioi
        fun u hu => by simp only [b, ite_eq_right (not_le.mpr (mem_Ioi.mp hu))]]
      exact ((integrableOn_Ioi_rpow_of_lt (show (-3:ℝ) < -1 by norm_num) one_pos).const_mul
        (2*C)).lintegral_lt_top.ne
  have key : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (Y n ω^2) ∂P n) atTop
      (𝓝 (ENNReal.ofReal (∫ u in Ioi (0:ℝ), 4*u*upProb u))) := by
    rw [← up_moment]
    have h5 : Tendsto (fun n => ∫⁻ u in Ioi (0:ℝ),
        ENNReal.ofReal (2*u*(P n).real {ω | u < |Y n ω|})) atTop
        (𝓝 (∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (2*u*(2*upProb u)))) := by
      refine tendsto_lintegral_filter_of_dominated_convergence b (Eventually.of_forall fun n => ?_)
        ?_ hb ?_
      · have : Antitone fun u : ℝ => (P n).real {ω | u < |Y n ω|} := fun u v huv =>
          measureReal_mono fun ω hω => huv.trans_lt hω
        have := this.measurable
        fun_prop
      · filter_upwards [hY, h4] with n hn1 hn2
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu : 0 < u := hu
        refine ENNReal.ofReal_le_ofReal ?_
        split_ifs with h6
        · have := measureReal_le_one (μ := P n) (s := {ω | u < |Y n ω|})
          have h7 : 0 ≤ (P n).real {ω | u < |Y n ω|} := measureReal_nonneg
          nlinarith
        · calc _ ≤ 2*u*(C/u^4) := by gcongr; exact tail_four hn1 hC hn2 hu
            _ = _ := by
              rw [Real.rpow_neg hu.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
              field_simp
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact ENNReal.tendsto_ofReal ((htail u hu).const_mul (2*u))
    exact h5.congr' (hY.mono fun n hn => (sq_layer hn).symm)
  have h0 : 0 ≤ ∫ u in Ioi (0:ℝ), 4*u*upProb u := setIntegral_nonneg measurableSet_Ioi
    fun u hu => mul_nonneg (by linarith [mem_Ioi.mp hu]) (upProb_mem u).1
  have h6 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp key
  rw [ENNReal.toReal_ofReal h0] at h6
  refine h6.congr' (hY.mono fun n hn => ?_)
  beta_reduce
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (hn.pow_const 2).aestronglyMeasurable]
  rfl

/-- **The risk of the slope at a point.** -/
theorem risk_point (hf : H1Density f) (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f d x)
    (hd0 : d ≠ 0) (hp : 0 < f x) (r : ℕ → ℝ) (s : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | ¬ Fits X (r n) x (κ/cube n) d (s n X)} ≤ ε)
    (hm : ∀ᶠ n in atTop, AEMeasurable (s n) (sampleLaw f n)) {C : ℝ} (hC : 0 ≤ C)
    (h4 : ∀ᶠ n in atTop, ∫⁻ X, ENNReal.ofReal ((cube n*(s n X - f x))^4) ∂sampleLaw f n ≤
      ENNReal.ofReal C) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (s n X - f x)^2 ∂sampleLaw f n) atTop
      (𝓝 (tautG * (f x*|d|)^(2/3:ℝ))) := by
  have := hf.prob
  have hθ : 0 < |d| := abs_pos.mpr hd0
  set a := slopeUnit (f x) d
  have ha : 0 < a := by unfold a slopeUnit; positivity
  have ha2 : a^2 = 4^(2/3:ℝ)*(f x*|d|)^(2/3:ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc]
    unfold a slopeUnit
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h := slope_tendsto hf hx hd hd0 hp r s hs
  let Y (n : ℕ) (X : Fin n → ℝ) : ℝ := cube n/a*(s n X - f x)
  have hY {n : ℕ} (hn : 0 < n) (u : ℝ) (X : Fin n → ℝ) :
      (u < Y n X ↔ f x + u*a/cube n < s n X) ∧ (Y n X < u ↔ s n X < f x + u*a/cube n) := by
    have hT := cube_pos hn
    simp only [Y]
    constructor
    · rw [div_mul_eq_mul_div, lt_div_iff₀ ha, ← lt_sub_iff_add_lt', div_lt_iff₀ hT, mul_comm (cube n)]
    · rw [div_mul_eq_mul_div, div_lt_iff₀ ha, ← sub_lt_iff_lt_add', lt_div_iff₀ hT, mul_comm (cube n)]
  have key := second_moment (fun n => sampleLaw f n) (Y := Y) (C := C/a^4)
    (hm.mono fun n hn => (hn.sub_const _).const_mul _) (by positivity) ?_
    (fun u => (h u).1.congr' ?_) (fun u => (h u).2.congr' ?_)
  · have h5 := key.const_mul (a^2)
    rw [ha2, show 4^(2/3:ℝ)*(f x*|d|)^(2/3:ℝ)*(∫ u in Ioi (0:ℝ), 4*u*upProb u) =
      tautG*(f x*|d|)^(2/3:ℝ) by unfold tautG; ring] at h5
    refine h5.congr fun n => ?_
    rw [← ha2]
    have e (X : Fin n → ℝ) : Y n X^2 = cube n^2/a^2*(s n X - f x)^2 := by simp only [Y]; ring
    have e2 : cube n^2 = (n:ℝ)^(2/3:ℝ) := by
      rw [cube, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    simp only [e]
    rw [integral_const_mul, e2]; field_simp
  · filter_upwards [h4] with n hn
    have e (X : Fin n → ℝ) : ENNReal.ofReal (Y n X^4) =
        ENNReal.ofReal (1/a^4)*ENNReal.ofReal ((cube n*(s n X - f x))^4) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; simp only [Y]; congr 1; ring
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_mul_one_div C, mul_comm C,
      ENNReal.ofReal_mul (by positivity)]
    gcongr
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact congrArg _ (Set.ext fun X => ((hY hn u X).1).symm)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact congrArg _ (Set.ext fun X => ((hY hn u X).2).symm)

end OracleCount.TautString
