import CountCurve.PointPrice
import BrownianRange.BothSigns

/-! # The means of the rises on both sides of a point

The largest rise above a line of slope d has tail e^{-2da} on each side of t, and the two sides are
independent. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local BrownianRange
open Penalised.Extreme.Fast.ScanGaussian (advance advance_meas)
open Penalised.Extreme.Fast.ScanUnique (pastPath pastPath_meas pastPath_eq pastPath_future)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
  {l m : ℝ}

theorem exp_half (hl : 0 < l) : ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(l*a))) =
    ENNReal.ofReal (1/l) := by
  have h1 : IntegrableOn (fun a : ℝ => Real.exp (-l*a)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 hl
  have h2 := integral_exp_mul_Ioi (a := -l) (by linarith) 0
  simp only [neg_mul] at h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun a => (Real.exp_pos _).le), h2]
  congr 1; simp

theorem tail_mean (hX : ∀ ω, 0 ≤ X ω) (hm : Measurable X) (hl : 0 < l)
    (ht : ∀ a, 0 ≤ a → P {ω | a ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-(l*a)))) :
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂P ≤ ENNReal.ofReal (1/l) := by
  rw [lintegral_eq_lintegral_meas_le P (ae_of_all _ hX) hm.aemeasurable, ← exp_half hl]
  exact setLIntegral_mono' measurableSet_Ioi fun a ha => ht a (le_of_lt ha)

theorem tail_exp (hX : ∀ ω, 0 ≤ X ω) (hm : Measurable X) (hm0 : 0 < m) (hl : m < l)
    (ht : ∀ a, 0 ≤ a → P {ω | a ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-(l*a)))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (m*X ω)) ∂P ≤ ENNReal.ofReal (l/(l-m)) := by
  have hd := sub_pos.2 hl
  have e : ∀ x : ℝ, ∫ a in (0:ℝ)..x, m*Real.exp (m*a) = Real.exp (m*x) - 1 := fun x => by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hm0.ne']
    simp [integral_exp]; field_simp
  have h1 := lintegral_comp_eq_lintegral_meas_le_mul P (f := X) (g := fun a => m*Real.exp (m*a))
    (ae_of_all _ hX) hm.aemeasurable (fun t _ => Continuous.intervalIntegrable (by fun_prop) _ _)
    (ae_of_all _ fun a => by positivity)
  simp only [e] at h1
  have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (m*X ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (m*X ω) - 1) ∂P + 1 := by
    have : ∫⁻ _ω, (1:ℝ≥0∞) ∂P = 1 := by simp
    rw [← this, ← lintegral_add_right _ measurable_const]
    refine lintegral_congr fun ω => ?_
    have := Real.one_le_exp (mul_nonneg hm0.le (hX ω))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one]; congr 1; ring
  rw [h2, h1]
  have h3 : ∫⁻ a in Ioi (0:ℝ), P {ω | a ≤ X ω} * ENNReal.ofReal (m*Real.exp (m*a)) ≤
      ENNReal.ofReal m * ENNReal.ofReal (1/(l-m)) := by
    rw [← exp_half hd, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
    refine (mul_le_mul_left (ht a (le_of_lt ha)) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hm0.le]
    congr 1
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  refine (add_le_add_left h3 1).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hm0.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity)
    zero_le_one]
  congr 1; field_simp; ring

theorem dmax_same {f g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (d : ℝ) (h : ∀ s ∈ Icc 0 L, f s = g s) :
    dmax f d L = dmax g d L := by
  unfold dmax
  congr 1
  refine image_congr fun x hx => ?_
  rw [h (L*x) ⟨mul_nonneg hL hx.1, mul_le_of_le_one_right hL hx.2⟩]

variable {t T d σ : ℝ}

theorem look_max_meas (σ d t : ℝ) : Measurable fun W : Path => dmax (look σ t W) d t := by
  refine Continuous.measurable (dmax_continuous (F := fun W : Path => look σ t W) ?_
    continuous_const _)
  unfold look Function.uncurry; fun_prop

theorem ahead_max_meas (σ d t L : ℝ) : Measurable fun W : Path => dmax (ahead σ t W) d L := by
  refine Continuous.measurable (dmax_continuous (F := fun W : Path => ahead σ t W) ?_
    continuous_const _)
  unfold ahead Function.uncurry; fun_prop

/-- The two sides of t are independent. -/
theorem sides_indep (ht : 0 ≤ t) (hT : t ≤ T) (σ σ' d m : ℝ) :
    ∫⁻ W, ENNReal.ofReal (Real.exp (m*dmax (look σ' t W) d t)) *
      ENNReal.ofReal (Real.exp (m*dmax (ahead σ t W) d (T-t))) ∂wiener =
    (∫⁻ W, ENNReal.ofReal (Real.exp (m*dmax (look σ' t W) d t)) ∂wiener) *
      ∫⁻ W, ENNReal.ofReal (Real.exp (m*dmax (ahead σ t W) d (T-t))) ∂wiener := by
  have h1 (W : Path) : dmax (look σ' t (pastPath t W)) d t = dmax (look σ' t W) d t :=
    dmax_same ht d fun s hs => by
      unfold look
      rw [pastPath_eq W ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩, pastPath_eq W ⟨ht, le_rfl⟩]
  have h2 (W : Path) : dmax (ahead σ 0 (advance t W)) d (T-t) = dmax (ahead σ t W) d (T-t) :=
    dmax_same (sub_nonneg.2 hT) d fun s hs => by simp [ahead, advance, max_eq_left hs.1]
  let A : Path → ℝ≥0∞ := fun W => ENNReal.ofReal (Real.exp (m*dmax (look σ' t W) d t))
  let B : Path → ℝ≥0∞ := fun W => ENNReal.ofReal (Real.exp (m*dmax (ahead σ 0 W) d (T-t)))
  have mA : Measurable A := ((look_max_meas σ' d t).const_mul m).exp.ennreal_ofReal
  have mB : Measurable B := ((ahead_max_meas σ d 0 (T-t)).const_mul m).exp.ennreal_ofReal
  have eA : ∀ W, A (pastPath t W) = ENNReal.ofReal (Real.exp (m*dmax (look σ' t W) d t)) :=
    fun W => by simp only [A, h1]
  have eB : ∀ W, B (advance t W) = ENNReal.ofReal (Real.exp (m*dmax (ahead σ t W) d (T-t))) :=
    fun W => by simp only [B, h2]
  simp only [← eA, ← eB]
  have hp := pastPath_future ht
  have hf : ∫⁻ W, B (advance t W) ∂wiener = ∫⁻ W, B W ∂wiener := by
    have := (measurePreserving_snd (μ := wiener.map (pastPath t)) (ν := wiener))
    have h3 := this.lintegral_comp mB
    rw [← hp.map_eq, lintegral_map (f := fun z : Path × Path => B z.2) (mB.comp measurable_snd)
      ((pastPath_meas t).prodMk (advance_meas t))] at h3
    exact h3
  rw [hf]
  calc ∫⁻ W, A (pastPath t W) * B (advance t W) ∂wiener
      = ∫⁻ z, A z.1 * B z.2 ∂((wiener.map (pastPath t)).prod wiener) := by
        rw [← hp.map_eq, lintegral_map (f := fun z : Path × Path => A z.1 * B z.2) ((mA.comp measurable_fst).mul (mB.comp measurable_snd))
          ((pastPath_meas t).prodMk (advance_meas t))]
    _ = _ := by
        rw [lintegral_prod_mul mA.aemeasurable mB.aemeasurable, lintegral_map mA (pastPath_meas t)]

theorem climb_exp (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ t) (hT : t ≤ T) (hd : 0 < d) (hm : 0 < m)
    (hmd : m < 2*d) : ∫⁻ W, ENNReal.ofReal (Real.exp (m*climb σ d T t W)) ∂wiener ≤
      ENNReal.ofReal ((2*d/(2*d-m))^2) := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have hT' := sub_nonneg.2 hT
  have e : ∀ W, ENNReal.ofReal (Real.exp (m*climb σ d T t W)) =
      ENNReal.ofReal (Real.exp (m*dmax (look (-σ) t W) d t)) *
        ENNReal.ofReal (Real.exp (m*dmax (ahead σ t W) d (T-t))) := fun W => by
    rw [climb, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [e]
  rw [sides_indep ht hT, sq, ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
  refine mul_le_mul' (tail_exp (fun W => dmax_nonneg (look_cont _ _ _) (by simp [look]) d ht)
    (look_max_meas _ _ _) hm hmd fun a ha => look_tail hσ' ht hd ha)
    (tail_exp (fun W => dmax_nonneg (ahead_cont _ _ _) (by simp [ahead]) d hT')
    (ahead_max_meas _ _ _ _) hm hmd fun a ha => ahead_tail hσ ht hT' hd ha)

/-- The mean of the rise on both sides. -/
theorem side_mean (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ t) (hT : t ≤ T) (hd : 0 < d) :
    ∫⁻ W, ENNReal.ofReal (side σ d T t W) ∂wiener ≤ ENNReal.ofReal (1/d) := by
  have hT' := sub_nonneg.2 hT
  have n1 := fun W => dmax_nonneg (look_cont σ t W) (by simp [look]) d ht
  have n2 := fun W => dmax_nonneg (ahead_cont σ t W) (by simp [ahead]) d hT'
  simp only [side, fun W => ENNReal.ofReal_add (n1 W) (n2 W)]
  rw [lintegral_add_left (look_max_meas _ _ _).ennreal_ofReal]
  refine (add_le_add
    (tail_mean n1 (look_max_meas _ _ _) (by positivity : 0 < 2*d) fun a ha => look_tail hσ ht hd ha)
    (tail_mean n2 (ahead_max_meas _ _ _ _) (by positivity : 0 < 2*d)
      fun a ha => ahead_tail hσ ht hT' hd ha)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; field_simp; ring

/-- The mean of the weight of a rise. -/
theorem heavy_mean (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ t) (hT : t ≤ T) {h : ℝ} (hh : 0 < h) :
    ∫⁻ W, ENNReal.ofReal (heavy (climb σ (1.927/√h) T t W/√h)) ∂wiener ≤
      ENNReal.ofReal 0.0057 := by
  have hq : 0 < √h := Real.sqrt_pos.2 hh
  have e : ∀ W, ENNReal.ofReal (heavy (climb σ (1.927/√h) T t W/√h)) =
      ENNReal.ofReal (3.2*Real.exp (-9.8976)) *
        ENNReal.ofReal (Real.exp (3.2/√h*climb σ (1.927/√h) T t W)) := fun W => by
    rw [← ENNReal.ofReal_mul (by positivity), heavy, mul_assoc, ← Real.exp_add]
    congr 3; ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (climb_exp hσ ht hT (by positivity) (by positivity) (by
    rw [mul_div_assoc']; gcongr; norm_num)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : 2*(1.927/√h)/(2*(1.927/√h)-3.2/√h) = 3.854/0.654 := by field_simp; norm_num
  rw [e2]
  have h1 : Real.exp (-9.8976) ≤ 0.0000511 := by
    have a : (2.718:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have b : Real.exp 9.8976 = Real.exp 1^10*Real.exp (-0.1024) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; norm_num
    have c := Real.add_one_le_exp (-0.1024)
    rw [b]
    calc _ ≤ (2.718:ℝ)^10*0.8976 := by norm_num
      _ ≤ _ := by gcongr; linarith
  nlinarith

end OracleCount.CountCurve
