module

public import BrownianRange.Charge
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # An upper bound for the constant C

`upper_bound`: every scale b and every polynomial bound for the arcsine give an upper bound. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)
open BrownianC SharpRisk AlmostSure

variable {b δ t T : ℝ}

/-! ### The energy of the smoothed path -/

theorem slope_mean (hb : 0 < b) (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫ W : Path, slope b T W t^2 ∂wiener ≤ b/4 := by
  have h2 := fwd_L2 b ht
  have h3 := bwd_L2 b ht htT
  have i1 : Integrable (fun W : Path => b^2/4 * (fwd b W t * fwd b W t)) wiener :=
    (h2.integrable_mul h2).const_mul _
  have i2 : Integrable (fun W : Path => b^2/2 * (fwd b W t * bwd b T W t)) wiener :=
    (h2.integrable_mul h3).const_mul _
  have i3 : Integrable (fun W : Path => b^2/4 * (bwd b T W t * bwd b T W t)) wiener :=
    (h3.integrable_mul h3).const_mul _
  have e (W : Path) : slope b T W t^2 = b^2/4 * (fwd b W t * fwd b W t) +
      b^2/2 * (fwd b W t * bwd b T W t) + b^2/4 * (bwd b T W t * bwd b T W t) := by
    unfold slope; ring
  have i4 : Integrable (fun W : Path => b^2/4 * (fwd b W t * fwd b W t) +
    b^2/2 * (fwd b W t * bwd b T W t)) wiener := i1.add i2
  simp only [e]
  rw [integral_add i4 i3, integral_add i1 i2]
  simp only [integral_const_mul]
  rw [fwd_bwd b ht le_rfl htT, fwd_fwd hb.ne' ht le_rfl, bwd_bwd hb.ne' ht le_rfl htT]
  simp only [sub_self, mul_zero, exp_zero, one_mul]
  have e1 := (exp_pos (-(2*b*t))).le
  have e2 := (exp_pos (-(2*b*(T-t)))).le
  have e3 : b^2/4*((1-exp (-(2*b*t)))/(2*b)) + b^2/4*((1-exp (-(2*b*(T-t))))/(2*b)) =
      b/4 - b/8*(exp (-(2*b*t)) + exp (-(2*b*(T-t)))) := by field_simp; ring
  have := mul_nonneg hb.le (add_nonneg e1 e2)
  linarith

theorem energy_mean (hb : 0 < b) (hT : 0 ≤ T) :
    Integrable (fun W : Path => ∫ t in (0:ℝ)..T, slope b T W t^2) wiener ∧
      ∫ W : Path, (∫ t in (0:ℝ)..T, slope b T W t^2) ∂wiener ≤ b/4*T := by
  have hi : Integrable (fun p : ℝ × Path => slope b T p.2 p.1^2) (strip T) := by
    have h : MemLp (fun p : ℝ × Path => slope b T p.2 p.1) 2 (strip T) := by
      unfold slope
      exact ((strip_fwd hb.ne' T).add (strip_bwd hb.ne' T)).const_mul (b/2)
    exact h.integrable_sq
  simp only [intervalIntegral.integral_of_le hT]
  refine ⟨hi.integral_prod_right, ?_⟩
  have hsw : ∫ W : Path, (∫ t in Ioc 0 T, slope b T W t^2) ∂wiener =
      ∫ p, slope b T p.2 p.1^2 ∂strip T :=
    (integral_prod_symm (fun p : ℝ × Path => slope b T p.2 p.1^2) hi).symm
  rw [hsw, strip, integral_prod _ hi]
  have hc : ∫ _ in Ioc 0 T, b/4 = b/4*T := by
    rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (by linarith)]
    simp [mul_comm]
  rw [← hc]
  exact setIntegral_mono_on hi.integral_prod_left (integrableOn_const (by simp)) measurableSet_Ioc
    fun t ht => slope_mean hb ht.1.le ht.2

/-! ### The mean cost on [0,(n+2)δ] -/

theorem open_path (T : ℝ) (W : Path) :
    openOpt T (path (fun (t : ℝ≥0) (W : Path) => W t) W) = openOpt T W := by
  refine iInf_congr fun B => Finset.sum_congr rfl fun e he => ?_
  have hp := B.2.proper e he
  simp only [openCost, path, Real.coe_toNNReal _ hp.1, Real.coe_toNNReal _ (hp.1.trans hp.2.1.le)]

/-- The lag part of the bound. -/
def tailSum (b δ : ℝ) (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  3*δ^2 + 2/π * ∑ k ∈ Finset.range N, a k * (1/(2*b*(2*k+1))^2 + δ*(2/(2*b*(2*k+1))))

theorem open_mean (hb : 0 < b) (hδ : 0 < δ) {N : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (harc : ∀ x, 0 ≤ x → x ≤ 1 → arcsin x ≤ ∑ k ∈ Finset.range N, a k * x^(2*k+1)) (n : ℕ) :
    ∫ W : Path, openOpt ((n+2)*δ) (path (fun (t : ℝ≥0) (W : Path) => W t) W) ∂wiener ≤
      (b/4 + tailSum b δ a N/2) * ((n+2)*δ) := by
  set T := ((n:ℝ)+2)*δ with hTd
  have hT : 0 < T := by positivity
  have hY : 0 ≤ tailSum b δ a N := by
    unfold tailSum
    have : 0 ≤ ∑ k ∈ Finset.range N, a k * (1/(2*b*(2*k+1))^2 + δ*(2/(2*b*(2*k+1)))) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (by positivity)
    positivity
  obtain ⟨hi, hm⟩ := energy_mean hb hT.le
  have hj (j : ℕ) (h : j ∈ Finset.range (n+2)) : (j:ℝ)*δ < T := by
    have : (j:ℝ) < n+2 := by exact_mod_cast Finset.mem_range.1 h
    exact mul_lt_mul_of_pos_right this hδ
  have hrow (j : ℕ) : ∃ F : Path → ℝ≥0∞, Measurable F ∧ (j ∈ Finset.range (n+2) →
      (∀ W : Path, ENNReal.ofReal (row (resid b T W) δ j) ≤ F W) ∧
        ∫⁻ W, F W ∂wiener ≤ ENNReal.ofReal (δ/2*tailSum b δ a N)) := by
    by_cases h : j ∈ Finset.range (n+2)
    · obtain ⟨F, h1, h2, h3⟩ := row_mean hb hδ (hj j h)
      refine ⟨F, h1, fun _ => ⟨h2, h3.trans (ENNReal.ofReal_le_ofReal ?_)⟩⟩
      have := mul_le_mul_of_nonneg_left (lag_sum hb hδ ha harc j) (by positivity : 0 ≤ δ/2)
      unfold tailSum
      refine le_trans (le_of_eq ?_) this
      ring
    · exact ⟨0, measurable_zero, fun h' => absurd h' h⟩
  choose F hF1 hF2 using hrow
  have he0 (W : Path) : 0 ≤ ∫ t in (0:ℝ)..T, slope b T W t^2 :=
    intervalIntegral.integral_nonneg hT.le fun t _ => sq_nonneg _
  have hpt (W : Path) : ENNReal.ofReal (openOpt T (path (fun (t : ℝ≥0) (W : Path) => W t) W)) ≤
      ENNReal.ofReal (∫ t in (0:ℝ)..T, slope b T W t^2) + ∑ j ∈ Finset.range (n+2), F j W := by
    rw [open_path]
    have h1 := open_upper (w := W) (R := resid b T W) hδ (slope_cont W.continuous b T)
      (smooth_deriv W.continuous b T) n
    refine (ENNReal.ofReal_le_ofReal h1).trans ((ENNReal.ofReal_add_le).trans ?_)
    gcongr
    unfold charge
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => row_nonneg hδ.le _ k]
    exact Finset.sum_le_sum fun j hj => (hF2 j hj).1 W
  have hoi := openOpt_integrable wiener_brownian hT
  have hon : 0 ≤ᵐ[wiener] fun W : Path => openOpt T (path (fun (t : ℝ≥0) (W : Path) => W t) W) :=
    Eventually.of_forall fun W => openOpt_nonneg T _
  have hall : ENNReal.ofReal (∫ W : Path, openOpt T (path (fun (t : ℝ≥0) (W : Path) => W t) W)
      ∂wiener) ≤ ENNReal.ofReal ((b/4 + tailSum b δ a N/2) * T) := by
    rw [ofReal_integral_eq_lintegral_ofReal hoi hon]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ (Finset.measurable_sum _ fun j _ => hF1 j),
      lintegral_finsetSum _ fun j _ => hF1 j,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall he0)]
    refine (add_le_add (ENNReal.ofReal_le_ofReal hm)
      (Finset.sum_le_sum fun j hj => (hF2 j hj).2)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [hTd]; push_cast; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hall

/-- **An upper bound for C from any scale b and any polynomial bound for the arcsine.** -/
theorem upper_bound (hb : 0 < b) {N : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (harc : ∀ x, 0 ≤ x → x ≤ 1 → arcsin x ≤ ∑ k ∈ Finset.range N, a k * x^(2*k+1)) :
    sharpC ≤ b/4 + 1/(4*π*b^2) * ∑ k ∈ Finset.range N, a k/(2*k+1)^2 := by
  have h1 (δ : ℝ) (hδ : 0 < δ) : sharpC ≤ b/4 + tailSum b δ a N/2 := by
    have ht : Tendsto (fun n : ℕ => ((n:ℝ)+2)*δ) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hδ
    refine le_of_tendsto' ((open_tendsto wiener_brownian).comp ht) fun n => ?_
    exact (div_le_iff₀ (by positivity)).2 (open_mean hb hδ ha harc n)
  have h2 : Tendsto (fun δ => b/4 + tailSum b δ a N/2) (𝓝[>] 0) (𝓝 (b/4 + tailSum b 0 a N/2)) := by
    have : Continuous fun δ => b/4 + tailSum b δ a N/2 := by unfold tailSum; fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with δ hδ using h1 δ hδ)).trans
    (le_of_eq ?_)
  unfold tailSum
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, zero_mul,
    add_zero]
  rw [Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp; ring

end OracleCount.BrownianRange
