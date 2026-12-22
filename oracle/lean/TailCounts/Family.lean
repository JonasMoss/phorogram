module

public import TailCounts.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Densities g(log s)/s with s = √(e^{2e}+x²)

A primitive of g in y = log x controls both the tail and the mass between x and 3x. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

/-- A smooth version of max(|x|, e^e). -/
def smoothAbs (x : ℝ) : ℝ := √(Real.exp (Real.exp 1) ^ 2 + x ^ 2)

/-- g is positive, continuous and decreasing on [e,∞), and -Ψ is a primitive that vanishes at ∞. -/
structure TailGen (g Ψ : ℝ → ℝ) : Prop where
  pos : ∀ y ≥ Real.exp 1, 0 < g y
  cont : ContinuousOn g (Ici (Real.exp 1))
  anti : AntitoneOn g (Ici (Real.exp 1))
  deriv : ∀ y ≥ Real.exp 1, HasDerivAt Ψ (-g y) y
  lim : Tendsto Ψ atTop (𝓝 0)

def rawTail (g : ℝ → ℝ) (x : ℝ) : ℝ := g (Real.log (smoothAbs x)) / smoothAbs x

def tailDensity (g : ℝ → ℝ) (x : ℝ) : ℝ := rawTail g x / ∫ t, rawTail g t

variable {g Ψ : ℝ → ℝ} {x y : ℝ}

theorem smoothAbs_sq (x : ℝ) : smoothAbs x ^ 2 = Real.exp (Real.exp 1) ^ 2 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem smoothAbs_ge (x : ℝ) : Real.exp (Real.exp 1) ≤ smoothAbs x :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])

theorem smoothAbs_pos (x : ℝ) : 0 < smoothAbs x := (Real.exp_pos _).trans_le (smoothAbs_ge x)

theorem abs_le_smoothAbs (x : ℝ) : |x| ≤ smoothAbs x :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (Real.exp (Real.exp 1))])

theorem log_smoothAbs_ge (x : ℝ) : Real.exp 1 ≤ Real.log (smoothAbs x) := by
  rw [Real.le_log_iff_exp_le (smoothAbs_pos x)]; exact smoothAbs_ge x

theorem smoothAbs_mono (hx : 0 ≤ x) (hxy : x ≤ y) : smoothAbs x ≤ smoothAbs y :=
  Real.sqrt_le_sqrt (by nlinarith)

theorem continuous_smoothAbs : Continuous smoothAbs := by unfold smoothAbs; fun_prop

theorem hasDerivAt_smoothAbs (x : ℝ) : HasDerivAt smoothAbs (x / smoothAbs x) x := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (Real.exp 1) ^ 2 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (Real.exp (Real.exp 1) ^ 2)
  exact (h.sqrt (by positivity)).congr_deriv (mul_div_mul_left _ _ two_ne_zero)

namespace TailGen

theorem raw_pos (h : TailGen g Ψ) (x : ℝ) : 0 < rawTail g x :=
  div_pos (h.pos _ (log_smoothAbs_ge x)) (smoothAbs_pos x)

theorem raw_cont (h : TailGen g Ψ) : Continuous (rawTail g) := by
  refine Continuous.div ?_ continuous_smoothAbs fun x => (smoothAbs_pos x).ne'
  exact h.cont.comp_continuous (continuous_smoothAbs.log fun x => (smoothAbs_pos x).ne')
    log_smoothAbs_ge

theorem raw_anti (h : TailGen g Ψ) (hx : 0 ≤ x) (hxy : x ≤ y) : rawTail g y ≤ rawTail g x :=
  div_le_div₀ (h.pos _ (log_smoothAbs_ge x)).le
    (h.anti (log_smoothAbs_ge x) (log_smoothAbs_ge y)
      (Real.log_le_log (smoothAbs_pos x) (smoothAbs_mono hx hxy)))
    (smoothAbs_pos x) (smoothAbs_mono hx hxy)

theorem raw_even (g : ℝ → ℝ) (x : ℝ) : rawTail g (-x) = rawTail g x := by
  unfold rawTail smoothAbs; rw [neg_sq]

theorem primitive (h : TailGen g Ψ) (x : ℝ) :
    HasDerivAt (fun x => -Ψ (Real.log (smoothAbs x))) (rawTail g x * (x / smoothAbs x)) x := by
  have h1 := ((hasDerivAt_smoothAbs x).log (smoothAbs_pos x).ne')
  refine ((h.deriv _ (log_smoothAbs_ge x)).comp x h1).neg.congr_deriv ?_
  unfold rawTail; field_simp

theorem primitive_lim (h : TailGen g Ψ) :
    Tendsto (fun x => -Ψ (Real.log (smoothAbs x))) atTop (𝓝 0) := by
  have h1 : Tendsto smoothAbs atTop atTop :=
    tendsto_atTop_mono (fun x => (le_abs_self x).trans (abs_le_smoothAbs x)) tendsto_id
  simpa using (h.lim.comp (Real.tendsto_log_atTop.comp h1)).neg

theorem weighted_integrable (h : TailGen g Ψ) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x => rawTail g x * (x / smoothAbs x)) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => h.primitive x) (fun x hx =>
    mul_nonneg (h.raw_pos x).le (div_nonneg (ha.trans (le_of_lt hx)) (smoothAbs_pos x).le)) h.primitive_lim

theorem raw_integrable (h : TailGen g Ψ) : Integrable (rawTail g) := by
  have h1 : IntegrableOn (rawTail g) (Ioi 1) := by
    refine Integrable.mono' ((h.weighted_integrable zero_le_one).const_mul (smoothAbs 1))
      h.raw_cont.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun x hx => ?_))
    have hx : (1:ℝ) < x := hx
    rw [Real.norm_eq_abs, abs_of_pos (h.raw_pos x)]
    have : 1 ≤ smoothAbs 1 * (x / smoothAbs x) := by
      rw [← mul_div_assoc, one_le_div (smoothAbs_pos x)]
      refine le_of_sq_le_sq ?_ (mul_nonneg (smoothAbs_pos 1).le (by linarith))
      rw [mul_pow, smoothAbs_sq, smoothAbs_sq]
      nlinarith [mul_nonneg (sq_nonneg (Real.exp (Real.exp 1))) (show 0 ≤ x ^ 2 - 1 by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left this (h.raw_pos x).le]
  have h2 : IntegrableOn (rawTail g) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (h.raw_cont.integrableOn_Ioc).union h1
  have h3 : IntegrableOn (rawTail g) (Iic 0) := by
    have := h2.congr_set_ae Ioi_ae_eq_Ici.symm
    have h4 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := rawTail g) (s := Ici 0)
    simp only [neg_preimage, neg_Ici, neg_zero] at h4
    have := h4.mpr this
    simpa [Function.comp_def, raw_even] using this
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  exact h3.union h2

theorem norm_pos (h : TailGen g Ψ) : 0 < ∫ t, rawTail g t :=
  (integral_pos_iff_support_of_nonneg (fun x => (h.raw_pos x).le) h.raw_integrable).mpr (by
    rw [show Function.support (rawTail g) = univ from eq_univ_of_forall fun x => (h.raw_pos x).ne']
    simp)

theorem density (h : TailGen g Ψ) : SquareDensity (tailDensity g) := by
  have hZ := h.norm_pos
  refine ⟨fun x => (div_pos (h.raw_pos x) hZ).le, h.raw_integrable.div_const _, ?_, ?_⟩
  · unfold tailDensity; rw [integral_div, div_self hZ.ne']
  · have hb (x) : tailDensity g x ≤ tailDensity g 0 := by
      refine div_le_div_of_nonneg_right ?_ hZ.le
      rcases le_total 0 x with hx | hx
      · exact h.raw_anti le_rfl hx
      · rw [← raw_even g x]; exact h.raw_anti le_rfl (by linarith)
    refine Integrable.mono' ((h.raw_integrable.div_const (∫ t, rawTail g t)).const_mul (tailDensity g 0))
      ((h.raw_cont.div_const _).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h0 : 0 ≤ tailDensity g x := (div_pos (h.raw_pos x) hZ).le
    change ‖tailDensity g x ^ 2‖ ≤ tailDensity g 0 * tailDensity g x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (hb x) h0

theorem shape (h : TailGen g Ψ) :
    TailShape (tailDensity g) (2 * Real.exp (Real.exp 1)) := by
  have hZ := h.norm_pos
  refine ⟨fun x hx y _ hxy => div_le_div_of_nonneg_right (h.raw_anti (le_of_lt hx) hxy) hZ.le,
    fun x hx => ?_⟩
  have hc := Real.exp_pos (Real.exp 1)
  have hx0 : 0 ≤ x := by linarith
  unfold tailDensity
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  have h1 := h.anti (log_smoothAbs_ge x) (log_smoothAbs_ge (2 * x))
      (Real.log_le_log (smoothAbs_pos x) (smoothAbs_mono hx0 (by linarith)))
  have h2 : smoothAbs x ≤ 3 / 5 * smoothAbs (2 * x) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (smoothAbs_pos _).le)
    rw [mul_pow, smoothAbs_sq, smoothAbs_sq]
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 2 * Real.exp (Real.exp 1)) hx]
  have h3 := h.pos _ (log_smoothAbs_ge x)
  unfold rawTail
  rw [mul_div_assoc', div_le_div_iff₀ (smoothAbs_pos _) (smoothAbs_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (smoothAbs_pos x).le, mul_le_mul_of_nonneg_left h2 h3.le]

/-- Mass between x and 3x. -/
theorem mass_triple (h : TailGen g Ψ) (hx : Real.exp (Real.exp 1) ≤ x) :
    mass (tailDensity g) x (3 * x) ≤ 2 * g (Real.log x) / ∫ t, rawTail g t := by
  have hZ := h.norm_pos
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hlog : Real.exp 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have h1 : mass (tailDensity g) x (3 * x) ≤ tailDensity g x * (3 * x - x) :=
    mass_le_of_le h.density.integrable (by linarith) fun t ht =>
      h.shape.anti hx0 (hx0.trans_le ht.1) ht.1
  refine h1.trans ?_
  unfold tailDensity
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  have hxs : x ≤ smoothAbs x := (le_abs_self x).trans (abs_le_smoothAbs x)
  have h2 := h.anti hlog (log_smoothAbs_ge x) (Real.log_le_log hx0 hxs)
  unfold rawTail
  rw [div_mul_eq_mul_div, div_le_iff₀ (smoothAbs_pos x)]
  have h3 := h.pos _ (log_smoothAbs_ge x)
  nlinarith [mul_le_mul h2 hxs hx0.le (h.pos _ hlog).le]

/-- Mass beyond x. -/
theorem tail_lower (h : TailGen g Ψ) (hx : 0 ≤ x) :
    Ψ (Real.log (smoothAbs x)) / (∫ t, rawTail g t) ≤ ∫ t in Ici x, tailDensity g t := by
  unfold tailDensity
  rw [integral_div, integral_Ici_eq_integral_Ioi]
  refine div_le_div_of_nonneg_right ?_ h.norm_pos.le
  have h1 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := x) (fun x _ => h.primitive x) (fun t ht =>
    mul_nonneg (h.raw_pos t).le (div_nonneg (hx.trans (le_of_lt ht)) (smoothAbs_pos t).le))
    h.primitive_lim
  rw [zero_sub, neg_neg] at h1
  rw [← h1]
  refine setIntegral_mono_on (h.weighted_integrable hx) h.raw_integrable.integrableOn
    measurableSet_Ioi fun t _ => ?_
  refine mul_le_of_le_one_right (h.raw_pos t).le ((div_le_one (smoothAbs_pos t)).mpr ?_)
  exact (le_abs_self t).trans (abs_le_smoothAbs t)

theorem psi_anti (h : TailGen g Ψ) : AntitoneOn Ψ (Ici (Real.exp 1)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun y hy => (h.deriv y hy).continuousAt.continuousWithinAt)
    (fun y hy => (h.deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    fun y hy => ?_
  rw [(h.deriv y (interior_subset hy)).deriv]
  exact neg_nonpos.mpr (h.pos y (interior_subset hy)).le

/-- **The family bound.** If n g(y n) stays bounded and n Ψ(2 y n) → ∞ for some y n → ∞,
then m⁻ ≥ c n Ψ(2 y n) with probability tending to one. -/
theorem counts (h : TailGen g Ψ) {y : ℕ → ℝ} (hy : Tendsto y atTop atTop) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ᶠ n : ℕ in atTop, n * g (y n) ≤ K)
    (hΨ : Tendsto (fun n : ℕ => n * Ψ (2 * y n)) atTop atTop) :
    ∃ c > 0, Tendsto (fun n => sampleLaw n (tailLaw (tailDensity g))
      {X | (leastCount (tailDensity g) X : ℝ) < c * (n * Ψ (2 * y n))}) atTop (𝓝 0) := by
  have hZ := h.norm_pos
  set Z := ∫ t, rawTail g t
  have hK' : 0 < 2 * K / Z + 1 := by positivity
  obtain ⟨c, hc, hmain⟩ := tail_counts hK'
  let ξ : ℕ → ℝ := fun n => Real.exp (y n)
  have hξ : Tendsto ξ atTop atTop := Real.tendsto_exp_atTop.comp hy
  have hlow : ∀ᶠ n : ℕ in atTop, n * Ψ (2 * y n) / Z ≤ tailCount (tailDensity g) n (ξ n) := by
    filter_upwards [hξ.eventually_ge_atTop (Real.exp (Real.exp 1) ^ 2 + 1),
      hy.eventually_ge_atTop (Real.exp 1)] with n h1 h2
    have hpos := Real.exp_pos (y n)
    have h3 : Real.log (smoothAbs (ξ n)) ≤ 2 * y n := by
      rw [Real.log_le_iff_le_exp (smoothAbs_pos _), two_mul, Real.exp_add]
      change _ ≤ ξ n * ξ n
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [smoothAbs_sq]
      have a1 : 1 ≤ ξ n := by nlinarith [sq_nonneg (Real.exp (Real.exp 1))]
      have a2 : Real.exp (Real.exp 1) ^ 2 + 1 ≤ ξ n ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.exp (Real.exp 1)), mul_le_mul_of_nonneg_left a2 (sq_nonneg (ξ n))]
    have h4 := h.tail_lower (x := ξ n) hpos.le
    have h5 := h.psi_anti (log_smoothAbs_ge (ξ n))
      (show Real.exp 1 ≤ 2 * y n by linarith [Real.exp_pos 1]) h3
    unfold tailCount
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h5 hZ.le).trans h4)
      (Nat.cast_nonneg n)
  have h3 : ∀ᶠ n : ℕ in atTop, ∀ x ≥ ξ n, n * mass (tailDensity g) x (3 * x) < 2 * K / Z + 1 := by
    filter_upwards [hg, hy.eventually_ge_atTop (Real.exp 1)] with n h1 h2 x hx
    have hξ0 := Real.exp_pos (y n)
    have hx' : Real.exp (Real.exp 1) ≤ x := (Real.exp_le_exp.mpr h2).trans hx
    have h4 : y n ≤ Real.log x := (Real.le_log_iff_exp_le (hξ0.trans_le hx)).mpr hx
    have h5 := h.anti h2 (h2.trans h4) h4
    have h6 := mul_le_mul_of_nonneg_left (h.mass_triple hx') (Nat.cast_nonneg (α := ℝ) n)
    have h7 : (n : ℝ) * (2 * g (Real.log x) / Z) ≤ 2 * K / Z := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hZ.le
      nlinarith [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n)]
    linarith
  have ha := tendsto_atTop_mono' atTop hlow (hΨ.atTop_div_const hZ)
  refine ⟨c / Z, by positivity, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hmain h.density h.shape hξ h3 ha) (Eventually.of_forall fun _ => zero_le) ?_⟩
  filter_upwards [hlow] with n hn
  refine measure_mono fun X hX => ?_
  have hX' : (leastCount (tailDensity g) X : ℝ) < c / Z * (n * Ψ (2 * y n)) := hX
  refine lt_of_lt_of_le hX' ?_
  calc c / Z * (n * Ψ (2 * y n)) = c * (n * Ψ (2 * y n) / Z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn hc.le

end TailGen
end OracleCount
