module

public import Count.Mixture
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Limit theorems for the risk of one block

* `charFun_row`: a central limit theorem for sums of small variables that change with n, in terms
  of characteristic functions.
* `weak_dominated`: weak convergence and domination by a function whose integrals converge.
* `pratt`: the same for convergence almost everywhere. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk

/-! ### Sums of small variables -/

/-- Third order expansion of e^{iy}. -/
theorem exp_I_expand {y : ℝ} (h : |y| ≤ 1) :
    ‖Complex.exp (Complex.I * y) - 1 - Complex.I * y + (y:ℂ)^2/2‖ ≤ 3 * |y|^3 := by
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I * y) 3
  have e : Complex.exp (Complex.I * y) - ∑ m ∈ Finset.range 3, (Complex.I * y)^m / m.factorial =
      Complex.exp (Complex.I * y) - 1 - Complex.I * y + (y:ℂ)^2/2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, Complex.I_sq]
    norm_num [Nat.factorial]
    ring
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have h2 : Real.exp |y| ≤ 3 :=
    (Real.exp_le_exp.mpr h).trans Real.exp_one_lt_three.le
  nlinarith [pow_nonneg (abs_nonneg y) 3]

/-- Lyapunov form of the central limit theorem for sums of n functions of the sample. -/
theorem charFun_row {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℕ → ℝ → ℝ} {β : ℕ → ℝ} {v : ℝ}
    (hm : ∀ n, Measurable (Y n)) (hb : ∀ n x, |Y n x| ≤ β n) (hβ : Tendsto β atTop (𝓝 0))
    (h0 : ∀ n, ∫ x, Y n x ∂μ = 0)
    (hv : Tendsto (fun n : ℕ => (n:ℝ) * ∫ x, Y n x ^ 2 ∂μ) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => ∫ X : Fin n → ℝ, Complex.exp (Complex.I * ((∑ i, Y n (X i) : ℝ) : ℂ))
      ∂iidLaw μ n) atTop (𝓝 (Complex.exp (-(v:ℂ)/2))) := by
  let θ (n : ℕ) : ℂ := ∫ x, Complex.exp (Complex.I * Y n x) ∂μ
  have hpow (n : ℕ) : ∫ X : Fin n → ℝ, Complex.exp (Complex.I * ((∑ i, Y n (X i) : ℝ) : ℂ))
      ∂iidLaw μ n = (1 + (θ n - 1))^n := by
    have h1 := integral_fintype_prod_eq_pow (ι := Fin n)
      (fun x => Complex.exp (Complex.I * Y n x)) (μ := μ)
    rw [Fintype.card_fin] at h1
    rw [add_sub_cancel, ← h1, iidLaw]
    congr 1; ext X
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  simp_rw [hpow]
  apply Complex.tendsto_one_add_pow_exp_of_tendsto
  have hi1 (n : ℕ) : Integrable (Y n) μ :=
    Integrable.of_bound (hm n).aestronglyMeasurable (β n) (ae_of_all _ (hb n))
  have hi2 (n : ℕ) : Integrable (fun x => Y n x ^ 2) μ :=
    Integrable.of_bound ((hm n).pow_const 2).aestronglyMeasurable (β n ^ 2) (ae_of_all _ fun x => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb n x) 2)
  have hi3 (n : ℕ) : Integrable (fun x => Complex.exp (Complex.I * Y n x)) μ := by
    refine Integrable.of_bound (by have := hm n; fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have key (n : ℕ) (hn : β n ≤ 1) :
      ‖(n:ℂ) * (θ n - 1) + ((n * ∫ x, Y n x ^ 2 ∂μ : ℝ) : ℂ)/2‖ ≤
        3 * β n * (n * ∫ x, Y n x ^ 2 ∂μ) := by
    have h1 : θ n - 1 + ((∫ x, Y n x ^ 2 ∂μ : ℝ) : ℂ)/2 = ∫ x, (Complex.exp (Complex.I * Y n x) -
        1 - Complex.I * Y n x + (Y n x : ℂ)^2/2) ∂μ := by
      have i1 : Integrable (fun x => Complex.I * (Y n x : ℂ)) μ := (hi1 n).ofReal.const_mul _
      have i2 : Integrable (fun x => (Y n x : ℂ)^2/2) μ := by
        have := (hi2 n).ofReal (𝕜 := ℂ)
        simp only [Complex.coe_algebraMap, Complex.ofReal_pow] at this
        exact this.div_const 2
      have i3 : Integrable (fun x => Complex.exp (Complex.I * Y n x) - 1) μ :=
        (hi3 n).sub (integrable_const _)
      have i4 : Integrable (fun x => Complex.exp (Complex.I * Y n x) - 1 - Complex.I * Y n x) μ :=
        i3.sub i1
      rw [integral_add i4 i2, integral_sub i3 i1, integral_sub (hi3 n) (integrable_const _),
        integral_const_mul, integral_complex_ofReal, h0 n, integral_div]
      have : ∫ x, (Y n x : ℂ)^2 ∂μ = ((∫ x, Y n x ^ 2 ∂μ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]; simp
      rw [this]; simp [θ]
    have h2 : ‖θ n - 1 + ((∫ x, Y n x ^ 2 ∂μ : ℝ) : ℂ)/2‖ ≤ 3 * β n * ∫ x, Y n x ^ 2 ∂μ := by
      rw [h1, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hi2 n).const_mul _) (ae_of_all _ fun x => ?_)
      refine (exp_I_expand ((hb n x).trans hn)).trans ?_
      have h3 : |Y n x|^3 = |Y n x| * Y n x ^ 2 := by rw [← sq_abs (Y n x)]; ring
      rw [h3]
      nlinarith [hb n x, sq_nonneg (Y n x), mul_le_mul_of_nonneg_right (hb n x) (sq_nonneg (Y n x))]
    have h4 : (n:ℂ) * (θ n - 1) + ((n * ∫ x, Y n x ^ 2 ∂μ : ℝ) : ℂ)/2 =
        (n:ℂ) * (θ n - 1 + ((∫ x, Y n x ^ 2 ∂μ : ℝ) : ℂ)/2) := by push_cast; ring
    rw [h4, norm_mul, Complex.norm_natCast]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
  have h5 : Tendsto (fun n : ℕ => (n:ℂ) * (θ n - 1) + ((n * ∫ x, Y n x ^ 2 ∂μ : ℝ) : ℂ)/2)
      atTop (𝓝 0) := by
    have h6 := (hβ.const_mul 3).mul hv
    rw [mul_zero, zero_mul] at h6
    refine squeeze_zero_norm' ?_ h6
    filter_upwards [hβ.eventually_le_const one_pos] with n hn
    exact key n hn
  have h7 := h5.sub ((Complex.continuous_ofReal.tendsto v |>.comp hv).div_const 2)
  rw [zero_sub, ← neg_div] at h7
  exact h7.congr fun n => by simp only [Function.comp]; ring

/-! ### Lower limits on both sides -/

private theorem eventually_gt {u : ℕ → ℝ} {w ε : ℝ} (hu : ∀ n, 0 ≤ u n) (hε : 0 < ε)
    (h : ENNReal.ofReal w ≤ liminf (fun n => ENNReal.ofReal (u n)) atTop) :
    ∀ᶠ n in atTop, w - ε < u n := by
  rcases le_or_gt w 0 with hw | hw
  · exact Eventually.of_forall fun n => by linarith [hu n]
  · have h1 : ENNReal.ofReal (w - ε) < liminf (fun n => ENNReal.ofReal (u n)) atTop :=
      ((ENNReal.ofReal_lt_ofReal_iff hw).mpr (by linarith)).trans_le h
    filter_upwards [eventually_lt_of_lt_liminf h1] with n hn
    exact lt_of_not_ge fun h2 => hn.not_ge (ENNReal.ofReal_le_ofReal h2)

/-- Two lower limits and an upper bound for the sum give a limit. -/
theorem tendsto_of_two_liminf {u v b : ℕ → ℝ} {u' v' : ℝ} (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (h1 : ENNReal.ofReal u' ≤ liminf (fun n => ENNReal.ofReal (u n)) atTop)
    (h2 : ENNReal.ofReal v' ≤ liminf (fun n => ENNReal.ofReal (v n)) atTop)
    (hb : ∀ n, u n + v n ≤ b n) (hl : Tendsto b atTop (𝓝 (u' + v'))) :
    Tendsto u atTop (𝓝 u') := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt hu (half_pos hε) h1, eventually_gt hv (half_pos hε) h2,
    hl.eventually_lt_const (show u' + v' < u' + v' + ε/2 by linarith)] with n a1 a2 a3
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hb n]

/-- Weak convergence and domination by a function whose integrals converge. -/
theorem weak_dominated {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [HasOuterApproxClosed E]
    [BorelSpace E] {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : Tendsto μ atTop (𝓝 ν)) {φ G : E → ℝ} (hφ : Continuous φ) (hG : Continuous G)
    (h0 : ∀ x, 0 ≤ φ x) (hle : ∀ x, φ x ≤ G x) (hi : ∀ n, Integrable G (μ n : Measure E))
    (hiν : Integrable G (ν : Measure E)) {b : ℕ → ℝ} (hb : ∀ n, ∫ x, G x ∂(μ n : Measure E) ≤ b n)
    (hbl : Tendsto b atTop (𝓝 (∫ x, G x ∂(ν : Measure E)))) :
    Tendsto (fun n => ∫ x, φ x ∂(μ n : Measure E)) atTop (𝓝 (∫ x, φ x ∂(ν : Measure E))) := by
  have hφi {ρ : Measure E} (hρ : Integrable G ρ) : Integrable φ ρ :=
    hρ.mono' hφ.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  have h1 : ∀ x, 0 ≤ G x - φ x := fun x => sub_nonneg.mpr (hle x)
  have low {ψ : E → ℝ} (hc : Continuous ψ) (hψ : ∀ x, 0 ≤ ψ x)
      (hj : ∀ n, Integrable ψ (μ n : Measure E)) (hjν : Integrable ψ (ν : Measure E)) :
      ENNReal.ofReal (∫ x, ψ x ∂(ν : Measure E)) ≤
        liminf (fun n => ENNReal.ofReal (∫ x, ψ x ∂(μ n : Measure E))) atTop := by
    simp_rw [fun n => ofReal_integral_eq_lintegral_ofReal (hj n) (ae_of_all _ hψ)]
    rw [ofReal_integral_eq_lintegral_ofReal hjν (ae_of_all _ hψ)]
    exact lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hc hψ
      fun U hU => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hU
  refine tendsto_of_two_liminf (v := fun n => ∫ x, (G x - φ x) ∂(μ n : Measure E))
    (v' := ∫ x, (G x - φ x) ∂(ν : Measure E)) (b := b) (fun n => integral_nonneg h0)
    (fun n => integral_nonneg h1) (low hφ h0 (fun n => hφi (hi n)) (hφi hiν))
    (low (hG.sub hφ) h1 (fun n => (hi n).sub (hφi (hi n))) (hiν.sub (hφi hiν))) (fun n => ?_) ?_
  · rw [integral_sub (hi n) (hφi (hi n)), add_sub_cancel]; exact hb n
  · rw [integral_sub hiν (hφi hiν), add_sub_cancel]; exact hbl

/-- Pratt's lemma. -/
theorem pratt {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ G : ℕ → α → ℝ} {φ' G' : α → ℝ}
    (hφ : ∀ n, AEStronglyMeasurable (φ n) μ) (hG : ∀ n, Integrable (G n) μ) (hG' : Integrable G' μ)
    (h0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ φ n x) (hle : ∀ n, ∀ᵐ x ∂μ, φ n x ≤ G n x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => φ n x) atTop (𝓝 (φ' x)))
    (hl' : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (G' x)))
    (hI : Tendsto (fun n => ∫ x, G n x ∂μ) atTop (𝓝 (∫ x, G' x ∂μ))) :
    Tendsto (fun n => ∫ x, φ n x ∂μ) atTop (𝓝 (∫ x, φ' x ∂μ)) := by
  have hφi (n : ℕ) : Integrable (φ n) μ := (hG n).mono' (hφ n) (by
    filter_upwards [h0 n, hle n] with x a b
    rwa [Real.norm_of_nonneg a])
  have h0' : ∀ᵐ x ∂μ, 0 ≤ φ' x := by
    filter_upwards [ae_all_iff.mpr h0, hl] with x a b using ge_of_tendsto' b a
  have hle' : ∀ᵐ x ∂μ, φ' x ≤ G' x := by
    filter_upwards [ae_all_iff.mpr hle, hl, hl'] with x a b c using le_of_tendsto_of_tendsto' b c a
  have hφ'i : Integrable φ' μ := hG'.mono' (aestronglyMeasurable_of_tendsto_ae _ hφ hl) (by
    filter_upwards [h0', hle'] with x a b
    rwa [Real.norm_of_nonneg a])
  have low {ψ : ℕ → α → ℝ} {ψ' : α → ℝ} (hi : ∀ n, Integrable (ψ n) μ) (hi' : Integrable ψ' μ)
      (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ ψ n x) (hn' : ∀ᵐ x ∂μ, 0 ≤ ψ' x)
      (ht : ∀ᵐ x ∂μ, Tendsto (fun n => ψ n x) atTop (𝓝 (ψ' x))) :
      ENNReal.ofReal (∫ x, ψ' x ∂μ) ≤
        liminf (fun n => ENNReal.ofReal (∫ x, ψ n x ∂μ)) atTop := by
    simp_rw [fun n => ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    rw [ofReal_integral_eq_lintegral_ofReal hi' hn']
    refine le_of_eq_of_le (lintegral_congr_ae ?_)
      (lintegral_liminf_le' fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    filter_upwards [ht] with x hx
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
  refine tendsto_of_two_liminf (v := fun n => ∫ x, (G n x - φ n x) ∂μ)
    (v' := ∫ x, (G' x - φ' x) ∂μ) (b := fun n => ∫ x, G n x ∂μ)
    (fun n => integral_nonneg_of_ae (h0 n))
    (fun n => integral_nonneg_of_ae ((hle n).mono fun x hx => sub_nonneg.mpr hx))
    (low hφi hφ'i h0 h0' hl)
    (low (fun n => (hG n).sub (hφi n)) (hG'.sub hφ'i)
      (fun n => (hle n).mono fun x hx => sub_nonneg.mpr hx)
      (hle'.mono fun x hx => sub_nonneg.mpr hx) ?_) (fun n => ?_) ?_
  · filter_upwards [hl, hl'] with x a b using b.sub a
  · rw [integral_sub (hG n) (hφi n), add_sub_cancel]
  · rw [integral_sub hG' hφ'i, add_sub_cancel]; exact hI

end OracleCount.SharpRisk
