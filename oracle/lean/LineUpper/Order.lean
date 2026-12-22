module

public import LineUpper.Moment
public import LineUpper.LowerLine
public import LineUpper.TwoSided
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.PSeries

/-! Order n^{2/3} on the line. The lower bound holds for every density in H¹(ℝ). The upper bound
needs a moment and a bound for f'/f in the tails; the normal and the Cauchy density satisfy both.
The densities 1/(s (log s)^p) with p > 3/2 have no moments and are treated by their shells. -/

open MeasureTheory Set Filter
open scoped Classical Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
variable {f : ℝ → ℝ} {a δ L R p : ℝ}

/-- **Lower bound for every density in H¹(ℝ).** With probability tending to one the least count is
at least c n^{2/3}. -/
theorem LineH1.lower (h : LineH1 f) : ∃ c > 0, Tendsto (fun n : ℕ => sampleLaw n (tailLaw f)
    {X | (leastCount f X:ℝ) < c*(n:ℝ)^(2/3:ℝ)}) atTop (𝓝 0) :=
  line_lower h.density h.ac h.deriv_sq

/-- The lower bound in mean. -/
theorem LineH1.lower_mean (h : LineH1 f) : ∃ c > 0, ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (c*(n:ℝ)^(2/3:ℝ)) ≤ ∫⁻ X, (leastCount f X:ℝ≥0∞) ∂sampleLaw n (tailLaw f) := by
  have := h.density.prob
  obtain ⟨c, hc, hl⟩ := h.lower
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [mean_ge_of_prob (fun n => sampleLaw n (tailLaw f)) hl] with n hn
  rwa [div_mul_eq_mul_div]

/-- **Exact order n^{2/3} on the line** for densities in H¹(ℝ) with regular tails and a moment. -/
theorem LineH1.order (h : LineH1 f) (ht : MomentTail f a δ L R) :
    ExactOrder f fun n => (n:ℝ)^(2/3:ℝ) := by
  obtain ⟨C, hC, hu⟩ := ht.upper h.density h.ac fun _ _ => h.deriv_sq.intervalIntegrable
  exact exactOrder_of h.density h.lower ⟨C, hC, Eventually.of_forall hu⟩

/-- **Exact order n^{2/3}** for densities in H¹(ℝ) that vanish outside a bounded interval. -/
theorem LineH1.order_bounded (h : LineH1 f) (hR : ∀ x, R ≤ |x| → f x = 0) :
    ExactOrder f fun n => (n:ℝ)^(2/3:ℝ) := by
  let A := max R 1
  have hA : 0 < A := one_pos.trans_le (le_max_right _ _)
  obtain ⟨C, hC, hu⟩ := local_upper h.density (show -A < A by linarith) (h.ac _ _)
    h.deriv_sq.intervalIntegrable
  refine exactOrder_of h.density h.lower ⟨C, hC, Eventually.of_forall fun n => ?_⟩
  have h1 := (hu n).union (CountBound.tally h.density n (measurableSet_Ico (a := -A) (b := A)).compl)
  rw [union_compl_self] at h1
  refine h1.mono subset_rfl (le_of_eq ?_)
  have h2 : (∫ x in (Ico (-A) A)ᶜ, f x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hR x ((le_max_left R 1).trans ?_)
    by_contra! h3
    obtain ⟨h4, h5⟩ := abs_lt.mp h3
    exact hx ⟨h4.le, h5⟩
  rw [h2]; ring

/-- A continuously differentiable function is absolutely continuous on bounded intervals. -/
theorem lineH1_of_contDiff (hf : SquareDensity f) (hd : ContDiff ℝ 1 f)
    (hsq : Integrable fun x => deriv f x ^ 2) : LineH1 f :=
  ⟨hf, fun _ _ => hd.contDiffOn.absolutelyContinuousOnInterval, hsq⟩

/-- **The standard normal density.** -/
theorem normal_order : ExactOrder (ProbabilityTheory.gaussianPDFReal 0 1) fun n => (n:ℝ)^(2/3:ℝ) := by
  set f := ProbabilityTheory.gaussianPDFReal 0 1
  set k := (√(2*Real.pi))⁻¹
  have hk : 0 < k := by positivity
  have hk1 : k ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ?_); linarith [Real.two_le_pi]
  have hf (x : ℝ) : f x = k*Real.exp (-(1/2)*x^2) := by
    simp only [f, k, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    congr 2; ring
  have hfe : f = fun x => k*Real.exp (-(1/2)*x^2) := funext hf
  have hpos (x) : 0 < f x := by rw [hf]; positivity
  have hle (x) : f x ≤ 1 := by
    rw [hf]
    have : Real.exp (-(1/2)*x^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    exact (mul_le_of_le_one_right hk.le this).trans hk1
  have hcd : ContDiff ℝ 1 f := by rw [hfe]; fun_prop
  have hder (x) : deriv f x = -x*f x := by
    have h1 : HasDerivAt (fun x : ℝ => -(1/2)*x^2) (-x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-(1/2):ℝ)
      refine this.congr_deriv ?_; push_cast; ring
    have h2 := (h1.exp).const_mul k
    rw [hfe, h2.deriv]; ring
  have hi : Integrable f := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hm : Integrable fun x => x^2*f x := by
    have h1 := (integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := 2) (by norm_num)).const_mul k
    refine h1.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hf, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
  have hsqf : Integrable fun x => f x ^ 2 := by
    refine hi.mono' (hcd.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hpos x, hle x]
  have hden : SquareDensity f := ⟨fun x => (hpos x).le, hi,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero, hsqf⟩
  have hdsq : Integrable fun x => deriv f x ^ 2 := by
    refine hm.mono' ((hcd.continuous_deriv le_rfl).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hder]
    have h1 : f x ^ 2 ≤ f x := by nlinarith [hpos x, hle x]
    calc (-x*f x)^2 = x^2*f x ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine (lineH1_of_contDiff hden hcd hdsq).order (a := 2) (δ := 2) (L := 1) (R := 0)
    ⟨by norm_num, by norm_num, by norm_num, ?_, fun x _ => hpos x,
      fun x _ => (hcd.differentiable one_ne_zero) x, fun x _ => ?_⟩
  · refine hm.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  · rw [hder, abs_mul, abs_neg, abs_of_pos (hpos x), show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, one_mul]

/-- **The Cauchy density**, which has no first moment. -/
theorem cauchy_order : ExactOrder (fun x => (1+x^2)⁻¹/Real.pi) fun n => (n:ℝ)^(2/3:ℝ) := by
  set f : ℝ → ℝ := fun x => (1+x^2)⁻¹/Real.pi
  have hπ := Real.pi_pos
  have h1 (x : ℝ) : 0 < 1+x^2 := by positivity
  have hpos (x) : 0 < f x := div_pos (inv_pos.mpr (h1 x)) hπ
  have hle (x) : f x ≤ 1 := by
    have h2 : (1+x^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    refine (div_le_one hπ).mpr (h2.trans (by linarith [Real.two_le_pi]))
  have hcd : ContDiff ℝ 1 f :=
    ((contDiff_const.add (contDiff_id.pow 2)).inv fun x => (h1 x).ne').div_const _
  have hder (x) : deriv f x = -(2*x/(1+x^2))*f x := by
    have h2 : HasDerivAt (fun x : ℝ => 1+x^2) (2*x) x := by
      have := (hasDerivAt_pow 2 x).const_add (1:ℝ)
      refine this.congr_deriv ?_; push_cast; ring
    have h3 := (h2.inv (h1 x).ne').div_const Real.pi
    have h4 : deriv f x = _ := h3.deriv
    rw [h4]
    have := (h1 x).ne'
    simp only [f]; field_simp
  have hab (x) : |deriv f x| ≤ f x := by
    rw [hder, abs_mul, abs_neg, abs_of_pos (hpos x)]
    refine mul_le_of_le_one_left (hpos x).le ?_
    rw [abs_div, abs_of_pos (h1 x), div_le_one (h1 x), abs_mul, abs_two]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hi : Integrable f := integrable_inv_one_add_sq.div_const _
  have hsqf : Integrable fun x => f x ^ 2 := by
    refine hi.mono' (hcd.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hpos x, hle x]
  have hden : SquareDensity f := ⟨fun x => (hpos x).le, hi, by
    simp only [f]; rw [integral_div, integral_univ_inv_one_add_sq, div_self hπ.ne'], hsqf⟩
  have hdsq : Integrable fun x => deriv f x ^ 2 := by
    refine hsqf.mono' ((hcd.continuous_deriv le_rfl).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hab x) 2
  refine (lineH1_of_contDiff hden hcd hdsq).order (a := 1) (δ := 3/4) (L := 1) (R := 0)
    ⟨by norm_num, by norm_num, by norm_num, ?_, fun x _ => hpos x,
      fun x _ => (hcd.differentiable one_ne_zero) x, fun x _ => ?_⟩
  · have h2 : Integrable fun x : ℝ => (1+‖x‖^2)^(-(5/4:ℝ)/2) :=
      integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
    refine h2.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((continuous_abs.rpow_const fun _ => .inr (by norm_num)).mul hcd.continuous).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hpos x).le), Real.norm_eq_abs, sq_abs]
      have h3 : |x|^(3/4:ℝ) ≤ (1+x^2)^(3/8:ℝ) := by
        calc |x|^(3/4:ℝ) = (|x|^2)^(3/8:ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; norm_num
          _ ≤ _ := Real.rpow_le_rpow (by positivity) (by rw [sq_abs]; linarith) (by norm_num)
      have h4 : f x ≤ (1+x^2)^(-1:ℝ) := by
        rw [Real.rpow_neg_one]
        exact div_le_self (inv_pos.mpr (h1 x)).le (by linarith [Real.two_le_pi])
      calc _ ≤ (1+x^2)^(3/8:ℝ)*(1+x^2)^(-1:ℝ) := mul_le_mul h3 h4 (hpos x).le (by positivity)
        _ = _ := by rw [← Real.rpow_add (h1 x)]; norm_num
  · rw [sub_self, Real.rpow_zero, one_mul, one_mul]; exact hab x

/-- **Order n^{2/3} for the density proportional to 1/(s (log s)^p), p > 3/2.** Together with
`power_order` this shows the change of order at p = 3/2. -/
theorem power_order_light (hp : 3/2 < p) : ExactOrder (powerDensity p) fun n => (n:ℝ)^(2/3:ℝ) := by
  have hp1 : 1 < p := by linarith
  have he {y : ℝ} (hy : Real.exp 1 ≤ y) : 0 < y := (Real.exp_pos 1).trans_le hy
  have he1 {y : ℝ} (hy : Real.exp 1 ≤ y) : 1 ≤ y := (Real.one_le_exp zero_le_one).trans hy
  have hd : ∀ y ≥ Real.exp 1, HasDerivAt (fun y : ℝ => y^(-p)) (-p*y^(-p-1)) y :=
    fun y hy => Real.hasDerivAt_rpow_const (Or.inl (he hy).ne')
  have hcn : ContinuousOn (fun y : ℝ => -p*y^(-p-1)) (Ici (Real.exp 1)) := fun y hy =>
    ((Real.continuousAt_rpow_const _ _ (Or.inl (he hy).ne')).const_mul _).continuousWithinAt
  have hb : ∀ y ≥ Real.exp 1, |-p*y^(-p-1)| ≤ p*y^(-p) := fun y hy => by
    have h1 : 0 < y^(-p-1) := Real.rpow_pos_of_pos (he hy) _
    rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < p), abs_of_pos h1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (he1 hy) (by linarith)) (by linarith)
  obtain ⟨D, hD, h⟩ := (powerGen hp1).upper hd hcn hb
  have hH := ((powerGen hp1).classicalH1 hd hcn hb).lineH1 (powerGen hp1).density
  rw [← powerDensity_eq] at hH
  refine exactOrder_of hH.density hH.lower ?_
  set b := 2*p/3
  have hb1 : 1 < b := by unfold b; linarith
  have hsum : Summable fun j : ℕ => ((j:ℝ)+1)^(-b) := by
    have h1 : Summable fun j : ℕ => ((j:ℝ))^(-b) := Real.summable_nat_rpow.2 (by linarith)
    have := (summable_nat_add_iff 1).mpr h1
    simpa using this
  set S := ∑' j : ℕ, ((j:ℝ)+1)^(-b)
  have hS : 0 ≤ S := tsum_nonneg fun j => by positivity
  refine ⟨D*(4+2^b*S+2^(p-1)/(p-1)), by have : 0 < p-1 := by linarith
                                        positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  set N := (n:ℝ)^(2/3:ℝ)
  have hN : 1 ≤ N := Real.one_le_rpow hn1 (by norm_num)
  set J := ⌈N⌉₊
  have hJ1 : N ≤ J := Nat.le_ceil _
  have hJ2 : (J:ℝ) ≤ 2*N := ceil_le_double hN
  rw [powerDensity_eq]
  refine (h n J).mono subset_rfl ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD.le
  have t1 : ∑ j ∈ Finset.range J, (1+(n*(Real.exp 1+j*Real.log 2)^(-p))^(2/3:ℝ)) ≤ 2*N + 2^b*S*N := by
    have h3 (j : ℕ) : 1+(n*(Real.exp 1+j*Real.log 2)^(-p))^(2/3:ℝ) ≤ 1 + N*2^b*((j:ℝ)+1)^(-b) := by
      have h4 := shell_level j
      have h5 : (0:ℝ) < j+1 := by positivity
      have h6 : 0 < Real.exp 1+j*Real.log 2 := by linarith
      rw [Real.mul_rpow hn0.le (by positivity), ← Real.rpow_mul h6.le,
        show -p*(2/3) = -b by unfold b; ring]
      have h7 : (Real.exp 1+j*Real.log 2)^(-b) ≤ 2^b*((j:ℝ)+1)^(-b) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)).trans_eq ?_
        rw [Real.div_rpow h5.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
      have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ N)
      rw [← mul_assoc] at h8
      linarith
    refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h4 : ∑ j ∈ Finset.range J, ((j:ℝ)+1)^(-b) ≤ S := hsum.sum_le_tsum _ fun j _ => by positivity
    have h5 : N*2^b*∑ j ∈ Finset.range J, ((j:ℝ)+1)^(-b) ≤ N*2^b*S := by gcongr
    linarith
  have t2 : n*((Real.exp 1+J*Real.log 2)^(1-p)/(p-1)) ≤ 2^(p-1)/(p-1)*N := by
    have h4 := shell_level J
    have hp2 : 0 < p-1 := by linarith
    have h5 : (Real.exp 1+J*Real.log 2)^(1-p) ≤ 2^(p-1)*N^(-(p-1)) := by
      rw [show 1-p = -(p-1) by ring]
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : N/2 ≤ _) (by linarith)).trans_eq ?_
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    have h6 : n*N^(-(p-1)) ≤ N := by
      unfold N; rw [← Real.rpow_mul hn0.le]
      nth_rw 1 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc _ ≤ n*(2^(p-1)*N^(-(p-1))/(p-1)) := by gcongr
      _ = 2^(p-1)/(p-1)*(n*N^(-(p-1))) := by ring
      _ ≤ _ := by gcongr
  have e : (4+2^b*S+2^(p-1)/(p-1))*N = 2*N+(2*N+2^b*S*N)+2^(p-1)/(p-1)*N := by ring
  rw [e]
  linarith

end OracleCount
