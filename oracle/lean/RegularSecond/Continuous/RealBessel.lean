module
public import RegularSecond.Continuous.RealBesselOrth

/-! # Bessel inequality for separated real frequencies

Freeze the fractional parts of the frequencies as phase offsets depending
on a parameter t. At fixed t the integer parts are distinct. The phase
derivative has coefficients bounded by 2π times the original coefficients.
Integration in t then controls the diagonal t = x. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol unitVol_int cont_memLp)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
variable {ι : Type*} {ψ : ℝ → ℝ} {S : Finset ι} {μ : ι → ℝ}

private theorem trace_bound (F G : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hd : ∀ x t, HasDerivAt (F x) (G x t) t) {A B : ℝ}
    (h0 : (∫ x, F x 0 ^ 2 ∂unitVol) ≤ A)
    (h1 : ∀ t, (∫ x, G x t ^ 2 ∂unitVol) ≤ B) :
    (∫ x, F x x ^ 2 ∂unitVol) ≤ 2 * A + 2 * B := by
  have hp : Integrable (Function.uncurry fun x t => G x t ^ 2) (unitVol.prod unitVol) := by
    rw [unitVol, Measure.prod_restrict]
    exact ((hG.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hh (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : F x x ^ 2 ≤ 2 * (F x 0 ^ 2) +
      2 * (∫ t, G x t ^ 2 ∂unitVol) := by
    have hc : Continuous (G x) := hG.comp (f := fun t : ℝ => (x,t)) (by fun_prop)
    have he : ∫ t in Ioc 0 x, G x t = F x x - F x 0 := by
      rw [← intervalIntegral.integral_of_le hx.1.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd x t) (hc.intervalIntegrable _ _)
    have hs : Ioc 0 x ⊆ Ioc 0 (1:ℝ) := Ioc_subset_Ioc_right hx.2
    have h2 := LineSpline.sq_setInt_le measure_Ioc_lt_top.ne
      ((cont_memLp hc).mono_measure (Measure.restrict_mono hs le_rfl))
    rw [he, Real.volume_real_Ioc_of_le hx.1.le, sub_zero] at h2
    have h3 : (F x x - F x 0) ^ 2 ≤ ∫ t, G x t ^ 2 ∂unitVol :=
      h2.trans ((mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hx.2).trans
        (setIntegral_mono_set (cont_memLp hc).integrable_sq (.of_forall fun _ => sq_nonneg _)
          (.of_forall fun _ ht => hs ht)))
    nlinarith [sq_nonneg (F x x - 2 * F x 0)]
  have hf : Continuous (fun x => F x x) := hF.comp (f := fun x : ℝ => (x,x)) (by fun_prop)
  have hf0 : Continuous (fun x => F x 0) := hF.comp (f := fun x : ℝ => (x,0)) (by fun_prop)
  have hi := (cont_memLp hf0).integrable_sq.const_mul 2
  have hj : Integrable (fun x => 2 * ∫ t, G x t ^ 2 ∂unitVol) unitVol := hp.integral_prod_left.const_mul 2
  have hb : (∫ x, ∫ t, G x t ^ 2 ∂unitVol ∂unitVol) ≤ B := by
    rw [integral_integral_swap hp]
    refine (integral_mono hp.integral_prod_right (integrable_const B) h1).trans_eq ?_
    simp [unitVol]
  refine (integral_mono_ae (cont_memLp hf).integrable_sq (hi.add hj)
    (LineSpline.unit_ae.mono hh)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj, integral_const_mul, integral_const_mul]
  gcongr

theorem cos_energy (hμ : ∀ i ∈ S, 1 ≤ μ i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |μ i - μ j|)
    (a b : ι → ℝ) {k : ℕ} (hk : 0 < k) :
    (∫ x, (∑ i ∈ S, a i * cos (2 * π * k * (μ i * x - b i))) ^ 2 ∂unitVol) ≤
      144 * ∑ i ∈ S, a i ^ 2 := by
  let m := fun i => ⌊(k:ℝ) * μ i⌋
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm (i : ι) (hi : i ∈ S) : 0 < m i := by
    have h : (1:ℝ) ≤ (k:ℝ) * μ i := one_le_mul_of_one_le_of_one_le hk1 (hμ i hi)
    exact Int.floor_pos.mpr h
  have inj : Set.InjOn m S := by
    intro i hi j hj he
    have h0 : (m j:ℝ) = (m i:ℝ) := by rw [he]
    by_contra h
    have h1 := one_le_mul_of_one_le_of_one_le hk1 (hsep i hi j hj h)
    rw [← abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k), ← abs_mul, mul_sub] at h1
    have h2 : (m i:ℝ) ≤ k * μ i := Int.floor_le _
    have h3 : (m j:ℝ) ≤ k * μ j := Int.floor_le _
    have h4 : (k:ℝ) * μ i < m i + 1 := Int.lt_floor_add_one _
    have h5 : (k:ℝ) * μ j < m j + 1 := Int.lt_floor_add_one _
    refine (not_lt.mpr h1) (abs_lt.mpr ?_)
    constructor <;> linarith
  let r := fun i => 2 * π * ((k:ℝ) * μ i - m i)
  let d := fun i t => -(2 * π * k * b i) + r i * t
  let F := fun x t : ℝ => ∑ i ∈ S, a i * cos (m i * (2 * π) * x + d i t)
  let G := fun x t : ℝ => ∑ i ∈ S, (a i * r i) * cos (m i * (2 * π) * x + (d i t + π/2))
  have hd (x t : ℝ) : HasDerivAt (F x) (G x t) t := by
    unfold F G
    refine HasDerivAt.fun_sum fun i _ => ?_
    have he : HasDerivAt (d i) (r i) t := by
      unfold d
      simpa using (((hasDerivAt_id' t).const_mul (r i)).const_add (-(2 * π * k * b i)))
    refine (((he.const_add (m i * (2 * π) * x)).cos).const_mul (a i)).congr_deriv ?_
    rw [← add_assoc _ (d i t) (π/2), cos_add_pi_div_two]
    ring
  have hb (i : ι) : r i ^ 2 ≤ 64 := by
    have h1 : 0 ≤ (k:ℝ) * μ i - m i := sub_nonneg.mpr (Int.floor_le _)
    have h2 : (k:ℝ) * μ i - m i ≤ 1 := by
      have h : (k:ℝ) * μ i < m i + 1 := Int.lt_floor_add_one _
      linarith
    have h3 : r i ≤ 8 := (mul_le_of_le_one_right (by positivity : 0 ≤ 2 * π) h2).trans
      (by linarith [pi_lt_four])
    have h4 : 0 ≤ r i := by unfold r; positivity
    nlinarith
  have h0 : (∫ x, F x 0 ^ 2 ∂unitVol) ≤ ∑ i ∈ S, a i ^ 2 :=
    integer_energy m hm inj a (fun i => d i 0)
  have h1 (t : ℝ) : (∫ x, G x t ^ 2 ∂unitVol) ≤ 64 * ∑ i ∈ S, a i ^ 2 := by
    refine (integer_energy m hm inj (fun i => a i * r i) (fun i => d i t + π/2)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
  have he (x : ℝ) : ∑ i ∈ S, a i * cos (2 * π * k * (μ i * x - b i)) = F x x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold d r
    congr 2
    ring
  simp_rw [he]
  have hF : Continuous (Function.uncurry F) := by unfold Function.uncurry F d; fun_prop
  have hG : Continuous (Function.uncurry G) := by unfold Function.uncurry G d; fun_prop
  refine (trace_bound F G hF hG hd h0 h1).trans ?_
  have hQ : 0 ≤ ∑ i ∈ S, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

end OracleCount.RegularSecond.Continuous
