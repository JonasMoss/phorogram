import ClassRisk.Basic
import TameRisk.Shape.Power

/-! # Poles are in the class

`pole_class`: for 0 < β < 1/2, 0 < α < 1 and 1/p = α + β, the density (1-β) x^(-β) is in the class for some L. So the
number b = 1/p - α of the class is the exponent β of the pole. -/

open Set MeasureTheory Function Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.ClassRisk
open TameRisk.Shape

variable {α β p h x : ℝ}

/-- The fall of x^(-β) over a step h. -/
theorem fall_le (h0 : 0 ≤ β) (h1 : β ≤ 1) (hx : 0 < x) (hh : 0 < h) :
    x^(-β) - (x+h)^(-β) ≤ β*h*x^(-(β+1)) := by
  have ht : 0 < h/x := by positivity
  have e1 : (x+h)^(-β) = x^(-β) * (1+h/x)^(-β) := by
    rw [← Real.mul_rpow hx.le (by positivity)]; congr 1; field_simp
  have e2 : x^(-(β+1)) = x^(-β) / x := by rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub_one hx.ne']
  have e3 : 1 - β*(h/x) ≤ (1+h/x)^(-β) := by
    have := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ h/x) h0 h1
    have h2 : 0 < (1+h/x)^β := by positivity
    have h3 : 0 ≤ β*(h/x) := by positivity
    rw [Real.rpow_neg (by positivity), ← one_div, le_div_iff₀ h2]
    rcases le_total 0 (1 - β*(h/x)) with h4 | h4 <;> nlinarith
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left e3 (Real.rpow_nonneg hx.le (-β))
  calc _ = x^(-β) - x^(-β) * (1+h/x)^(-β) := rfl
    _ ≤ x^(-β) * (β*(h/x)) := by linarith
    _ = _ := by ring

theorem step_eq (h0 : 0 < β) (h1 : β < 1/2) (hh : 0 < h) (hx : x ∈ Ioc 0 (1-h)) :
    |pow β (x+h) - pow β x| = (1-β) * (x^(-β) - (x+h)^(-β)) := by
  have h2 : (x+h)^(-β) ≤ x^(-β) := Real.rpow_le_rpow_of_nonpos hx.1 (by linarith) (by linarith)
  rw [pow_eq ⟨by linarith [hx.1], by linarith [hx.2]⟩, pow_eq ⟨hx.1, by linarith [hx.2]⟩, abs_sub_comm, ← mul_sub,
    abs_of_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr h2))]

theorem step_near (h0 : 0 < β) (h1 : β < 1/2) (hp : 0 < p) (hh : 0 < h) (hx : x ∈ Ioc 0 (1-h)) :
    |pow β (x+h) - pow β x|^p ≤ (1-β)^p * x^(-β*p) := by
  have hx0 := hx.1
  have h2 : (x+h)^(-β) ≤ x^(-β) := Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
  have h3 : 0 ≤ (x+h)^(-β) := by positivity
  have h4 : 0 ≤ 1 - β := by linarith
  rw [step_eq h0 h1 hh hx, Real.mul_rpow h4 (sub_nonneg.mpr h2), Real.rpow_mul hx0.le]
  gcongr
  linarith

theorem step_far (h0 : 0 < β) (h1 : β < 1/2) (hp : 0 < p) (hh : 0 < h) (hx : x ∈ Ioc 0 (1-h)) :
    |pow β (x+h) - pow β x|^p ≤ (1-β)^p * (β*h)^p * x^(-(β+1)*p) := by
  have hx0 := hx.1
  have h2 : (x+h)^(-β) ≤ x^(-β) := Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
  have h4 : 0 ≤ 1 - β := by linarith
  rw [step_eq h0 h1 hh hx, Real.mul_rpow h4 (sub_nonneg.mpr h2), Real.rpow_mul hx0.le, mul_assoc,
    ← Real.mul_rpow (x := β*h) (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr h2) (fall_le h0.le (by linarith) hx0 hh) hp.le)
    (by positivity)

/-- **The pole is in the class.** -/
theorem pole_class (h0 : 0 < β) (h1 : β < 1/2) (hα : 0 < α) (hα1 : α < 1) :
    ∃ L : ℝ, 0 < L ∧ InClass α (1/(α+β)) L (pow β) := by
  set p := 1/(α+β) with hpd
  have hp : 0 < p := by positivity
  have hs : (α+β)*p = 1 := by rw [hpd]; field_simp
  have a1 : 0 < -β*p + 1 := by nlinarith
  have a2 : -(β+1)*p < -1 := by nlinarith
  set K := 1/(-β*p+1) + β^p/(-(-(β+1)*p+1)) with hK
  have hK0 : 0 < K := by
    have : 0 < -(-(β+1)*p+1) := by linarith
    positivity
  have h4 : 0 < 1 - β := by linarith
  have hd := pow_dens h1
  refine ⟨(1-β)*K^(1/p), by positivity, hd.meas, fun x _ => hd.nonneg x, hd.mass, ?_, fun h hh => ?_⟩
  · rw [← restrict_Ioc_eq_restrict_Icc]; exact hd.two
  have hh0 := hh.1
  have i1 : IntegrableOn (fun x : ℝ => (1-β)^p * x^(-β*p)) (Ioc 0 h) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh0.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  have i2 : IntegrableOn (fun x : ℝ => (1-β)^p * (β*h)^p * x^(-(β+1)*p)) (Ioi h) :=
    (integrableOn_Ioi_rpow_of_lt a2 hh0).const_mul _
  have e1 : ∫⁻ x in Ioc 0 h, ENNReal.ofReal ((1-β)^p * x^(-β*p)) =
      ENNReal.ofReal ((1-β)^p * (h^(-β*p+1)/(-β*p+1))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal i1 ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => by
      have := hx.1; positivity), integral_const_mul, ← intervalIntegral.integral_of_le hh0.le,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow a1.ne', sub_zero]
  have e2 : ∫⁻ x in Ioi h, ENNReal.ofReal ((1-β)^p * (β*h)^p * x^(-(β+1)*p)) =
      ENNReal.ofReal ((1-β)^p * (β*h)^p * (-h^(-(β+1)*p+1)/(-(β+1)*p+1))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal i2 ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => by
      have : 0 < x := hh0.trans hx
      positivity), integral_const_mul, integral_Ioi_rpow_of_lt a2 hh0]
  have hsub : Ioc 0 (1-h) ⊆ (Ioc 0 h ∩ Ioc 0 (1-h)) ∪ (Ioi h ∩ Ioc 0 (1-h)) := fun x hx =>
    (le_or_gt x h).imp (fun h2 => ⟨⟨hx.1, h2⟩, hx⟩) fun h2 => ⟨h2, hx⟩
  rw [← restrict_Ioc_eq_restrict_Icc]
  calc _ ≤ (∫⁻ x in Ioc 0 h ∩ Ioc 0 (1-h), ENNReal.ofReal (|pow β (x+h) - pow β x|^p)) +
        ∫⁻ x in Ioi h ∩ Ioc 0 (1-h), ENNReal.ofReal (|pow β (x+h) - pow β x|^p) :=
        (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ (∫⁻ x in Ioc 0 h, ENNReal.ofReal ((1-β)^p * x^(-β*p))) +
        ∫⁻ x in Ioi h, ENNReal.ofReal ((1-β)^p * (β*h)^p * x^(-(β+1)*p)) := by
        refine add_le_add ((setLIntegral_mono' (measurableSet_Ioc.inter measurableSet_Ioc) fun x hx =>
          ENNReal.ofReal_le_ofReal (step_near h0 h1 hp hh0 hx.2)).trans (lintegral_mono_set inter_subset_left))
          ((setLIntegral_mono' (measurableSet_Ioi.inter measurableSet_Ioc) fun x hx =>
          ENNReal.ofReal_le_ofReal (step_far h0 h1 hp hh0 hx.2)).trans (lintegral_mono_set inter_subset_left))
    _ = ENNReal.ofReal (((1-β)*K^(1/p)*h^α)^p) := by
        have a3 : 0 < -(-(β+1)*p+1) := by linarith
        have e3 : -h^(-(β+1)*p+1)/(-(β+1)*p+1) = h^(-(β+1)*p+1)/(-(-(β+1)*p+1)) := by rw [div_neg, neg_div]
        rw [e1, e2, e3, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have e4 : h^p * h^(-(β+1)*p+1) = h^(α*p) := by rw [← Real.rpow_add hh0]; congr 1; linarith
        have e5 : ((1-β)*K^(1/p)*h^α)^p = (1-β)^p * K * h^(α*p) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow h4.le (by positivity),
            ← Real.rpow_mul hK0.le, one_div_mul_cancel hp.ne', Real.rpow_one, ← Real.rpow_mul hh0.le]
        rw [e5, Real.mul_rpow h0.le hh0.le, hK, mul_add, add_mul]
        congr 1
        · rw [show -β*p+1 = α*p by linarith]; ring
        · rw [← e4]; ring

end OracleCount.ClassRisk
