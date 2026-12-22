module

public import KernelPilot.Bias

/-! # Densities with a square integrable second derivative

They satisfy the modulus condition with a = 1 and A = ‖f''‖₂. This covers H²(ℝ) and shows that the
class is not empty of interesting densities. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount

variable {f f' f'' : ℝ → ℝ}

theorem ModulusClass.of_second (hm : Measurable f') (hs : MemLp f' 2 volume)
    (h1 : ∀ x y, f y - f x = ∫ t in x..y, f' t) (h2 : ∀ x y, f' y - f' x = ∫ t in x..y, f'' t)
    (hm' : Measurable f'') (hs' : MemLp f'' 2 volume) :
    ModulusClass f f' (√(∫ x, f'' x ^ 2)) 1 := by
  refine ⟨hm, hs, h1, fun h => ?_⟩
  set J := ∫ x, f'' x ^ 2 with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hJe : ∫⁻ x, ‖f'' x‖ₑ ^ 2 = ENNReal.ofReal J := by
    simp_rw [enorm_sq]
    exact (ofReal_integral_eq_lintegral_ofReal hs'.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hmeas : Measurable fun p : ℝ × ℝ => ‖f'' (p.1 + p.2)‖ₑ ^ 2 :=
    (hm'.comp (measurable_fst.add measurable_snd)).eNorm.pow_const 2
  have hpt (x : ℝ) : ‖f' (x + h) - f' x‖ₑ ^ 2 ≤
      ENNReal.ofReal |h| * ∫⁻ t in uIoc 0 h, ‖f'' (x + t)‖ₑ ^ 2 := by
    have e1 := intervalIntegral.integral_comp_add_left (a := 0) (b := h) f'' x
    rw [add_zero, ← h2] at e1
    have e2 : ‖f' (x + h) - f' x‖ₑ = ‖∫ t in uIoc 0 h, f'' (x + t)‖ₑ := by
      rw [← e1, ← ofReal_norm, ← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    have hx : Measurable fun t => f'' (x + t) := hm'.comp (measurable_const.add measurable_id)
    have e3 := lintegral_sq_le (volume.restrict (uIoc 0 h)) hx.eNorm.aemeasurable
    rw [Measure.restrict_apply_univ, Real.volume_uIoc, sub_zero] at e3
    rw [e2]
    refine le_trans ?_ e3
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  have hle : ∫⁻ x, ‖f' (x + h) - f' x‖ₑ ^ 2 ≤ ENNReal.ofReal (|h| * (|h| * J)) := by
    calc _ ≤ ∫⁻ x, ENNReal.ofReal |h| * ∫⁻ t in uIoc 0 h, ‖f'' (x + t)‖ₑ ^ 2 := lintegral_mono hpt
      _ = ENNReal.ofReal |h| * ∫⁻ t in uIoc 0 h, ∫⁻ x, ‖f'' (x + t)‖ₑ ^ 2 := by
          rw [lintegral_const_mul _ hmeas.lintegral_prod_right',
            lintegral_lintegral_swap hmeas.aemeasurable]
      _ = ENNReal.ofReal |h| * ∫⁻ _t in uIoc 0 h, ENNReal.ofReal J := by
          congr 1
          refine lintegral_congr fun t => ?_
          rw [lintegral_add_right_eq_self (fun x => ‖f'' x‖ₑ ^ 2) t, hJe]
      _ = _ := by
          rw [setLIntegral_const, Real.volume_uIoc, sub_zero, ENNReal.ofReal_mul (abs_nonneg h),
            ENNReal.ofReal_mul (abs_nonneg h), mul_comm (ENNReal.ofReal J)]
  have hd : MemLp (fun x => f' (x + h) - f' x) 2 volume :=
    (hs.comp_measurePreserving (measurePreserving_add_right volume h)).sub hs
  simp_rw [enorm_sq] at hle
  rw [← ofReal_integral_eq_lintegral_ofReal hd.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  refine hle.trans_eq ?_
  rw [Real.rpow_one, mul_pow, Real.sq_sqrt hJ0]; ring

end OracleCount
