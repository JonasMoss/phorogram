import FloorTame.Peak
import PrunedTree.PlaceCut

/-! # What f² holds above a height

Suppose that each x with f(x) > H is within δ of one of finitely many points p with f(x)² ≤ a |x-p|^q, where q > -1.
Then the integral of f² over these x is at most a multiple of a δ^(q+1). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.PrunedTree.FloorTame
open TameRisk (L2Dens)
open Good

variable {f : ℝ → ℝ} {H a δ q : ℝ}

theorem above_le (h : L2Dens f) (E : Finset ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hq : -1 < q)
    (hx : ∀ x ∈ Ioo (0:ℝ) 1, x ∉ E → H < f x → ∃ p ∈ E, |x-p| ≤ δ ∧ f x ^ 2 ≤ a*|x-p|^q) :
    ∫ x in Ioc 0 1 ∩ {x | H < f x}, f x ^ 2 ≤ E.card * (a*(2*(δ^(q+1)/(q+1)))) := by
  have hm : MeasurableSet {x | H < f x} := measurableSet_lt measurable_const h.meas
  set v : ℝ → ℝ → ℝ := fun p => (Icc (p-δ) (p+δ)).indicator fun x => a*|x-p|^q with hv
  have hv0 (p x) : 0 ≤ v p x := indicator_nonneg (fun _ _ => by positivity) _
  have hpd (p : ℝ) : p-δ ≤ p+δ := by linarith
  have hi (p) : Integrable (v p) := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    exact (integrableOn_Icc_iff_integrableOn_Ioc' (by simp)).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (hpd p)).mp (abs_shift hq p _ _)).const_mul a)
  have he (p) : ∫ x, v p x = a*(2*(δ^(q+1)/(q+1))) := by
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hpd p),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun z : ℝ => |z|^q) p,
      ← abs_integral hq hδ]
    simp
  have hs : Integrable (fun x => ∑ p ∈ E, v p x) := integrable_finsetSum _ fun p _ => hi p
  rw [← setIntegral_indicator hm]
  calc _ ≤ ∫ x in Ioc (0:ℝ) 1, ∑ p ∈ E, v p x := by
        refine setIntegral_mono_on_ae (h.int_two.indicator hm) hs.integrableOn measurableSet_Ioc ?_
        have h1 : ∀ᵐ x : ℝ, x ∉ (insert 1 E : Finset ℝ) :=
          measure_eq_zero_iff_ae_notMem.mp ((Finset.finite_toSet _).measure_zero _)
        filter_upwards [h1] with x hx1 hx01
        rw [Finset.mem_insert, not_or] at hx1
        by_cases hH : x ∈ {x | H < f x}
        · rw [indicator_of_mem hH]
          obtain ⟨p, hp, h2, h3⟩ := hx x ⟨hx01.1, lt_of_le_of_ne hx01.2 hx1.1⟩ hx1.2 hH
          have h4 := abs_le.mp h2
          have h5 : v p x = a*|x-p|^q := indicator_of_mem (show x ∈ Icc (p-δ) (p+δ) from ⟨by linarith, by linarith⟩) _
          exact (h3.trans_eq h5.symm).trans (Finset.single_le_sum (f := fun p => v p x) (fun p _ => hv0 p x) hp)
        · rw [indicator_of_notMem hH]; exact Finset.sum_nonneg fun p _ => hv0 p x
    _ ≤ ∫ x, ∑ p ∈ E, v p x := setIntegral_le_integral hs (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun p _ => hv0 p x)
    _ = _ := by rw [integral_finsetSum _ fun p _ => hi p]; simp [he]

end OracleCount.PrunedTree.FloorTame
