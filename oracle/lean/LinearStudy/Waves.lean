import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Population aliasing in the Waves benchmark. -/
open Real MeasureTheory Set
noncomputable section
namespace LinearStudy

private def primitive (a b w x : ℝ) :=
  (a+b*x)*sin (w*x)/w + b*cos (w*x)/w^2

theorem cosine_affine (a b w l r : ℝ) (hw : w ≠ 0) :
    (∫ x in l..r, (a+b*x)*cos (w*x)) = primitive a b w r - primitive a b w l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (by
    exact (by fun_prop : Continuous (fun x => (a+b*x)*cos (w*x))).intervalIntegrable l r)
  intro x _
  have hwx := (hasDerivAt_id' x).const_mul w
  have hax := ((hasDerivAt_id' x).const_mul b).const_add a
  unfold primitive
  convert ((hax.mul hwx.sin).div_const w).add ((hwx.cos.const_mul b).div_const (w^2)) using 1
  field_simp
  ring

theorem waves_blind {q : ℝ → ℝ} (hc : Continuous q)
    (ha : ∀ i : ℕ, i < 4 → ∃ a b : ℝ,
      ∀ x ∈ Icc ((i:ℝ)/4) (((i:ℝ)+1)/4), q x = a+b*x) :
    (∫ x in (0:ℝ)..1, q x * cos (8*π*x)) = 0 := by
  have ends (i : ℕ) (a b : ℝ) : primitive a b (8*π) (i/4) = b/(8*π)^2 := by
    have hs : sin (8*π*((i:ℝ)/4)) = 0 := by
      convert sin_nat_mul_pi (2*i) using 2
      push_cast
      ring
    have he : cos (8*π*((i:ℝ)/4)) = 1 := by
      convert cos_nat_mul_two_pi i using 2
      ring
    simp [primitive,hs,he]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i:ℝ)/4)
    (n := 4) (μ := volume) (f := fun x => q x * cos (8*π*x))
    (fun _ _ => (by fun_prop : Continuous (fun x => q x * cos (8*π*x))).intervalIntegrable _ _)
  norm_num only [Nat.cast_zero,zero_div,Nat.cast_ofNat,div_self (by norm_num : (4:ℝ) ≠ 0)] at hsum
  rw [← hsum]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨a,b,h⟩ := ha i (Finset.mem_range.mp hi)
  have hle : (i:ℝ)/4 ≤ ((i+1:ℕ):ℝ)/4 := by push_cast; linarith
  have hz := cosine_affine a b (8*π) ((i:ℝ)/4) (((i+1:ℕ):ℝ)/4) (by positivity)
  rw [ends,ends,sub_self] at hz
  refine Eq.trans ?_ hz
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hle] at hx
  push_cast at hx
  exact congrArg (fun y => y * cos (8*π*x)) (h x hx)

/-- Once the eight-cell grid enters, its first half-wave has nonzero correlation. -/
theorem half_wave :
    (∫ u in (0:ℝ)..1, (1 + (-2)*u)*cos (π*u)) = 4/π^2 := by
  rw [cosine_affine _ _ _ _ _ Real.pi_ne_zero]
  simp [primitive]
  ring

end LinearStudy

#print axioms LinearStudy.waves_blind
#print axioms LinearStudy.half_wave
