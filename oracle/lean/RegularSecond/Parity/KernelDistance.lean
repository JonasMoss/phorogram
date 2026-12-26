module
public import RegularSecond.LineSpline.Dq

/-! # The average distance to a half-integer

At even integer inverse widths the half-integer lies on an edge.
At odd inverse widths it lies at the center of its bin. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

variable {Ω U : Set ℝ} {k : ℝ → ℝ → ℝ} {h δ x y z : ℝ} {j : ℤ}

private theorem left_int (z : ℝ) (hh : 0 < h) :
    (∫ y in Ioc (z-h) z, |y-z|) = h^2/2 := by
  calc _ = ∫ y in Ioc (z-h) z, -(y-z) := by
          exact setIntegral_congr_fun measurableSet_Ioc fun _ hy => abs_of_nonpos (sub_nonpos.mpr hy.2)
       _ = _ := by
         rw [integral_neg,← intervalIntegral.integral_of_le (by linarith),
           intervalIntegral.integral_comp_sub_right (fun y => y),integral_id]
         ring

private theorem right_int (z : ℝ) (hh : 0 < h) :
    (∫ y in Ioc z (z+h), |y-z|) = h^2/2 := by
  calc _ = ∫ y in Ioc z (z+h), (y-z) := by
          exact setIntegral_congr_fun measurableSet_Ioc fun _ hy => abs_of_nonneg (sub_nonneg.mpr hy.1.le)
       _ = _ := by
         rw [← intervalIntegral.integral_of_le (by linarith),
           intervalIntegral.integral_comp_sub_right (fun y => y),integral_id]
         ring

theorem edge {i m : ℕ} (hm : 0 < m) (hh : h = 1/(m:ℝ))
    (hz : z = (i:ℝ)+1/2) (hx : |x-z| ≤ h/1000) (he : Even m) :
    (∫ y in cell h 0 (bin h 0 x), |y-z|) = h^2/2 := by
  have h0 : 0 < h := by rw [hh];positivity
  obtain ⟨l,hl⟩ := he
  let a := ((m*i+l:ℕ):ℤ)
  have ha : (a:ℝ) * h = z := by
    have e : (m:ℝ) = l+l := by exact_mod_cast hl
    rw [hz,hh]
    unfold a
    push_cast;field_simp;linarith
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  rcases le_or_gt x z with hle|hle
  · have eq : cell h 0 (a-1) = Ioc (z-h) z := by
      rw [cell];push_cast
      congr 1 <;> linarith
    have h3 : bin h 0 x = a-1 := (bin_eq_iff h0).mpr (by rw [eq];exact ⟨by linarith,hle⟩)
    rw [h3,eq,left_int z h0]
  · have eq : cell h 0 a = Ioc z (z+h) := by
      rw [cell]
      congr 1 <;> linarith
    have h3 : bin h 0 x = a := (bin_eq_iff h0).mpr (by rw [eq];exact ⟨hle,by linarith⟩)
    rw [h3,eq,right_int z h0]

theorem center {i m : ℕ} (hm : 0 < m) (hh : h = 1/(m:ℝ))
    (hz : z = (i:ℝ)+1/2) (hx : |x-z| ≤ h/1000) (ho : Odd m) :
    (∫ y in cell h 0 (bin h 0 x), |y-z|) = h^2/4 := by
  have h0 : 0 < h := by rw [hh];positivity
  obtain ⟨l,hl⟩ := ho
  let a := ((m*i+l:ℕ):ℤ)
  have ha : ((a:ℝ)+1/2) * h = z := by
    have e : (m:ℝ) = 2*l+1 := by exact_mod_cast hl
    rw [hz,hh]
    unfold a
    push_cast;field_simp;linarith
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have eq : cell h 0 a = Ioc (z-h/2) (z+h/2) := by rw [cell];congr 1 <;> linarith
  have h3 : bin h 0 x = a :=
    (bin_eq_iff h0).mpr (by rw [eq];exact ⟨by linarith,by linarith⟩)
  rw [h3,eq,← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun y : ℝ => |y-z|).intervalIntegrable (z-h/2) z)
      ((by fun_prop : Continuous fun y : ℝ => |y-z|).intervalIntegrable z (z+h/2)),
    intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_of_le (by linarith),
    left_int z (half_pos h0),right_int z (half_pos h0)]
  ring

end OracleCount.RegularSecond.Parity
