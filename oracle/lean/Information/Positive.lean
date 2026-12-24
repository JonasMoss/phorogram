module

public import Information.Cells

@[expose] public section

/-! The risk multiplier vanishes only at the uniform density. -/
open MeasureTheory Set Filter
namespace OracleCount.Information

theorem J_pos {f : ℝ → ℝ} (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    0 < ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h0 : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ (f x * |deriv f x|)^(2/3:ℝ) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
      Real.rpow_nonneg (mul_nonneg (hf.nonneg x (Ioc_subset_Icc_self hx)) (abs_nonneg _)) _
  refine (integral_nonneg_of_ae h0).lt_of_ne fun h => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae h0 (riskDensity_integrable hf).1).mp h.symm
  have hd := ext_ae_deriv hf
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc] at hd
  have hder : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), deriv f x = 0 := by
    filter_upwards [hz, hd, ae_restrict_mem measurableSet_Ioc] with x hzero hdx hx
    have hxc := Ioc_subset_Icc_self hx
    rcases (hf.nonneg x hxc).eq_or_lt with he | hp
    · have hm : IsLocalMin (ext f) x := Eventually.of_forall fun y =>
        (ext_eq hxc).trans_le (he ▸ hf.dens.nonneg y)
      exact hm.hasDerivAt_eq_zero hdx
    by_contra hn
    exact (Real.rpow_pos_of_pos (mul_pos hp (abs_pos.mpr hn)) (2/3:ℝ)).ne' hzero
  have hc (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f x = f 0 := by
    have hsub := (hf.ac.mono (c := 0) (d := x) (by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hx.2)).integral_deriv_eq_sub
    rw [← sub_eq_zero, ← hsub, intervalIntegral.integral_of_le hx.1]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right hx.2) hder)
  have hm := hf.mass
  rw [intervalIntegral.integral_congr (g := fun _ => f 0) (by
    rw [uIcc_of_le zero_le_one]; exact hc), intervalIntegral.integral_const] at hm
  obtain ⟨x,hx,hx'⟩ := hne
  exact hx' ((hc x hx).trans (by simpa using hm))

end OracleCount.Information
