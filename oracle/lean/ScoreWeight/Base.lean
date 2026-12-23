module

public import ScoreWeight.Defs

/-! # Integrals of the score weight

For f in H¹[0,1]: the functions f^(1/3) |f'|^(2/3), (f |f'|)^(2/3) and f'² are integrable, f' = 0
almost everywhere on {f = 0}, and J > 0 unless f is uniform. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.ScoreWeight
open GridGeneral SharpRisk GeneralPilot
variable {f : ℝ → ℝ}

/-- The score weight before normalization. -/
def scoreW (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x)^(1/3:ℝ) * |deriv f x|^(2/3:ℝ)

/-- The integrand of `freeConst`. -/
def freeW (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x * |deriv f x|)^(2/3:ℝ)

theorem scoreJ_eq (f : ℝ → ℝ) : scoreJ f = ∫ x, scoreW f x ∂unitVol :=
  intervalIntegral.integral_of_le zero_le_one

theorem freeConst_eq (f : ℝ → ℝ) : freeConst f = sharpC * ∫ x, freeW f x ∂unitVol :=
  congrArg (sharpC * ·) (intervalIntegral.integral_of_le zero_le_one)

theorem h1_ae (h : H1Density f) : ∀ᵐ x ∂unitVol, 0 ≤ f x ∧ (f x = 0 → |deriv f x| = 0) := by
  filter_upwards [level_one h.dens 0, GridGeneral.ext_ae f] with x h1 h2
  rw [h2.1, h2.2] at h1
  exact ⟨h2.1 ▸ h.dens.nonneg x, fun h3 => by rw [h1 h3, abs_zero]⟩

theorem h1_aemeas (h : H1Density f) : AEMeasurable (fun x => (|deriv f x|, f x)) unitVol :=
  (dens_aemeas h.dens).congr ((GridGeneral.ext_ae f).mono fun x hx => by simp only [hx.1, hx.2])

theorem sq_int (h : H1Density f) : Integrable (fun x => |deriv f x|^2) unitVol :=
  (dens_sq_int h.dens).congr ((GridGeneral.ext_ae f).mono fun x hx => by simp only [hx.2, sq_abs])

theorem scoreW_int (h : H1Density f) : Integrable (scoreW f) unitVol :=
  Integrable.congr (scoreWeight_int h.dens).1
    ((GridGeneral.ext_ae f).mono fun x hx => by simp only [scoreWeight, scoreW, hx.1, hx.2])

theorem freeW_int (h : H1Density f) : Integrable (freeW f) unitVol := by
  have hm := h1_aemeas h
  have hc : Integrable (fun x => f x ^ 2) unitVol :=
    Integrable.congr ((h.dens.cont.pow 2).intervalIntegrable 0 1).1
      ((GridGeneral.ext_ae f).mono fun x hx => by simp only [Pi.pow_apply, hx.1])
  refine (((integrable_const (1:ℝ)).add hc).add (sq_int h)).mono'
    ((hm.snd.mul hm.fst).pow_const _).aestronglyMeasurable ?_
  filter_upwards [h1_ae h] with x hx
  have h0 : 0 ≤ f x * |deriv f x| := mul_nonneg hx.1 (abs_nonneg _)
  have h2 : (f x * |deriv f x|)^(2/3:ℝ) ≤ 1 + f x * |deriv f x| := by
    rcases le_total (f x * |deriv f x|) 1 with h | h
    · linarith [Real.rpow_le_one h0 h (by norm_num : (0:ℝ) ≤ 2/3)]
    · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/3:ℝ) ≤ 1)
      rw [Real.rpow_one] at this; linarith
  rw [freeW, Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x - |deriv f x|)]

theorem scoreW_nonneg (h : H1Density f) : ∀ᵐ x ∂unitVol, 0 ≤ scoreW f x :=
  (h1_ae h).mono fun x hx => mul_nonneg (Real.rpow_nonneg hx.1 _) (by positivity)

/-- J > 0 unless f is uniform. -/
theorem scoreJ_pos (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) : 0 < scoreJ f := by
  rw [scoreJ_eq]
  refine (integral_nonneg_of_ae (scoreW_nonneg h)).lt_of_ne fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg_ae (scoreW_nonneg h) (scoreW_int h)).1 h0.symm
  refine not_flat h.dens (fun h2 => hne fun x hx => (ext_eq hx).symm.trans (h2 x hx)) ?_
  filter_upwards [h1, h1_ae h, GridGeneral.ext_ae f] with x h3 h4 h5
  rw [h5.2]
  by_contra hd
  have hf : 0 < f x := h4.1.lt_of_ne fun h6 => abs_ne_zero.2 hd (h4.2 h6.symm)
  have : 0 < scoreW f x := by
    have := abs_pos.2 hd
    unfold scoreW; positivity
  exact this.ne' h3

end OracleCount.ScoreWeight
