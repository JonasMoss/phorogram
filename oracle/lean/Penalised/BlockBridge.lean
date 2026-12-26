module
public import Penalised.BlockScale
public import Penalised.Scaling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! A single global approximation controls every local cumulative path. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {f b : ℝ → ℝ} {X : Fin n → ℝ} {x w F t D : ℝ}

def clockIncrement (f b : ℝ → ℝ) (x w F t : ℝ) : ℝ :=
  (b (prim (ext f) (x+w*t)) - b (prim (ext f) x)) / √(w*F)

theorem integral_truePath (hf : H1Density f) (hn : 0 < n) (hw : 0 < w)
    (hF : 0 < F) (hx : 0 ≤ x) (ht : 0 ≤ t) (hr : x+w*t ≤ 1) :
    (∫ z in (0:ℝ)..t, truePath f n x w F z) =
      (n*(prim (ext f) (x+w*t) - prim (ext f) x) - n*w*F*t) / √(n*w*F) := by
  have hl : x ≤ x+w*t := le_add_of_nonneg_right (by positivity)
  have he : (∫ z in (0:ℝ)..t, f (x+w*z) - F) =
      (∫ z in (0:ℝ)..t, (fun y => ext f y - F) (x+w*z)) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le ht] at hz
    dsimp only
    rw [ext_eq (show x+w*z ∈ Icc (0:ℝ) 1 from
      ⟨by have := hz.1; positivity, le_trans (by have := hz.2; gcongr) hr⟩)]
  unfold truePath
  rw [intervalIntegral.integral_const_mul, he,
    intervalIntegral.integral_comp_add_mul (fun y => ext f y - F) hw.ne' x,
    smul_eq_mul, mul_zero, add_zero, intervalIntegral.integral_sub
      (hf.dens.cont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, prim_sub hf.dens.cont,
    eq_div_iff (by positivity), mul_right_comm, ← Real.sqrt_mul (by positivity),
    show (n:ℝ)*w/F*(n*w*F) = (n*w)^2 by field_simp, Real.sqrt_sq (by positivity)]
  field_simp
  ring

theorem empiricalPath_bridge (hf : H1Density f) (hn : 0 < n) (hw : 0 < w)
    (hF : 0 < F) (hx : 0 ≤ x) (ht : 0 ≤ t) (hr : x+w*t ≤ 1)
    (h : ∀ y ∈ Icc (0:ℝ) 1,
      |n*(leftCDF X y - prim (ext f) y) - √(n:ℝ)*b (prim (ext f) y)| ≤ D) :
    |empiricalPath X x w F t - (clockIncrement f b x w F t +
        ∫ z in (0:ℝ)..t, truePath f n x w F z)| ≤ 2*D / √(n*w*F) := by
  have hl : x ≤ x+w*t := le_add_of_nonneg_right (by positivity)
  let e := fun y => n*(leftCDF X y - prim (ext f) y) - √(n:ℝ)*b (prim (ext f) y)
  rw [integral_truePath hf hn hw hF hx ht hr, empiricalPath, sampleMass_eq X hl,
    clockIncrement, mul_assoc (n:ℝ) w F, Real.sqrt_mul (by positivity)]
  have hs : 0 < √(n:ℝ) := by positivity
  have hp : 0 < √(w*F) := by positivity
  convert (show |(e (x+w*t) - e x) / (√(n:ℝ)*√(w*F))| ≤ 2*D / (√(n:ℝ)*√(w*F)) by
    rw [abs_div, abs_of_pos (by positivity : 0 < √(n:ℝ)*√(w*F))]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      ((add_le_add (h _ ⟨hx.trans hl,hr⟩) (h _ ⟨hx,hl.trans hr⟩)).trans_eq (two_mul D).symm))
      (by positivity)) using 2
  unfold e
  field_simp
  ring

theorem bridge_rate {w : ℕ → ℝ} {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c)) (C u : ℝ) :
    Tendsto (fun n : ℕ => 2*(C*Real.log n+u) / √(n*w n*a)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h := (((hl.const_mul C).add (ht.const_div_atTop u)).const_mul 2).div
    (hw.mul_const a).sqrt (by positivity)
  simp only [mul_zero,add_zero,zero_div] at h
  refine h.congr' ?_
  filter_upwards [width_window hc zero_lt_one hw] with n hn
  have hh : ((n:ℝ)^(1/3:ℝ))^2 * (n:ℝ)^(1/3:ℝ) = n := by
    rw [← pow_succ, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  dsimp
  rw [show (n:ℝ)*w n*a = ((n:ℝ)^(1/3:ℝ))^2 * ((n:ℝ)^(1/3:ℝ)*w n*a) by
        rw [← mul_assoc, ← mul_assoc,hh],
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),
    ← mul_div_assoc, ← add_div, ← mul_div_assoc]
  ring

end OracleCount.Penalised
