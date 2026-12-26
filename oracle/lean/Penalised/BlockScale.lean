module
public import Penalised.EmpiricalCell
import Mathlib.Tactic

/-! Exact cell rescaling in a block with positive reference height. -/
open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {w F a b : ℝ}

def empiricalPath (X : Fin n → ℝ) (x₀ w F t : ℝ) : ℝ :=
  (n * sampleMass X x₀ (x₀+w*t) - n*w*F*t) / √(n*w*F)

def truePath (f : ℝ → ℝ) (n : ℕ) (x₀ w F t : ℝ) : ℝ :=
  √(n*w/F) * (f (x₀+w*t) - F)

def localHeight (X : Fin n → ℝ) (x₀ w F a b : ℝ) : ℝ :=
  (empiricalPath X x₀ w F b - empiricalPath X x₀ w F a)/(b-a)

theorem localHeight_eq (X : Fin n → ℝ) (x₀ : ℝ)
    (hn : 0 < n) (hw : 0 < w) (hF : 0 < F) (ha : 0 ≤ a) (hab : a < b) :
    localHeight X x₀ w F a b =
      √(n*w/F) * (sampleHeight X (x₀+w*a) (x₀+w*b) - F) := by
  have hl : x₀ ≤ x₀+w*a := le_add_of_nonneg_right (mul_nonneg hw.le ha)
  have hr : x₀+w*a < x₀+w*b := by gcongr
  have hd : 0 < b-a := sub_pos.mpr hab
  have he : √(n*w/F) * √(n*w*F) = n*w := by
    rw [← Real.sqrt_mul (by positivity), show (n:ℝ)*w/F*(n*w*F) = (n*w)^2 by field_simp,
      Real.sqrt_sq (by positivity)]
  rw [localHeight,empiricalPath,empiricalPath,← sampleMass_split X hl hr.le,
    ← height_mass X hr,← sub_div,div_right_comm,div_eq_iff (by positivity),
    mul_right_comm _ _ (√(n*w*F)),he]
  field_simp
  ring

theorem sampleHeight_eq_local (X : Fin n → ℝ) (x₀ : ℝ)
    (hn : 0 < n) (hw : 0 < w) (hF : 0 < F) (ha : 0 ≤ a) (hab : a < b) :
    sampleHeight X (x₀+w*a) (x₀+w*b) = F + √(F/(n*w)) * localHeight X x₀ w F a b := by
  rw [localHeight_eq X x₀ hn hw hF ha hab, ← mul_assoc, ← Real.sqrt_mul (by positivity),
    show F/(n*w)*(n*w/F) = 1 by field_simp, Real.sqrt_one]
  ring

theorem local_loss (f : ℝ → ℝ) (X : Fin n → ℝ) (x₀ : ℝ)
    (hn : 0 < n) (hw : 0 < w) (hF : 0 < F) (ha : 0 ≤ a) (hab : a < b) :
    n * (∫ x in (x₀+w*a)..(x₀+w*b), (f x - sampleHeight X (x₀+w*a) (x₀+w*b))^2) =
    F * (∫ t in a..b, (localHeight X x₀ w F a b - truePath f n x₀ w F t)^2) := by
  let g := sampleHeight X (x₀+w*a) (x₀+w*b)
  have he (t : ℝ) : (localHeight X x₀ w F a b - truePath f n x₀ w F t)^2 =
      n*w/F * (f (x₀+w*t) - g)^2 := by
    rw [localHeight_eq X x₀ hn hw hF ha hab, truePath, ← mul_sub, mul_pow,
      Real.sq_sqrt (by positivity)]
    unfold g
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul (fun x => (f x - g)^2) hw.ne' x₀,smul_eq_mul]
  unfold g
  field_simp

theorem local_score (X : Fin n → ℝ) (x₀ : ℝ)
    (hn : 0 < n) (hw : 0 < w) (hF : 0 < F) (ha : 0 ≤ a) (hab : a < b) :
    n * ((x₀+w*b)-(x₀+w*a)) * (sampleHeight X (x₀+w*a) (x₀+w*b) - F)^2 =
    F * (empiricalPath X x₀ w F b - empiricalPath X x₀ w F a)^2 / (b-a) := by
  have hd : 0 < b-a := sub_pos.mpr hab
  rw [sampleHeight_eq_local X x₀ hn hw hF ha hab, add_sub_cancel_left, mul_pow,
    Real.sq_sqrt (by positivity), localHeight, div_pow,
    show x₀+w*b-(x₀+w*a) = w*(b-a) by ring]
  field_simp

end OracleCount.Penalised
