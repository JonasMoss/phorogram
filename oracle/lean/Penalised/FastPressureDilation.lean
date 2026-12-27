module
public import Penalised.FastPressureTuple
import Mathlib.Tactic

/-! Use the two dilations with square roots 1 ± e to control the count of an approximate optimiser. The wider spacing comparison is a hypothesis. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureDilation
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureTuple
open scoped Classical

variable {R : Pool} {s : Stats} {t e x : ℝ}

/-- Dilation by (1+x)², with the cost multiplied by (1+x)². -/
def scaled (s : Stats) (t x : ℝ) :=
  (1+x)^6 * B s + N s - (1+x)^3 * t * X s - t^2 * Q s

structure Trial (R : Pool) (s : Stats) (t e : ℝ) : Prop where
  mem : s ∈ R.T
  near : obj s t ≤ F R t + e^2
  wide : ∀ x, |x| = e → (1+x)^2 * (F R t - e^2) ≤ scaled s t x

def linear (R : Pool) (s : Stats) (t : ℝ) := 6*B s - 3*t*X s - 2*F R t

theorem remainder (hs : s ∈ R.T) (ht : 0 ≤ t) (hu : t ≤ 1) (hx : |x| ≤ 1) :
    (15 + 20*x + 15*x^2 + 6*x^3 + x^4)*B s - (3+x)*t*X s - F R t ≤ 63*R.K := by
  have hK := R.one
  have ha (n : ℕ) : |x^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
  have h₁ : |15 + 20*x + 15*x^2 + 6*x^3 + x^4| ≤ 57 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hx,abs_le.mp (ha 2),abs_le.mp (ha 3),abs_le.mp (ha 4)]
  have h₂ : |3+x| ≤ 4 := abs_le.mpr (by constructor <;> linarith [abs_le.mp hx])
  have h₃ (q : Stats) (hq : q ∈ R.T) : |t*X q| ≤ R.K := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (R.bound _ hq).2.1
  have h₄ : -F R t ≤ 2*R.K := by
    have hm := mem R t
    have hi := (R.bound _ hm).2.2
    have hl := mul_le_of_le_one_left hi.1 (pow_le_one₀ ht hu (n := 2))
    unfold F obj
    linarith only [hl,hi.2,R.base _ hm,abs_le.mp (h₃ _ hm)]
  have h₅ := mul_le_mul h₁ (R.bound _ hs).1 (abs_nonneg _) (by norm_num)
  have h₆ := mul_le_mul h₂ (h₃ s hs) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₅ h₆
  linarith only [abs_le.mp h₅,abs_le.mp h₆,h₄]

theorem Trial.step (r : Trial R s t e) (ht : 0 ≤ t) (hu : t ≤ 1) (he : e ≤ 1)
    (hx : |x| = e) : -(68*R.K)*e^2 ≤ x*linear R s t := by
  have h := hx.trans_le he
  have h₂ : x^2 = e^2 := by rw [← hx,sq_abs]
  have hr := mul_le_mul_of_nonneg_left (remainder r.mem ht hu h) (sq_nonneg x)
  have hm := mul_le_mul_of_nonneg_right
    (show (1+x)^2 ≤ 4 by nlinarith [abs_le.mp h]) (sq_nonneg e)
  have hw := r.wide x hx
  have hnear := r.near
  have hi := mul_le_mul_of_nonneg_right R.one (sq_nonneg e)
  unfold linear
  unfold scaled at hw
  unfold obj at hnear
  linarith only [hr,hm,hw,hnear,hi,congrArg (fun a => R.K*a) h₂]

theorem Trial.count (r : Trial R s t e) (ht : 0 ≤ t) (hu : t ≤ 1) (he : 0 < e) (he' : e ≤ 1) :
    |N s - (2/3*F R t - t*PressureTuple.slope s t/2)| ≤ 13*R.K*e := by
  have h₁ := r.step ht hu he' (abs_of_pos he)
  have h₂ := r.step ht hu he' (x := -e) (by rw [abs_neg,abs_of_pos he])
  have h₃ : -(68*R.K)*e ≤ linear R s t :=
    le_of_mul_le_mul_left (by linarith only [h₁]) he
  have h₄ : linear R s t ≤ 68*R.K*e :=
    le_of_mul_le_mul_left (by linarith only [h₂]) he
  have h₅ := lower R r.mem t
  have h₆ := r.near
  have hi : e^2 ≤ R.K*e := by nlinarith [R.one]
  unfold linear at h₃ h₄
  unfold obj at h₅ h₆
  unfold PressureTuple.slope
  exact abs_le.mpr (by constructor <;> linarith only [h₃,h₄,h₅,h₆,hi,sq_nonneg e])

end OracleCount.Penalised.Extreme.Fast.PressureDilation
