module
public import Penalised.FastSurvivalRound
import Mathlib.Tactic

/-! A cubic length penalty after subtracting a telescoping potential. Centering the noise within the window makes the error independent of its location. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalPenalty
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local LongResponse.Interlace SurvivalRound
open scoped Classical

def potential (x u : ℝ) := 2*x^3-3*x/2+2*√6*x*u

def loss (d : ℝ) := (d+2)/2 * (d-1)^2

def remainder (d u v : ℝ) := (v-u)^2/d - √6*d*(v+u)

theorem identity {Y : ℝ → ℝ} {x y u v : ℝ} (h : x < y)
    (he : Y y - Y x = √6*y^2/2+v - (√6*x^2/2+u)) :
    edge Y x y = potential y v - potential x u - loss (y-x) + remainder (y-x) u v := by
  have h₀ := (sub_pos.mpr h).ne'
  unfold edge potential loss remainder
  rw [he]
  field_simp
  ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  ring

theorem error {d u v : ℝ} (hd : 1/2 ≤ d)
    (hu : |u| ≤ 1/1000000) (hv : |v| ≤ 1/1000000) :
    |remainder d u v| ≤ d/100000 := by
  have h : 0 < d := by linarith
  have hi : √6 ≤ 3 := sqrt_le_iff.mpr (by norm_num)
  have h₁ : |(v-u)^2/d| ≤ d/1000000 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ h]
    have hh : |v-u| ≤ d/1000 := (abs_sub v u).trans (by linarith)
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hh'
    linarith
  have h₂ : |√6*d*(v+u)| ≤ 3*d*(2/1000000) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_pos h]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hi h.le) ((abs_add_le v u).trans (by linarith))
      (abs_nonneg _) (by positivity)
  exact (abs_sub _ _).trans (by linarith)

theorem lower {d : ℝ} (hd : 1/2 ≤ d) : (d-1)^2 ≤ loss d :=
  le_mul_of_one_le_left (sq_nonneg _) (by linarith)

theorem upper {d : ℝ} (hd : d ∈ Icc 1 SurvivalRound.unit) : loss d ≤ d/100000 := by
  obtain ⟨hl,hr⟩ := hd
  unfold SurvivalRound.unit at hr
  have h₁ := pow_le_pow_left₀ (by linarith : 0 ≤ d-1)
    (by linarith : d-1 ≤ 1/1024) 2
  exact (mul_le_mul (by linarith : (d+2)/2 ≤ 2) h₁ (sq_nonneg _) (by norm_num)).trans
    (by linarith)

end OracleCount.Penalised.Extreme.Fast.SurvivalPenalty
