module
public import Penalised.FastPressureBase
import Mathlib.Tactic

/-! A supporting line at the shifted amplitude gives the signed bound directly. The cubic and square-root changes below are exact. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureTilt
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureClock PressureBase
open scoped Classical

variable {F j : ℝ → ℝ} {L p x b t : ℝ}

def moved (L p x : ℝ) := p*(1+x/L)
def cost (F : ℝ → ℝ) (L p x : ℝ) :=
  L * pref L p * root (1+x/L) * F (pos (moved L p x))
def inc (F : ℝ → ℝ) (L p x : ℝ) := cost F L p x - cost F L p 0

def den (b : ℝ) := b^2+b+1
def cubic (b : ℝ) := (b+2)/(3*(den b)^2)
def noise (b t : ℝ) := (2/den b - 1 - 1/(t+1))/(2*t*(t+1))

theorem den_pos (hb : 0 < b) : 0 < den b := by unfold den; positivity

theorem cubic_change (hb : 0 < b) (he : b^3 = 1+x) :
    b - 1 = x/3 - x^2*cubic b := by
  have h₁ : (b-1)*den b = x := by unfold den; linarith only [he]
  have := den_pos hb
  rw [cubic,← h₁]
  field_simp
  unfold den
  ring

theorem noise_change (hb : 0 < b) (ht : 0 < t) (he : b^3 = 1+x) (hf : t^2 = 1+x) :
    b/(t*(t+1)) = 1/2 + x*noise b t := by
  have h₁ : (b-1)*den b = x := by unfold den; linarith only [he]
  have h₂ : (t-1)*(t+1) = x := by linarith only [hf]
  have := den_pos hb
  have h₃ : x/den b = b-1 := (div_eq_iff this.ne').mpr h₁.symm
  have h₄ : x/(t+1) = t-1 := (div_eq_iff (by positivity)).mpr h₂.symm
  have hn : x*(2/den b-1-1/(t+1)) = 2*b - t*(t+1) := by
    rw [mul_sub,mul_sub,mul_one,← mul_div_assoc,← mul_div_assoc,mul_one,mul_comm x,
      mul_div_assoc,h₃,h₄]
    linarith only [hf]
  rw [noise,← mul_div_assoc,hn]
  field_simp
  ring

theorem clock_change (hp : 0 < p) (ht : 0 < t) (hf : t^2 = 1+x) :
    pos (p*(1+x)) - pos p = -x*pos p/(t*(t+1)) := by
  unfold pos
  rw [sqrt_mul hp.le,← hf,sqrt_sq ht.le]
  field_simp
  linarith only [hf]

def residual (F j : ℝ → ℝ) (L p x : ℝ) :=
  let b := root (1+x/L)
  let t := √(1+x/L)
  pref L p * x^2 * (-F (pos p)*cubic b - j (moved L p x)*pos p*noise b t)

theorem estimate (H : Shape F j) (hl : 0 < L) (hp : 1 ≤ p) (hc : 0 < 1+x/L)
    (hq : 1 ≤ moved L p x) :
    x * (L * pref L p * bracket F j p (moved L p x)) + residual F j L p x ≤
      L * inc F L p x := by
  let b := root (1+x/L)
  let t := √(1+x/L)
  have hb : 0 < b := by unfold b root; positivity
  have ht : 0 < t := sqrt_pos_of_pos hc
  have he : b^3 = 1+x/L := cube hc
  have hf : t^2 = 1+x/L := sq_sqrt hc.le
  have hz : cost F L p 0 = L * pref L p * F (pos p) := by
    simp [cost,moved,root]
  have h₀ := H.supports _ hq _ hp
  have ht' : pos (moved L p x)-pos p =
      -(x/L)*pos p/(t*(t+1)) := clock_change (zero_lt_one.trans_le hp) ht hf
  have hy : (b * F (pos (moved L p x)) - F (pos p)) ≥
      (x/L/3-(x/L)^2*cubic b)*F (pos p) -
      j (moved L p x)*(x/L)*pos p*(1/2+x/L*noise b t) := by
    rw [← cubic_change hb he,← noise_change hb ht he hf]
    have hq' : F (pos p) + j (moved L p x) * (pos (moved L p x)-pos p) ≤
        F (pos (moved L p x)) := by linarith only [h₀]
    rw [ht'] at hq'
    linear_combination b * hq'
  have hm := mul_le_mul_of_nonneg_left hy (show 0 ≤ L^2 * pref L p by unfold pref; positivity)
  rw [inc,hz]
  unfold cost bracket
  dsimp only [residual]
  unfold b t at hm
  convert hm using 1
  · field_simp
    ring
  · ring

end OracleCount.Penalised.Extreme.Fast.PressureTilt
