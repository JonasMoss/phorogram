module

public import RegularSecond.LineSpline.Bil
public import RegularSecond.LineSpline.Step
public import RegularSecond.Spline.Wave

/-! # Slopes against the periodic wave

`wave` is $\int v(v-v_\delta)\,\mathrm{wav}(mx)dx$. It is small for every m, and very small for all but
few integers m. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol)
open OracleCount.RegularSecond.Spline (cs wav wav_abs mul_bdd_memLp int_mul_bdd_sq_le measurable_wav_mul
  wave_sum wav_interval)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v d w u : ℝ → ℝ} {C T δ h x : ℝ} {m : ℕ} {j : ℤ}

theorem cs3 (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) (m : ℕ) :
    |∫ x, u x * w x * wav (m * x)| ≤ √(∫ x, u x ^ 2) * √(∫ x, w x ^ 2) := by
  have h1 := mul_bdd_memLp hw (measurable_wav_mul m) fun x => wav_abs _
  simp only [mul_assoc]
  exact (cs hu h1).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (int_mul_bdd_sq_le hw (measurable_wav_mul m) fun x => wav_abs _)) (sqrt_nonneg _))

theorem int3 (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) (m : ℕ) :
    Integrable fun x => u x * w x * wav (m * x) := by
  have h1 := mul_bdd_memLp hw (measurable_wav_mul m) fun x => wav_abs _
  have : Integrable (fun x => u x * (w x * wav (m * x))) := hu.integrable_mul h1
  simpa only [mul_assoc] using this

theorem cell_wav (hm : 0 < m) (hδ : 0 < δ) (j : ℤ) : |∫ x in cell δ 0 j, wav (m * x)| ≤ 1 / m := by
  rw [cell, ← intervalIntegral.integral_of_le (by nlinarith)]
  exact wav_interval hm _ _

theorem own_cell (hm : 0 < m) (j : ℤ) : ∫ x in cell (1 / (m:ℝ)) 0 j, wav (m * x) = 0 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hh : (0:ℝ) < 1 / m := by positivity
  rw [cell, ← intervalIntegral.integral_of_le (by nlinarith),
    intervalIntegral.integral_comp_mul_left wav hm'.ne']
  have e1 : (m:ℝ) * (0 + j * (1 / m)) = j := by field_simp; ring
  have e2 : (m:ℝ) * (0 + (j + 1) * (1 / m)) = j + 1 := by field_simp; ring
  rw [e1, e2, Spline.wav_periodic.intervalIntegral_add_eq (j:ℝ) 0, zero_add, Spline.wav_mean, smul_zero]

/-- The norm of a bin average. -/
theorem avg_norm (hh : 0 < h) (hu : MemLp u 2 volume) : √(∫ x, avg u h 0 x ^ 2) ≤ √(∫ x, u x ^ 2) :=
  sqrt_le_sqrt (integral_avg_sq_le hh hu)

/-- **Squares against the wave.** -/
theorem sq_wave (hm : 0 < m) (hu : MemLp u 2 volume) : |∫ x, u x * u x * wav (m * x)| ≤
    2 * √(∫ x, dev u (1 / m) x ^ 2) * √(∫ x, u x ^ 2) := by
  have hh : (0:ℝ) < 1 / m := by positivity
  have hd := dev_memLp hh hu
  have ha := memLp_avg (a := 0) hh hu
  have h0 : ∫ x, avg u (1 / m) 0 x * avg u (1 / m) 0 x * wav (m * x) = 0 := by
    refine (hasSum_cells (a := 0) hh (int3 ha ha m)).unique ?_
    convert hasSum_zero using 1
    ext j
    simp only [avg]
    rw [setIntegral_step hh fun j x => mass u (1 / m) 0 j / (1 / m) * (mass u (1 / m) 0 j / (1 / m)) *
      wav (m * x), integral_const_mul, own_cell hm, mul_zero]
  have e : ∫ x, u x * u x * wav (m * x) = (∫ x, dev u (1 / m) x * u x * wav (m * x)) +
      ∫ x, dev u (1 / m) x * avg u (1 / m) 0 x * wav (m * x) := by
    have i0 := int3 hd hu m
    have i1 := int3 hd ha m
    have i2 := int3 ha ha m
    have i3 : Integrable fun x => dev u (1 / m) x * u x * wav (m * x) +
      dev u (1 / m) x * avg u (1 / m) 0 x * wav (m * x) := i0.add i1
    have e2 : ∫ x, u x * u x * wav (m * x) = (∫ x, (dev u (1 / m) x * u x * wav (m * x) +
        dev u (1 / m) x * avg u (1 / m) 0 x * wav (m * x))) +
        ∫ x, avg u (1 / m) 0 x * avg u (1 / m) 0 x * wav (m * x) := by
      rw [← integral_add i3 i2]
      congr 1; ext x; simp only [dev]; ring
    rw [e2, h0, add_zero, integral_add i0 i1]
  rw [e]
  have b1 := cs3 hd hu m
  have b2 := (cs3 hd ha m).trans (mul_le_mul_of_nonneg_left (avg_norm hh hu) (sqrt_nonneg _))
  exact (abs_add_le _ _).trans (by linarith)

def wave (v : ℝ → ℝ) (δ : ℝ) (m : ℕ) : ℝ := ∫ x, v x * dev v δ x * wav (m * x)

variable (M : Mod U v C 1) (hU : IsDom U) (hδ : 0 < δ) (h1 : δ ≤ 1) (hm : 0 < m)
include M hU hδ h1

theorem dev_norm : √(∫ x, dev v δ x ^ 2) ≤ √(2 * C * δ) := sqrt_le_sqrt (M.var hU hδ h1)

include hm

/-- **For every m.** -/
theorem wave_uniform (hmδ : 1 / m ≤ δ) :
    |wave v δ m| ≤ 2 * √(2 * C * (1 / m)) * √(∫ x, v x ^ 2) + C * δ := by
  have hh : (0:ℝ) < 1 / m := by positivity
  have hv := M.sq
  have ha := memLp_avg (a := 0) hδ hv
  have hd := dev_memLp hδ hv
  have M' := M.step hU hδ h1
  have b1 := (sq_wave hm hv).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (dev_norm M hU hh (hmδ.trans h1)) two_pos.le) (sqrt_nonneg _))
  have b2 := (sq_wave hm ha).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (M'.var hU hh hmδ)) two_pos.le) (avg_norm hδ hv) (sqrt_nonneg _) (by positivity))
  have b3 := (cs3 hd hd m).trans_eq (mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _))
  have b4 := b3.trans (M.var hU hδ h1)
  have e : wave v δ m = ((∫ x, v x * v x * wav (m * x)) - (∫ x, avg v δ 0 x * avg v δ 0 x * wav (m * x)) +
      ∫ x, dev v δ x * dev v δ x * wav (m * x)) / 2 := by
    have i1 := int3 hv hv m
    have i2 := int3 ha ha m
    have i4 : Integrable fun x => v x * v x * wav (m * x) - avg v δ 0 x * avg v δ 0 x * wav (m * x) :=
      i1.sub i2
    rw [← integral_sub i1 i2, ← integral_add i4 (int3 hd hd m), ← integral_div, wave]
    congr 1; ext x; simp only [dev]; ring
  have a1 := abs_le.mp b1
  have a2 := abs_le.mp b2
  have a3 := abs_le.mp b4
  rw [e, abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- **Step functions.** -/
theorem wave_step {G : ℤ → ℝ} (hd : MemLp (fun x => G (bin δ 0 x)) 2 volume) :
    |∫ x, v x * G (bin δ 0 x) * wav (m * x)| ≤
      (√(2 * C * δ) + 1 / m / δ * √(∫ x, v x ^ 2)) * √(∫ x, G (bin δ 0 x) ^ 2) := by
  have hv := M.sq
  have ha := memLp_avg (a := 0) hδ hv
  have hr := dev_memLp hδ hv
  have e : ∫ x, v x * G (bin δ 0 x) * wav (m * x) = (∫ x, dev v δ x * G (bin δ 0 x) * wav (m * x)) +
      ∫ x, avg v δ 0 x * G (bin δ 0 x) * wav (m * x) := by
    rw [← integral_add (int3 hr hd m) (int3 ha hd m)]
    congr 1; ext x; simp only [dev]; ring
  have b1 := (cs3 hr hd m).trans (mul_le_mul_of_nonneg_right (dev_norm M hU hδ h1) (sqrt_nonneg _))
  have b2 : |∫ x, avg v δ 0 x * G (bin δ 0 x) * wav (m * x)| ≤
      1 / m / δ * (√(∫ x, avg v δ 0 x ^ 2) * √(∫ x, G (bin δ 0 x) ^ 2)) := by
    refine sum_cs (by positivity) (hasSum_cells (a := 0) hδ (int3 ha hd m))
      (hasSum_cells (a := 0) hδ ha.integrable_sq) (hasSum_cells (a := 0) hδ hd.integrable_sq)
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun _ => integral_nonneg fun _ => sq_nonneg _)
      fun j => ?_
    simp only [avg]
    set p := mass v δ 0 j / δ with hp
    rw [setIntegral_step hδ fun j x => mass v δ 0 j / δ * G j * wav (m * x), integral_const_mul,
      setIntegral_step hδ fun j x => (mass v δ 0 j / δ) ^ 2, setIntegral_step hδ fun j x => G j ^ 2,
      setIntegral_const_cell hδ, setIntegral_const_cell hδ, ← sqrt_mul (by positivity), ← hp,
      show δ * p ^ 2 * (δ * G j ^ 2) = (δ * (p * G j)) ^ 2 by ring, sqrt_sq_eq_abs, abs_mul, abs_mul δ,
      abs_of_pos hδ]
    calc _ ≤ |p * G j| * (1 / m) := mul_le_mul_of_nonneg_left (cell_wav hm hδ j) (abs_nonneg _)
      _ = _ := by field_simp
  have b3 : 1 / (m:ℝ) / δ * (√(∫ x, avg v δ 0 x ^ 2) * √(∫ x, G (bin δ 0 x) ^ 2)) ≤
      1 / m / δ * (√(∫ x, v x ^ 2) * √(∫ x, G (bin δ 0 x) ^ 2)) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (avg_norm hδ hv) (sqrt_nonneg _))
      (by positivity)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add b1 (b2.trans b3)).trans_eq ?_)
  ring

end OracleCount.RegularSecond.LineSpline
