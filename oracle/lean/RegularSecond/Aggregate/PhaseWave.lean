module

public import RegularSecond.Aggregate.PhaseCurvature

/-! # Oscillatory integrals with fixed spline knots and shifted histogram bins -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

namespace Moving
open Spline (cs wav wav_abs mul_bdd_memLp int_mul_bdd_sq_le measurable_wav_mul wav_interval saw)
variable {v w u e : ℝ → ℝ} {C T δ h : ℝ} {m : ℕ}

theorem mod_shift (M : LineSpline.Mod univ v C T) (b : ℝ) :
    LineSpline.Mod univ (fun x => v (x+b)) C T :=
  ⟨M.meas.comp (measurable_id.add_const b), shift_memLp M.sq b,
    fun _ hx => absurd trivial hx, M.pos, fun t ht => by
      have h2 := M.shift t ht
      rw [setIntegral_univ] at h2 ⊢
      rw [← integral_add_right_eq_self (fun x => (v (x + t) - v x) ^ 2) b] at h2
      refine le_of_eq_of_le (integral_congr_ae (.of_forall fun x => ?_)) h2
      simp only [add_right_comm]⟩

theorem h1_shift (H : H1 univ e w) (b : ℝ) :
    H1 univ (fun x => e (x+b)) (fun x => w (x+b)) :=
  ⟨shift_memLp H.sq b, shift_memLp H.slope b, fun _ hx => absurd trivial hx,
    fun _ hx => absurd trivial hx, fun x _ y _ => by
      rw [intervalIntegral.integral_comp_add_right w]
      exact H.ftc _ (mem_univ _) _ (mem_univ _)⟩

theorem shift_sq (v : ℝ → ℝ) (b : ℝ) : (∫ x, v (x+b) ^ 2) = ∫ x, v x ^ 2 :=
  integral_add_right_eq_self (fun x => v x ^ 2) b

theorem change_var (u v g : ℝ → ℝ) (m : ℕ) (b : ℝ) :
    (∫ x, u x * v x * g (m * (x-b))) = ∫ x, u (x+b) * v (x+b) * g (m*x) := by
  rw [← integral_add_right_eq_self (fun x => u x * v x * g (m * (x-b))) b]
  simp only [add_sub_cancel_right]

theorem cs3 (b : ℝ) (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) (m : ℕ) :
    |∫ x, u x * w x * wav (m * (x-b))| ≤ √(∫ x, u x ^ 2) * √(∫ x, w x ^ 2) := by
  have h1 := mul_bdd_memLp hw ((measurable_wav_mul m).comp (measurable_id.sub_const b)) fun x => wav_abs _
  simp only [mul_assoc]
  exact (cs hu h1).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (int_mul_bdd_sq_le hw ((measurable_wav_mul m).comp (measurable_id.sub_const b)) fun x => wav_abs _)) (sqrt_nonneg _))

theorem int3 (b : ℝ) (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) (m : ℕ) :
    Integrable fun x => u x * w x * wav (m * (x-b)) := by
  have h1 := mul_bdd_memLp hw ((measurable_wav_mul m).comp (measurable_id.sub_const b)) fun x => wav_abs _
  have : Integrable (fun x => u x * (w x * wav (m * (x-b)))) := hu.integrable_mul h1
  simpa only [mul_assoc] using this

theorem cell_wav (b : ℝ) (hm : 0 < m) (hδ : 0 < δ) (j : ℤ) : |∫ x in cell δ 0 j, wav (m * (x-b))| ≤ 1 / m := by
  rw [cell, ← intervalIntegral.integral_of_le (by nlinarith)]
  rw [intervalIntegral.integral_comp_sub_right (fun x => wav (m*x)) b]
  exact wav_interval hm _ _

def wave (b : ℝ) (v : ℝ → ℝ) (δ : ℝ) (m : ℕ) : ℝ :=
  ∫ x, v x * dev v δ x * wav (m * (x-b))

theorem sq_bound (M : LineSpline.Mod univ v C T) (hm : 0 < m)
    (ht : 1/(m:ℝ) ≤ T) (b : ℝ) :
    |∫ x, v x * v x * wav (m * (x-b))| ≤ 2 * √(2*C*(1/m)) * √(∫ x, v x ^ 2) := by
  rw [change_var v v wav m b]
  have h1 := (sq_wave hm (mod_shift M b).sq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ((mod_shift M b).var (Or.inl rfl) (by positivity) ht))
      two_pos.le) (sqrt_nonneg _))
  rw [shift_sq] at h1
  exact h1

variable (M : LineSpline.Mod univ v C 1) (hδ : 0 < δ) (h1 : δ ≤ 1) (hm : 0 < m)
include M hδ h1 hm
/-- **For every m.** -/
theorem wave_uniform (b : ℝ) (hmδ : 1 / m ≤ δ) :
    |wave b v δ m| ≤ 2 * √(2 * C * (1 / m)) * √(∫ x, v x ^ 2) + C * δ := by
  have hh : (0:ℝ) < 1 / m := by positivity
  have hv := M.sq
  have ha := memLp_avg (a := 0) hδ hv
  have hd := dev_memLp hδ hv
  have M' := M.step (Or.inl rfl) hδ h1
  have b1 := sq_bound M hm (hmδ.trans h1) b
  have b2 := (sq_bound M' hm hmδ b).trans
    (mul_le_mul_of_nonneg_left (avg_norm hδ hv) (by positivity))
  have b3 := (cs3 b hd hd m).trans_eq (mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _))
  have b4 := b3.trans (M.var (Or.inl rfl) hδ h1)
  have e : wave b v δ m = ((∫ x, v x * v x * wav (m * (x-b))) - (∫ x, avg v δ 0 x * avg v δ 0 x * wav (m * (x-b))) +
      ∫ x, dev v δ x * dev v δ x * wav (m * (x-b))) / 2 := by
    have i1 := int3 b hv hv m
    have i2 := int3 b ha ha m
    have i4 : Integrable fun x => v x * v x * wav (m * (x-b)) - avg v δ 0 x * avg v δ 0 x * wav (m * (x-b)) :=
      i1.sub i2
    rw [← integral_sub i1 i2, ← integral_add i4 (int3 b hd hd m), ← integral_div, wave]
    congr 1; ext x; simp only [dev]; ring
  have a1 := abs_le.mp b1
  have a2 := abs_le.mp b2
  have a3 := abs_le.mp b4
  rw [e, abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- **Step functions.** -/
theorem wave_step (b : ℝ) {G : ℤ → ℝ} (hd : MemLp (fun x => G (bin δ 0 x)) 2 volume) :
    |∫ x, v x * G (bin δ 0 x) * wav (m * (x-b))| ≤
      (√(2 * C * δ) + 1 / m / δ * √(∫ x, v x ^ 2)) * √(∫ x, G (bin δ 0 x) ^ 2) := by
  have hv := M.sq
  have ha := memLp_avg (a := 0) hδ hv
  have hr := dev_memLp hδ hv
  have e : ∫ x, v x * G (bin δ 0 x) * wav (m * (x-b)) = (∫ x, dev v δ x * G (bin δ 0 x) * wav (m * (x-b))) +
      ∫ x, avg v δ 0 x * G (bin δ 0 x) * wav (m * (x-b)) := by
    rw [← integral_add (int3 b hr hd m) (int3 b ha hd m)]
    congr 1; ext x; simp only [dev]; ring
  have b1 := (cs3 b hr hd m).trans (mul_le_mul_of_nonneg_right (dev_norm M (Or.inl rfl) hδ h1) (sqrt_nonneg _))
  have b2 : |∫ x, avg v δ 0 x * G (bin δ 0 x) * wav (m * (x-b))| ≤
      1 / m / δ * (√(∫ x, avg v δ 0 x ^ 2) * √(∫ x, G (bin δ 0 x) ^ 2)) := by
    refine sum_cs (by positivity) (hasSum_cells (a := 0) hδ (int3 b ha hd m))
      (hasSum_cells (a := 0) hδ ha.integrable_sq) (hasSum_cells (a := 0) hδ hd.integrable_sq)
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun _ => integral_nonneg fun _ => sq_nonneg _)
      fun j => ?_
    simp only [avg]
    set p := mass v δ 0 j / δ with hp
    rw [setIntegral_step hδ fun j x => mass v δ 0 j / δ * G j * wav (m * (x-b)), integral_const_mul,
      setIntegral_step hδ fun j x => (mass v δ 0 j / δ) ^ 2, setIntegral_step hδ fun j x => G j ^ 2,
      setIntegral_const_cell hδ, setIntegral_const_cell hδ, ← sqrt_mul (by positivity), ← hp,
      show δ * p ^ 2 * (δ * G j ^ 2) = (δ * (p * G j)) ^ 2 by ring, sqrt_sq_eq_abs, abs_mul, abs_mul δ,
      abs_of_pos hδ]
    calc _ ≤ |p * G j| * (1 / m) := mul_le_mul_of_nonneg_left (cell_wav b hm hδ j) (abs_nonneg _)
      _ = _ := by field_simp
  have b3 : 1 / (m:ℝ) / δ * (√(∫ x, avg v δ 0 x ^ 2) * √(∫ x, G (bin δ 0 x) ^ 2)) ≤
      1 / m / δ * (√(∫ x, v x ^ 2) * √(∫ x, G (bin δ 0 x) ^ 2)) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (avg_norm hδ hv) (sqrt_nonneg _))
      (by positivity)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add b1 (b2.trans b3)).trans_eq ?_)
  ring

end Moving
end Phases
end OracleCount.RegularSecond.Aggregate
