module

public import TautString.Local
public import SharpRisk.Average
public import Count.Energy

/-! # The modulus of continuity of an H¹ density

With Φ(x) = ∫_0^x f'² (0 outside [0,1]) the function f moves by at most √(h(Φ(x+h)-Φ(x-h))) on
[x-h, x+h]. This bound is o(√h) uniformly, it is h√2|f'(x)|(1+o(1)) almost everywhere, and the
integrals of its square over h² converge. So no maximal function is needed in Lemma 5. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {x h : ℝ}

/-- The slope of f on [0,1], and 0 outside. -/
def slopeIn (f : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (deriv f)

/-- Φ(x) = ∫_0^x f'². -/
def energy (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, slopeIn f t ^ 2

/-- Φ(x+h) - Φ(x-h). -/
def winEnergy (f : ℝ → ℝ) (h x : ℝ) : ℝ := energy f (x+h) - energy f (x-h)

/-- The bound for the movement of f on [x-h, x+h]. -/
def modulus (f : ℝ → ℝ) (h x : ℝ) : ℝ := √(h * winEnergy f h x)

section
variable (hf : H1Density f)
include hf

theorem slopeIn_int (a b : ℝ) : IntervalIntegrable (fun t => slopeIn f t ^ 2) volume a b :=
  hf.dens.sq a b

theorem energy_cont : Continuous (energy f) :=
  intervalIntegral.continuous_primitive (slopeIn_int hf) 0

theorem energy_sub (a b : ℝ) : energy f b - energy f a = ∫ t in a..b, slopeIn f t ^ 2 :=
  intervalIntegral.integral_interval_sub_left (slopeIn_int hf _ _) (slopeIn_int hf _ _)

theorem energy_mono : Monotone (energy f) := fun a b hab => by
  rw [← sub_nonneg, energy_sub hf]
  exact intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _

theorem winEnergy_nonneg (hh : 0 ≤ h) : 0 ≤ winEnergy f h x :=
  sub_nonneg.mpr (energy_mono hf (by linarith))

theorem modulus_sq (hh : 0 ≤ h) : modulus f h x ^ 2 = h * winEnergy f h x :=
  Real.sq_sqrt (mul_nonneg hh (winEnergy_nonneg hf hh))

theorem move_sq {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
    (f b - f a)^2 ≤ (b-a) * (energy f b - energy f a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have := integral_cauchy hab (hf.dens.int a b) (hf.dens.sq a b)
  rwa [← hf.dens.ftc, ext_eq ha, ext_eq hb, ← slopeIn, ← energy_sub hf] at this

/-- The bound holds. -/
theorem modulus_spec (hh : 0 ≤ h) : ∀ x ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, |s-x| ≤ h →
    |f s - f x| ≤ modulus f h x := by
  intro x hx s hs hsx
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  obtain ⟨h1, h2⟩ := abs_le.mp hsx
  have hm := energy_mono hf
  rcases le_total x s with h3 | h3
  · refine (move_sq hf hx hs h3).trans (mul_le_mul h2 ?_ (sub_nonneg.mpr (hm h3)) hh)
    exact sub_le_sub (hm (by linarith)) (hm (by linarith))
  · rw [← sq_abs, abs_sub_comm, sq_abs]
    refine (move_sq hf hs hx h3).trans (mul_le_mul (by linarith) ?_ (sub_nonneg.mpr (hm h3)) hh)
    exact sub_le_sub (hm (by linarith)) (hm (by linarith))

/-- Almost everywhere f and Φ have the derivatives f'(x) and f'(x)². -/
theorem deriv_ae : ∀ᵐ x ∂unitVol, x ∈ Ioo (0:ℝ) 1 ∧ HasDerivAt f (deriv f x) x ∧
    HasDerivAt (energy f) (deriv f x ^ 2) x := by
  have h1 := hf.ac.ae_differentiableAt
  have h2 := (slopeIn_int hf 0 1).ae_hasDerivAt_integral
  unfold unitVol
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h1, ae_restrict_of_ae h2,
    ae_restrict_of_ae (Measure.ae_ne volume 1)] with x hx h3 h4 hne
  have hx' : x ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx
  refine ⟨⟨hx.1, hx.2.lt_of_ne hne⟩, (h3 hx').hasDerivAt, ?_⟩
  have := h4 hx' 0 (by simp)
  rwa [slopeIn, indicator_of_mem hx] at this

/-- The bound is small uniformly. -/
theorem winEnergy_small {η : ℝ} (hη : 0 < η) : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1,
    winEnergy f h x ≤ η := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (energy_cont hf).continuousOn (s := Icc (-1:ℝ) 2)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min 1 (δ/2) by positivity)] with h hh x hx
  have h2 := hh.2.trans_le (min_le_left _ _)
  have h3 := hh.2.trans_le (min_le_right _ _)
  have := h1 (x+h) ⟨by linarith [hx.1, hh.1], by linarith [hx.2]⟩ (x-h)
    ⟨by linarith [hx.1], by linarith [hx.2, hh.1]⟩ (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hh.1])
  exact (le_abs_self _).trans this.le

omit hf in
/-- The scaled energy at a point. -/
theorem winEnergy_point {c : ℝ} (hd : HasDerivAt (energy f) c x) {w : ℕ → ℝ}
    (hw : Tendsto w atTop (𝓝 0)) (hw0 : ∀ᶠ n in atTop, 0 < w n) :
    Tendsto (fun n => winEnergy f (w n) x / w n) atTop (𝓝 (2*c)) := by
  have h1 := (straddle hd (l := fun n => x - w n) (r := fun n => x + w n)
    (hw0.mono fun n hn => ⟨by linarith, by linarith⟩)
    (by simpa using hw.const_sub x) (by simpa using hw.const_add x)).const_mul 2
  refine h1.congr' (hw0.mono fun n hn => ?_)
  beta_reduce
  rw [winEnergy, show x + w n - (x - w n) = 2*w n by ring]
  field_simp

theorem winEnergy_cont (h : ℝ) : Continuous (winEnergy f h) :=
  ((energy_cont hf).comp (by fun_prop)).sub ((energy_cont hf).comp (by fun_prop))

/-- The integrals of the scaled energy converge. -/
theorem winEnergy_integral {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0)) (hw0 : ∀ᶠ n in atTop, 0 < w n) :
    Tendsto (fun n => ∫ x, winEnergy f (w n) x / w n ∂unitVol) atTop
      (𝓝 (∫ x, 2*deriv f x ^ 2 ∂unitVol)) := by
  have hc := energy_cont hf
  let Ψ (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, energy f t
  have hΨ (x : ℝ) : HasDerivAt Ψ (energy f x) x := prim_deriv hc x
  have hΨs (a b : ℝ) : ∫ t in a..b, energy f t = Ψ b - Ψ a := (prim_sub hc a b).symm
  have key (c : ℝ) := (straddle (hΨ c) (l := fun n => c - w n) (r := fun n => c + w n)
    (hw0.mono fun n hn => ⟨by linarith, by linarith⟩)
    (by simpa using hw.const_sub c) (by simpa using hw.const_add c)).const_mul 2
  have h1 := (key 1).sub (key 0)
  have e1 : 2*energy f 1 - 2*energy f 0 = ∫ x, 2*deriv f x ^ 2 ∂unitVol := by
    rw [← mul_sub, energy_sub hf, integral_const_mul, unitVol,
      intervalIntegral.integral_of_le zero_le_one]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [slopeIn, indicator_of_mem hx]
  rw [e1] at h1
  refine h1.congr' (hw0.mono fun n hn => ?_)
  have e2 : ∫ x, winEnergy f (w n) x / w n ∂unitVol =
      ((Ψ (1 + w n) - Ψ (w n)) - (Ψ (1 - w n) - Ψ (0 - w n))) / w n := by
    rw [integral_div, unitVol, ← intervalIntegral.integral_of_le zero_le_one]
    have c1 : Continuous fun x => energy f (x + w n) := hc.comp (by fun_prop)
    have c2 : Continuous fun x => energy f (x - w n) := hc.comp (by fun_prop)
    unfold winEnergy
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_right (energy f),
      intervalIntegral.integral_comp_sub_right (energy f), hΨs, hΨs, zero_add]
  beta_reduce
  rw [e2, show 1 + w n - (1 - w n) = 2*w n by ring, show 0 + w n - (0 - w n) = 2*w n by ring,
    zero_add]
  field_simp; ring

end

end OracleCount.TautString
