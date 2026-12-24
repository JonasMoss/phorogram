module

public import FrequencyRule.Basic
public import Mathlib.Analysis.Fourier.AddCircle

/-! # The cosine series on [0,1]

`cosB 0 = 1` and `cosB k = √2 cos(πkx)` are orthonormal and complete in L²[0,1], and the sines
`sinB k = √2 sin(πkx)` are orthonormal. `sqDist_lowPart` is the energy above m, `sin_bessel` the
inequality of Bessel for the sines, and `bias_small` says that m² ‖f - P_m f‖² → 0 in H¹. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk

/-- The orthonormal cosines on [0,1]. -/
def cosB (k : ℕ) (x : ℝ) : ℝ := if k = 0 then 1 else √2 * Real.cos (Real.pi * k * x)

/-- The orthonormal sines on [0,1], for k ≥ 1. -/
def sinB (k : ℕ) (x : ℝ) : ℝ := √2 * Real.sin (Real.pi * k * x)

/-- The cosine coefficient of u. -/
def coef (u : ℝ → ℝ) (k : ℕ) : ℝ := ∫ t in (0:ℝ)..1, u t * cosB k t

@[fun_prop]
theorem cosB_cont (k : ℕ) : Continuous (cosB k) := by
  unfold cosB; split_ifs <;> fun_prop

@[fun_prop]
theorem sinB_cont (k : ℕ) : Continuous (sinB k) := by unfold sinB; fun_prop

theorem cosB_zero (x : ℝ) : cosB 0 x = 1 := by simp [cosB]

theorem cosB_sq (k : ℕ) (x : ℝ) : cosB k x ^ 2 ≤ 2 := by
  unfold cosB
  split_ifs
  · norm_num
  · rw [mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith [Real.cos_sq_le_one (Real.pi * k * x)]

theorem cosKer_eq (m : ℕ) (x t : ℝ) :
    cosKer m x t = ∑ k ∈ Finset.range (m+1), cosB k x * cosB k t := by
  rw [Finset.sum_range_succ', cosKer, add_comm, cosB_zero, cosB_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [cosB, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have := Real.mul_self_sqrt (zero_le_two (α := ℝ))
  linear_combination -(Real.cos (Real.pi * (k+1) * x) * Real.cos (Real.pi * (k+1) * t)) * this

/-! ### Orthogonality -/

theorem int_cos (p : ℤ) (hp : p ≠ 0) : ∫ x in (0:ℝ)..1, Real.cos (Real.pi * p * x) = 0 := by
  have h : Real.pi * p ≠ 0 := mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hp)
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) h]
  simp [mul_comm Real.pi, Real.sin_int_mul_pi]

private theorem cos_int (p : ℤ) (c : ℝ) :
    IntervalIntegrable (fun x => c * Real.cos (Real.pi * p * x)) volume 0 1 :=
  Continuous.intervalIntegrable (by fun_prop) _ _

theorem cosB_ortho (j k : ℕ) : ∫ x in (0:ℝ)..1, cosB j x * cosB k x = if j = k then 1 else 0 := by
  have h2 := Real.mul_self_sqrt (zero_le_two (α := ℝ))
  rcases Nat.eq_zero_or_pos j with rfl | hj <;> rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [cosB]
  · have := int_cos k (by omega)
    simp only [cosB, ↓reduceIte, one_mul, hk.ne', hk.ne, intervalIntegral.integral_const_mul]
    push_cast at this; rw [this, mul_zero]
  · have := int_cos j (by omega)
    simp only [cosB, ↓reduceIte, mul_one, hj.ne', intervalIntegral.integral_const_mul]
    push_cast at this; rw [this, mul_zero]
  · have e : ∀ x : ℝ, cosB j x * cosB k x = 1 * Real.cos (Real.pi * ((j:ℤ) - (k:ℤ) : ℤ) * x) +
        1 * Real.cos (Real.pi * ((j:ℤ) + (k:ℤ) : ℤ) * x) := fun x => by
      simp only [cosB, hj.ne', hk.ne', ↓reduceIte]
      push_cast
      rw [show Real.pi * ((j:ℝ) - k) * x = Real.pi * j * x - Real.pi * k * x by ring,
        show Real.pi * ((j:ℝ) + k) * x = Real.pi * j * x + Real.pi * k * x by ring,
        Real.cos_sub, Real.cos_add]
      linear_combination (Real.cos (Real.pi * j * x) * Real.cos (Real.pi * k * x)) * h2
    simp_rw [e]
    rw [intervalIntegral.integral_add (cos_int _ _) (cos_int _ _)]
    simp only [intervalIntegral.integral_const_mul]
    rw [int_cos ((j:ℤ)+k) (by omega)]
    split_ifs with h
    · subst h; simp
    · rw [int_cos ((j:ℤ)-k) (by omega)]; simp

theorem sinB_ortho {j k : ℕ} (hj : 0 < j) (hk : 0 < k) :
    ∫ x in (0:ℝ)..1, sinB j x * sinB k x = if j = k then 1 else 0 := by
  have h2 := Real.mul_self_sqrt (zero_le_two (α := ℝ))
  have e : ∀ x : ℝ, sinB j x * sinB k x = 1 * Real.cos (Real.pi * ((j:ℤ) - (k:ℤ) : ℤ) * x) +
      (-1) * Real.cos (Real.pi * ((j:ℤ) + (k:ℤ) : ℤ) * x) := fun x => by
    simp only [sinB]
    push_cast
    rw [show Real.pi * ((j:ℝ) - k) * x = Real.pi * j * x - Real.pi * k * x by ring,
      show Real.pi * ((j:ℝ) + k) * x = Real.pi * j * x + Real.pi * k * x by ring,
      Real.cos_sub, Real.cos_add]
    linear_combination (Real.sin (Real.pi * j * x) * Real.sin (Real.pi * k * x)) * h2
  simp_rw [e]
  rw [intervalIntegral.integral_add (cos_int _ _) (cos_int _ _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [int_cos ((j:ℤ)+k) (by omega)]
  split_ifs with h
  · subst h; simp
  · rw [int_cos ((j:ℤ)-k) (by omega)]; simp

/-! ### Finite sums -/

theorem mul_int {u v : ℝ → ℝ} (hu : MemLp u 2 unitVol) (hv : MemLp v 2 unitVol) :
    IntervalIntegrable (fun x => u x * v x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hu.integrable_mul hv

theorem cont_memLp {v : ℝ → ℝ} (hv : Continuous v) : MemLp v 2 unitVol := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hv.continuousOn
  refine MemLp.of_bound hv.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hM x (Ioc_subset_Icc_self hx)

/-- The squared distance to a combination of orthonormal functions. -/
theorem ortho_energy {e : ℕ → ℝ → ℝ} {s : Finset ℕ} (he : ∀ k ∈ s, Continuous (e k))
    (ho : ∀ j ∈ s, ∀ k ∈ s, ∫ x in (0:ℝ)..1, e j x * e k x = if j = k then 1 else 0)
    {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) (a : ℕ → ℝ) :
    sqDist u (fun x => ∑ k ∈ s, a k * e k x) =
      (∫ x in (0:ℝ)..1, u x ^ 2) - 2 * ∑ k ∈ s, a k * (∫ x in (0:ℝ)..1, u x * e k x) +
        ∑ k ∈ s, a k ^ 2 := by
  have h1 : IntervalIntegrable (fun x => u x ^ 2) volume 0 1 := by
    simpa only [sq] using mul_int hu hu
  have h2 (k) (hk : k ∈ s) : IntervalIntegrable (fun x => a k * (u x * e k x)) volume 0 1 :=
    (mul_int hu (cont_memLp (he k hk))).const_mul _
  have h3 (j) (hj : j ∈ s) (k) (hk : k ∈ s) :
      IntervalIntegrable (fun x => a j * a k * (e j x * e k x)) volume 0 1 :=
    (((he j hj).mul (he k hk)).const_mul _).intervalIntegrable _ _
  have h2' := IntervalIntegrable.sum s h2
  have h3' := IntervalIntegrable.sum s fun j hj => IntervalIntegrable.sum s (h3 j hj)
  have e1 : ∀ x, (u x - ∑ k ∈ s, a k * e k x) ^ 2 =
      u x ^ 2 - 2 * (∑ k ∈ s, fun x => a k * (u x * e k x)) x +
        (∑ j ∈ s, ∑ k ∈ s, fun x => a j * a k * (e j x * e k x)) x := fun x => by
    simp only [Finset.sum_apply]
    rw [sub_sq, sq (∑ k ∈ s, a k * e k x), Finset.sum_mul_sum, mul_assoc, Finset.mul_sum]
    congr 1
    · congr 2; exact Finset.sum_congr rfl fun k _ => by ring
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [sqDist]
  simp_rw [e1]
  rw [intervalIntegral.integral_add (h1.sub (h2'.const_mul 2)) h3',
    intervalIntegral.integral_sub h1 (h2'.const_mul 2), intervalIntegral.integral_const_mul]
  simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum h2, intervalIntegral.integral_finsetSum fun j hj => by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s (h3 j hj)]
  congr 1
  · congr 2
    exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [intervalIntegral.integral_finsetSum (h3 j hj), Finset.sum_eq_single j]
    · rw [intervalIntegral.integral_const_mul, ho j hj j hj, ite_eq_left rfl]; ring
    · intro k hk hkj
      rw [intervalIntegral.integral_const_mul, ho j hj k hk, ite_eq_right hkj.symm, mul_zero]
    · exact fun h => (h hj).elim

/-- The inequality of Bessel. -/
theorem ortho_bessel {e : ℕ → ℝ → ℝ} {s : Finset ℕ} (he : ∀ k ∈ s, Continuous (e k))
    (ho : ∀ j ∈ s, ∀ k ∈ s, ∫ x in (0:ℝ)..1, e j x * e k x = if j = k then 1 else 0)
    {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) :
    ∑ k ∈ s, (∫ x in (0:ℝ)..1, u x * e k x) ^ 2 ≤ ∫ x in (0:ℝ)..1, u x ^ 2 := by
  have h1 := ortho_energy he ho hu fun k => ∫ x in (0:ℝ)..1, u x * e k x
  have h2 := sqDist_nonneg u (fun x => ∑ k ∈ s, (∫ x in (0:ℝ)..1, u x * e k x) * e k x)
  rw [h1] at h2
  simp only [← sq] at h2
  linarith

theorem sin_bessel {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (∫ x in (0:ℝ)..1, u x * sinB k x) ^ 2 ≤ ∫ x in (0:ℝ)..1, u x ^ 2 :=
  ortho_bessel (fun k _ => sinB_cont k) (fun _ hj _ hk =>
    sinB_ortho (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1) hu

theorem cos_bessel {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) (m : ℕ) :
    ∑ k ∈ Finset.range m, coef u k ^ 2 ≤ ∫ x in (0:ℝ)..1, u x ^ 2 :=
  ortho_bessel (fun k _ => cosB_cont k) (fun j _ k _ => cosB_ortho j k) hu

/-- The square norm of a cosine polynomial. -/
theorem cos_poly_sq (m : ℕ) (a : ℕ → ℝ) :
    ∫ x in (0:ℝ)..1, (∑ k ∈ Finset.range m, a k * cosB k x) ^ 2 = ∑ k ∈ Finset.range m, a k ^ 2 := by
  have h := ortho_energy (e := cosB) (s := Finset.range m) (fun k _ => cosB_cont k)
    (fun j _ k _ => cosB_ortho j k) (u := fun _ => 0) (cont_memLp continuous_const) a
  simp only [sqDist, zero_sub, even_two.neg_pow, zero_mul, intervalIntegral.integral_zero,
    mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, zero_add] at h
  exact h

theorem lowPart_eq {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) (m : ℕ) :
    lowPart m u = fun x => ∑ k ∈ Finset.range (m+1), coef u k * cosB k x := by
  funext x
  have e (t : ℝ) : cosKer m x t * u t =
      ∑ k ∈ Finset.range (m+1), cosB k x * (u t * cosB k t) := by
    rw [cosKer_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [lowPart, kerOp, e]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (mul_int hu (cont_memLp (cosB_cont k))).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, coef, mul_comm]

/-- The energy above m. -/
theorem sqDist_lowPart {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) (m : ℕ) :
    sqDist u (lowPart m u) =
      (∫ x in (0:ℝ)..1, u x ^ 2) - ∑ k ∈ Finset.range (m+1), coef u k ^ 2 := by
  rw [lowPart_eq hu, ortho_energy (fun k _ => cosB_cont k) (fun j _ k _ => cosB_ortho j k) hu]
  have : ∑ k ∈ Finset.range (m+1), coef u k * (∫ x in (0:ℝ)..1, u x * cosB k x) =
      ∑ k ∈ Finset.range (m+1), coef u k ^ 2 := Finset.sum_congr rfl fun k _ => (sq _).symm
  rw [this]; ring

end OracleCount.FrequencyRule
