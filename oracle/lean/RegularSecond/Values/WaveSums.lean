module

public import RegularSecond.Values.Steps

/-! # A wave with N/2 periods: its bin averages -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values

variable {h k : ℝ → ℝ} {m n N : ℕ}

/-- b sin(πNx) -/
def wave (b : ℝ) (N : ℕ) (x : ℝ) : ℝ := b * sin (π * N * x)

/-- Its slope. -/
def waveSlope (b : ℝ) (N : ℕ) (x : ℝ) : ℝ := b * (π * N) * cos (π * N * x)

theorem wave_hasDeriv (b : ℝ) (N : ℕ) (x : ℝ) : HasDerivAt (wave b N) (waveSlope b N x) x := by
  have h1 : HasDerivAt (fun x : ℝ => π * N * x) (π * N) x := by
    simpa using (hasDerivAt_id x).const_mul (π * N)
  have := (h1.sin).const_mul b
  exact this.congr_deriv (by rw [waveSlope]; ring)

theorem continuous_wave (b : ℝ) (N : ℕ) : Continuous (wave b N) := by unfold wave; fun_prop

theorem prim_wave (b : ℝ) (N : ℕ) (x : ℝ) : prim (waveSlope b N) x = wave b N x := by
  rw [prim, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => wave_hasDeriv b N y)
    (Continuous.intervalIntegrable (by unfold waveSlope; fun_prop) _ _)]
  simp [wave]

theorem wave_bin (b : ℝ) (hN : 0 < N) (hm : 0 < m) (j : ℕ) : ∫ x in ucell m j, wave b N x =
    b / (π * N) * (cos (π * N / m * j) - cos (π * N / m * (j + 1))) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hle : (j:ℝ) / m ≤ (j + 1) / m := by gcongr; linarith
  have hd (x : ℝ) : HasDerivAt (fun x => -(b / (π * N)) * cos (π * N * x)) (wave b N x) x := by
    have h1 : HasDerivAt (fun x : ℝ => π * N * x) (π * N) x := by
      simpa using (hasDerivAt_id x).const_mul (π * N)
    refine ((h1.cos).const_mul _).congr_deriv ?_
    rw [wave]; field_simp
  rw [ucell_eq, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((continuous_wave b N).intervalIntegrable _ _),
    show π * N * ((j:ℝ) / m) = π * N / m * j by ring,
    show π * N * (((j:ℝ) + 1) / m) = π * N / m * (j + 1) by ring]
  ring

theorem cos_step (t : ℝ) (j : ℕ) : cos (t * j) - cos (t * (j + 1)) =
    2 * sin (t / 2) * sin (t * (j + 1 / 2)) := by
  rw [cos_sub_cos, show (t * j + t * (j + 1)) / 2 = t * (j + 1 / 2) by ring,
    show (t * j - t * (j + 1)) / 2 = -(t / 2) by ring, sin_neg]; ring

theorem sin_step (t : ℝ) (j : ℕ) : sin (t * (j + 1)) - sin (t * j) =
    2 * sin (t / 2) * cos (t * (j + 1 / 2)) := by
  rw [sin_sub_sin, show (t * (j + 1) + t * j) / 2 = t * (j + 1 / 2) by ring,
    show (t * (j + 1) - t * j) / 2 = t / 2 by ring]

/-- At m = N the averages alternate. -/
theorem proj_wave_self (b : ℝ) (hN : 0 < N) : proj (wave b N) N = 4 * b ^ 2 / π ^ 2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e (j : ℕ) : (∫ x in ucell N j, wave b N x) ^ 2 = 4 * b ^ 2 / (π * N) ^ 2 := by
    rw [wave_bin b hN hN, mul_div_assoc, div_self hN'.ne', mul_one, cos_step]
    have h1 : sin (π / 2) = 1 := sin_pi_div_two
    have h2 : sin (π * (j + 1 / 2)) ^ 2 = 1 := by
      rw [show π * ((j:ℝ) + 1 / 2) = j * π + π / 2 by ring, sin_add_pi_div_two]
      have := cos_nat_mul_pi j
      rw [this, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h1, mul_pow, mul_pow, h2]; ring
  rw [proj, Finset.sum_congr rfl fun j _ => e j]
  simp; field_simp

theorem sum_cos_zero (t : ℝ) (m : ℕ) (h0 : sin t ≠ 0) (h1 : sin (2 * t * m) = 0) :
    ∑ j ∈ Finset.range m, cos (2 * t * (j + 1 / 2)) = 0 := by
  have h2 : ∑ j ∈ Finset.range m, (sin (2 * t * ((j + 1 : ℕ) : ℝ)) - sin (2 * t * j)) = 0 := by
    rw [Finset.sum_range_sub fun j : ℕ => sin (2 * t * j), h1]; simp
  have h3 : 2 * sin t * ∑ j ∈ Finset.range m, cos (2 * t * (j + 1 / 2)) = 0 := by
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [sin_step, show 2 * t / 2 = t by ring]
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (by linarith) h0
  · exact h

/-- For all other m in the window they are smaller by half. -/
theorem proj_wave_le (b : ℝ) (hN : 0 < N) (hw : Win N m) (hne : m ≠ N) :
    proj (wave b N) m ≤ 121 / 50 * b ^ 2 / π ^ 2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hm' : (0:ℝ) < m := by exact_mod_cast hw.1
  obtain ⟨w1, w2⟩ := hw.bounds
  set t := π * N / m with ht
  have hs : sin t ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := sin_eq_zero_iff.mp h0
    have h1 : (z:ℝ) * m = N := by
      have : (z:ℝ) * π * m = π * N := by rw [hz, ht]; field_simp
      have h2 : π * ((z:ℝ) * m) = π * N := by linarith
      exact mul_left_cancel₀ pi_ne_zero h2
    have z1 : (0:ℝ) < z := by
      by_contra hc
      have : (z:ℝ) * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hm'.le
      linarith
    have z2 : (z:ℝ) < 2 := by
      by_contra hc
      have : 2 * (m:ℝ) ≤ z * m := by gcongr; exact not_lt.mp hc
      linarith
    have z3 : 0 < z := by exact_mod_cast z1
    have z4 : z < 2 := by exact_mod_cast z2
    have z5 : z = 1 := by omega
    rw [z5] at h1
    exact hne (by exact_mod_cast (by simpa using h1 : (m:ℝ) = N))
  have h1 : sin (2 * t * m) = 0 := by
    rw [show 2 * t * m = ((2 * N : ℕ) : ℝ) * π by rw [ht]; push_cast; field_simp]
    exact sin_nat_mul_pi _
  have h2 := sum_cos_zero t m hs h1
  have e (j : ℕ) : (∫ x in ucell m j, wave b N x) ^ 2 =
      (b / (π * N)) ^ 2 * (2 * sin (t / 2) ^ 2) * (1 - cos (2 * t * (j + 1 / 2))) := by
    rw [wave_bin b hN hw.1, cos_step, show 2 * t * ((j:ℝ) + 1 / 2) = 2 * (t * (j + 1 / 2)) by ring,
      cos_two_mul, mul_pow, mul_pow, mul_pow, sin_sq (t * (j + 1 / 2))]
    ring
  rw [proj, Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, Finset.sum_sub_distrib, h2]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sub_zero]
  have h3 : sin (t / 2) ^ 2 ≤ 1 := sin_sq_le_one _
  calc _ ≤ m * ((b / (π * N)) ^ 2 * (2 * 1) * m) := by gcongr
    _ = 2 * b ^ 2 / π ^ 2 * (m / N) ^ 2 := by field_simp
    _ ≤ 2 * b ^ 2 / π ^ 2 * (11 / 10) ^ 2 := by
      gcongr ?_ * ?_ ^ 2; rw [div_le_iff₀ hN']; exact w2
    _ = _ := by ring

/-- Summation by parts. -/
theorem abel_bound {a t : ℕ → ℝ} {H D : ℝ} (ht : ∀ j, |t j| ≤ 1) (m : ℕ)
    (h0 : |a 0| ≤ H) (h1 : |a m| ≤ H) (hD : ∀ j, |a (j + 1) - a j| ≤ D) :
    |∑ j ∈ Finset.range m, a j * (t (j + 1) - t j)| ≤ 2 * H + m * D := by
  have e (p : ℕ) : ∑ j ∈ Finset.range p, a j * (t (j + 1) - t j) = a p * t p - a 0 * t 0 -
      ∑ j ∈ Finset.range p, (a (j + 1) - a j) * t (j + 1) := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have k (x : ℝ) (j : ℕ) : |x * t j| ≤ |x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ht j)
  have h2 : |∑ j ∈ Finset.range m, (a (j + 1) - a j) * t (j + 1)| ≤ m * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
      (k _ _).trans (hD j)).trans (le_of_eq ?_))
    simp
  rw [e]
  refine (abs_sub _ _).trans ?_
  have := (abs_sub (a m * t m) (a 0 * t 0)).trans (add_le_add ((k _ _).trans h1) ((k _ _).trans h0))
  linarith

/-- The moments of the wave in the bins. -/
theorem wave_moment (b : ℝ) (N : ℕ) (hm : 0 < m) : ∃ J : ℝ, |J| ≤ 1 / (2 * m ^ 2) ∧
    ∀ i : ℕ, ∫ x in ucell m i, (x - (i + 1 / 2) / m) * wave b N x =
      b * cos (π * N / m * (i + 1 / 2)) * J := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set d := 1 / (2 * (m:ℝ)) with hd
  have d0 : 0 < d := by positivity
  refine ⟨∫ s in (-d)..d, s * sin (π * N * s), ?_, fun i => ?_⟩
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -d) (b := d)
      (f := fun s => s * sin (π * N * s)) (C := d) fun s hs => by
        rw [uIoc_of_le (by linarith)] at hs
        rw [Real.norm_eq_abs, abs_mul]
        calc _ ≤ d * 1 := by
              gcongr
              · exact abs_le.mpr ⟨hs.1.le, hs.2⟩
              · exact abs_sin_le_one _
          _ = d := mul_one d
    rw [Real.norm_eq_abs, show d - -d = 2 * d by ring, abs_of_pos (by positivity : 0 < 2 * d)] at this
    refine this.trans (le_of_eq ?_)
    rw [hd]; field_simp
  · set c := ((i:ℝ) + 1 / 2) / m with hc
    have hle : (i:ℝ) / m ≤ (i + 1) / m := by gcongr; linarith
    have e1 : (i:ℝ) / m - c = -d := by rw [hc, hd]; field_simp; ring
    have e2 : ((i:ℝ) + 1) / m - c = d := by rw [hc, hd]; field_simp; ring
    have h0 : ∫ s in (-d)..d, s * cos (π * N * s) = 0 := by
      have := intervalIntegral.integral_comp_neg (a := -d) (b := d) fun s => s * cos (π * N * s)
      simp only [neg_neg, mul_neg, cos_neg, neg_mul, intervalIntegral.integral_neg] at this
      linarith
    have h1 : ∫ x in ((i:ℝ) / m)..((i + 1) / m), (x - c) * wave b N x =
        ∫ s in (-d)..d, s * wave b N (s + c) := by
      rw [← e1, ← e2, ← intervalIntegral.integral_comp_sub_right (fun s => s * wave b N (s + c)) c]
      simp
    have i1 : IntervalIntegrable (fun s => s * sin (π * N * s)) volume (-d) d :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun s => s * cos (π * N * s)) volume (-d) d :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [ucell_eq, ← intervalIntegral.integral_of_le hle, h1]
    calc _ = ∫ s in (-d)..d, (b * cos (π * N * c) * (s * sin (π * N * s)) +
          b * sin (π * N * c) * (s * cos (π * N * s))) := by
          congr 1; ext s; rw [wave, mul_add, sin_add]; ring
      _ = _ := by
        rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0, mul_zero,
          add_zero, show π * N / m * ((i:ℝ) + 1 / 2) = π * N * c by rw [hc]; ring]

end OracleCount.RegularSecond.Values
