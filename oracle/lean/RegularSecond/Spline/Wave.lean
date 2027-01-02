module

public import RegularSecond.Spline.Osc
public import RegularSecond.Noise.Compare

/-! # Bounds for $R(m)$: for all m, and off a few grids -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {u v w : ℝ → ℝ} {A C : ℝ} {m j J K : ℕ}

theorem int_wav (hm : 0 < m) : ∫ x, wav (m * x) ∂unitVol = 0 := by
  rw [← sum_ucell hm (l2_int (wav_memLp m))]
  exact Finset.sum_eq_zero fun j _ => wav_cell_zero hm j

theorem coarse_sq (h : Slope v A C) (hJ : 0 < J) :
    ∑ j ∈ Finset.range J, (J * rise v J j) ^ 2 ≤ J * A := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have h1 := av_sq_le hJ (slope_memLp h.toSlopeL2)
  rw [slope_energy h.toSlopeL2] at h1
  have h2 := int_tag hJ fun j => (J * rise v J j) ^ 2
  have h3 : (∑ j ∈ Finset.range J, (J * rise v J j) ^ 2) / J ≤ A := h2 ▸ h1
  rwa [div_le_iff₀ hJ', mul_comm] at h3

theorem sq_wave_coarse (h : Slope v A C) (hm : 0 < m) (hJ : 0 < J) :
    |∫ x, av J v x * av J v x * wav (m * x) ∂unitVol| ≤ 1 / m * (√C * (2 * √(J * A))) := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hsq := coarse_sq h hJ
  set p : ℕ → ℝ := fun j => J * rise v J j with hp
  set ρ : ℕ → ℝ := fun j => rise (fun x => wav (m * x)) J j
  set B : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, ρ j
  have e : ∫ x, av J v x * av J v x * wav (m * x) ∂unitVol = ∑ j ∈ Finset.range J, p j ^ 2 * ρ j := by
    have := int_tag_mul hJ (fun j => p j ^ 2) (wav_memLp m)
    refine Eq.trans ?_ this
    congr 1; ext x; simp only [av, hp]; ring
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  have hBJ : B (N + 1) = 0 := by
    have := sum_ucell hJ (l2_int (wav_memLp m))
    rw [int_wav hm] at this; exact this
  have e2 : ∑ j ∈ Finset.range (N + 1), p j ^ 2 * ρ j =
      -∑ j ∈ Finset.range N, (p (j + 1) ^ 2 - p j ^ 2) * B (j + 1) := by
    have := Noise.parts (fun j => p j ^ 2) B N
    rw [hBJ, show B 0 = 0 by simp [B]] at this
    rw [mul_zero, mul_zero, sub_zero, zero_sub] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [B, Finset.sum_range_succ]; ring
  rw [e, e2, abs_neg]
  have h1 : ∑ j ∈ Finset.range N, (p (j + 1) - p j) ^ 2 ≤ C := by
    have := h.sum_rise hJ 1
    rw [Nat.succ_sub_one] at this
    calc _ = ((N.succ:ℕ):ℝ) ^ 2 * ∑ j ∈ Finset.range N, (rise v N.succ (j + 1) - rise v N.succ j) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [hp]; ring
      _ ≤ ((N.succ:ℕ):ℝ) ^ 2 * (C * (1:ℕ) / ((N.succ:ℕ):ℝ) ^ 2) := by gcongr
      _ = C := by rw [Nat.cast_one]; field_simp
  have h2 : ∑ j ∈ Finset.range N, (p (j + 1) + p j) ^ 2 ≤ 4 * (N.succ * A) := by
    have a1 : ∑ j ∈ Finset.range N, p (j + 1) ^ 2 ≤ ∑ j ∈ Finset.range (N + 1), p j ^ 2 := by
      rw [Finset.sum_range_succ' _ N]; linarith [sq_nonneg (p 0)]
    have a2 : ∑ j ∈ Finset.range N, p j ^ 2 ≤ ∑ j ∈ Finset.range (N + 1), p j ^ 2 := by
      rw [Finset.sum_range_succ _ N]; linarith [sq_nonneg (p N)]
    calc _ ≤ ∑ j ∈ Finset.range N, (2 * p (j + 1) ^ 2 + 2 * p j ^ 2) :=
          Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (p (j + 1) - p j)]
      _ = 2 * ∑ j ∈ Finset.range N, p (j + 1) ^ 2 + 2 * ∑ j ∈ Finset.range N, p j ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by linarith
  calc _ ≤ ∑ j ∈ Finset.range N, 1 / (m:ℝ) * (|p (j + 1) - p j| * |p (j + 1) + p j|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [show p (j + 1) ^ 2 - p j ^ 2 = (p (j + 1) - p j) * (p (j + 1) + p j) by
          ring, abs_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (sum_rise_wav hm _ _) (by positivity)
    _ = 1 / (m:ℝ) * ∑ j ∈ Finset.range N, |p (j + 1) - p j| * |p (j + 1) + p j| := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        have h3 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) (fun j => |p (j + 1) - p j|)
          fun j => |p (j + 1) + p j|
        simp only [sq_abs] at h3
        have h4 : √(4 * (N.succ * A)) = 2 * √(N.succ * A) := by
          rw [sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
        rw [← h4]
        gcongr
        exact h3.trans (by gcongr)

/-- **For all m.** -/
theorem wave_uniform (h : Slope v A C) (hm : 0 < m) (hJ : 0 < J) :
    |wave v J m| ≤ √(C / m) * √A + 1 / m * (√C * √(J * A)) + C / J := by
  have hv := slope_memLp h.toSlopeL2
  have ha := av_memLp hJ v
  have hr : MemLp (fun x => v x - av J v x) 2 unitVol := hv.sub ha
  have h1 := sq_wave_own h hm
  have h2 := sq_wave_coarse h hm hJ
  have h3 := cs3 hr hr m
  rw [mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h3
  replace h3 := h3.trans (slope_var h hJ)
  have hC : 0 ≤ C / J := div_nonneg h.pos (Nat.cast_nonneg _)
  have e : wave v J m = (∫ x, v x * v x * wav (m * x) ∂unitVol) / 2 -
      (∫ x, av J v x * av J v x * wav (m * x) ∂unitVol) / 2 +
      (∫ x, (v x - av J v x) * (v x - av J v x) * wav (m * x) ∂unitVol) / 2 := by
    have i1 := (int3 hv hv m).div_const 2
    have i2 := (int3 ha ha m).div_const 2
    have i3 := (int3 hr hr m).div_const 2
    have i4 : Integrable (fun x => v x * v x * wav (m * x) / 2 -
      av J v x * av J v x * wav (m * x) / 2) unitVol := i1.sub i2
    rw [← integral_div, ← integral_div, ← integral_div, ← integral_sub i1 i2, ← integral_add i4 i3,
      wave]
    congr 1; ext x; ring
  rw [e]
  have b1 := abs_le.mp h1
  have b2 := abs_le.mp h2
  have b3 := abs_le.mp h3
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- **Off few m.** Among any positive integers, R is large for at most KAC/(Jt²) of them. -/
theorem wave_few (h : Slope v A C) (hJ : 0 < J) (hK : 0 < K) {t : ℝ} (ht : 0 < t) (S : Finset ℕ)
    (hS : ∀ m ∈ S, 0 < m ∧ √(C / K) * √(C / J) + t < |wave v J m|) :
    (S.card : ℝ) ≤ K * A * (C / J) / t ^ 2 := by
  have hv := slope_memLp h.toSlopeL2
  have ha := av_memLp hK v
  have hr : MemLp (fun x => v x - av J v x) 2 unitVol := hv.sub (av_memLp hJ v)
  have hr' : MemLp (fun x => v x - av K v x) 2 unitVol := hv.sub ha
  set r := fun x => v x - av J v x with hrdef
  have hb (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : av K v x ^ 2 ≤ K * A := by
    have := av_sup hK hv hx; rwa [slope_energy h.toSlopeL2] at this
  have hKA : 0 ≤ K * A := mul_nonneg (Nat.cast_nonneg _) h.energy_nonneg
  have hψ : MemLp (fun x => av K v x * r x) 2 unitVol := by
    refine (hr.const_mul √(K * A)).mono (ha.aestronglyMeasurable.mul hr.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le_sqrt (hb x hx)) (norm_nonneg _)
  have hψ2 : ∫ x, (av K v x * r x) ^ 2 ∂unitVol ≤ K * A * (C / J) := by
    calc _ ≤ ∫ x, K * A * r x ^ 2 ∂unitVol := by
          refine integral_mono_ae hψ.integrable_sq (hr.integrable_sq.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hb x hx) (sq_nonneg _)
      _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (slope_var h hJ) hKA
  have key (m : ℕ) (hm : m ∈ S) : t ^ 2 ≤ (∫ x, av K v x * r x * wav (m * x) ∂unitVol) ^ 2 := by
    have e : wave v J m = (∫ x, (v x - av K v x) * r x * wav (m * x) ∂unitVol) +
        ∫ x, av K v x * r x * wav (m * x) ∂unitVol := by
      rw [← integral_add (int3 hr' hr m) (int3 ha hr m), wave]
      congr 1; ext x; simp only [hrdef]; ring
    have h1 := (cs3 hr' hr m).trans (mul_le_mul (sqrt_le_sqrt (slope_var h hK))
      (sqrt_le_sqrt (slope_var h hJ)) (sqrt_nonneg _) (sqrt_nonneg _))
    have h2 := (hS m hm).2
    rw [e] at h2
    have h3 := abs_add_le (∫ x, (v x - av K v x) * r x * wav (m * x) ∂unitVol)
      (∫ x, av K v x * r x * wav (m * x) ∂unitVol)
    rw [← sq_abs (∫ x, av K v x * r x * wav (m * x) ∂unitVol)]
    exact pow_le_pow_left₀ ht.le (by linarith) 2
  rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul]
  exact (Finset.card_nsmul_le_sum S _ _ key).trans
    ((wave_sum hψ S fun m hm => (hS m hm).1).trans hψ2)

end OracleCount.RegularSecond.Spline
