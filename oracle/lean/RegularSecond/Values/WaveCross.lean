module

public import RegularSecond.Values.WaveSums

/-! # The product of a wave with a density -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values

variable {h k : ℝ → ℝ} {m n N : ℕ}

/-- **The product of a wave with a density nearly vanishes.** -/
theorem cross_wave (H : Good h) : ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ) (N m : ℕ), 0 ≤ b → 0 < N → Win N m →
    |cross (dens h) (wave b N) m| ≤ C * (b / N ^ 2) := by
  obtain ⟨L, hL0, hL⟩ := H.lip
  set B := |h 0| + 2 * L with hBd
  have hB : 0 ≤ B := by positivity
  refine ⟨2 * (B + 2 * L) + 1, by positivity, fun b N m hb hN hw => ?_⟩
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hm := hw.1
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨w1, w2⟩ := hw.bounds
  obtain ⟨J, hJ, hJ2⟩ := wave_moment b N hm
  set t := π * N / m with ht
  let c : ℕ → ℝ := fun j => ((j:ℝ) + 1 / 2) / m
  have hs : 1 / 2 ≤ sin (t / 2) := by
    have h1 : |t / 2 - π / 2| ≤ 1 := by
      have e : t / 2 - π / 2 = π / 2 * ((N - m) / m) := by rw [ht]; field_simp
      have h2 : |(N:ℝ) - m| ≤ N / 10 := by rw [abs_sub_comm]; linarith [hw.2]
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < π / 2), abs_div, abs_of_pos hm']
      have k1 : |(N:ℝ) - m| / m ≤ 1 / 9 := by rw [div_le_iff₀ hm']; linarith
      have k2 : 0 ≤ |(N:ℝ) - m| / m := by positivity
      nlinarith [pi_lt_four, pi_pos]
    have h2 := one_sub_sq_div_two_le_cos (x := t / 2 - π / 2)
    rw [cos_sub_pi_div_two] at h2
    have h3 : (t / 2 - π / 2) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    linarith
  have h1 : |∑ j ∈ Finset.range m, h (c j) * (sin (t * ((j + 1 : ℕ) : ℝ)) - sin (t * j))| ≤
      2 * B + m * (L / m) := by
    refine abel_bound (a := fun j => h (c j)) (t := fun j => sin (t * j))
      (fun j => abs_sin_le_one _) m ?_ ?_ fun j => ?_
    · have k1 := hL (c 0) 0
      have k2 : |c 0 - 0| ≤ 1 := by
        simp only [c, sub_zero, Nat.cast_zero, zero_add]
        rw [abs_of_pos (by positivity), div_le_one hm']
        have : (1:ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have k3 := abs_sub_abs_le_abs_sub (h (c 0)) (h 0)
      nlinarith
    · have k1 := hL (c m) 0
      have k2 : |c m - 0| ≤ 2 := by
        simp only [c, sub_zero]
        rw [abs_of_pos (by positivity), div_le_iff₀ hm']
        have : (1:ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have k3 := abs_sub_abs_le_abs_sub (h (c m)) (h 0)
      nlinarith
    · refine (hL _ _).trans (le_of_eq ?_)
      have : c (j + 1) - c j = 1 / m := by simp only [c]; push_cast; field_simp; ring
      rw [this, abs_of_pos (by positivity)]; ring
  have h2 : |∑ j ∈ Finset.range m, h (c j) * cos (t * (j + 1 / 2))| ≤ 2 * B + L := by
    have e : ∑ j ∈ Finset.range m, h (c j) * (sin (t * ((j + 1 : ℕ) : ℝ)) - sin (t * j)) =
        2 * sin (t / 2) * ∑ j ∈ Finset.range m, h (c j) * cos (t * (j + 1 / 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; rw [sin_step]; ring
    rw [e, abs_mul, abs_of_pos (by linarith), mul_div_cancel₀ L hm'.ne'] at h1
    refine le_trans ?_ h1
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  have cw := continuous_wave b N
  have cD : ContinuousOn (dens h) (Icc 0 1) := H.unitH1.continuousOn
  have h3 : |cross (dens h) (wave b N) m - ∑ j ∈ Finset.range m,
      h (c j) * (b * cos (t * (j + 1 / 2)) * J)| ≤ L * b / m ^ 2 := by
    rw [cross, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ j ∈ Finset.range m, L * b / m ^ 2 / m := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          have hj' := Finset.mem_range.mp hj
          have hS := (ucell_subset hm hj').trans Ioc_subset_Icc_self
          have i1 : IntegrableOn (fun x => (dens h x - m * pr (dens h) m j) * wave b N x) (ucell m j) :=
            ((cD.sub continuousOn_const).mul cw.continuousOn).integrableOn_Icc.mono_set hS
          have i2 : IntegrableOn (fun x => (x - ((j:ℝ) + 1 / 2) / m) * wave b N x) (ucell m j) :=
            (Continuous.integrableOn_Icc (by fun_prop) (a := 0) (b := 1)).mono_set hS
          rw [← hJ2 j, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
          refine abs_ucell_le hm j fun x hx => ?_
          rw [show (dens h x - m * pr (dens h) m j) * wave b N x -
            h (c j) * ((x - ((j:ℝ) + 1 / 2) / m) * wave b N x) = (dens h x - m * pr (dens h) m j -
              h (((j:ℝ) + 1 / 2) / m) * (x - ((j:ℝ) + 1 / 2) / m)) * wave b N x by
                simp only [c]; ring, abs_mul]
          have k1 := near_line H hL0 hL hm hj' hx
          have k2 : |wave b N x| ≤ b := by
            rw [wave, abs_mul, abs_of_nonneg hb]
            exact mul_le_of_le_one_right hb (abs_sin_le_one _)
          calc _ ≤ L / m ^ 2 * b := by gcongr
            _ = _ := by ring
      _ = _ := by simp; field_simp
  have h4 : |∑ j ∈ Finset.range m, h (c j) * (b * cos (t * (j + 1 / 2)) * J)| ≤
      (2 * B + L) * (b * (1 / (2 * m ^ 2))) := by
    have e : ∑ j ∈ Finset.range m, h (c j) * (b * cos (t * (j + 1 / 2)) * J) =
        (∑ j ∈ Finset.range m, h (c j) * cos (t * (j + 1 / 2))) * (b * J) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg hb]
    gcongr
  have h5 := abs_sub_abs_le_abs_sub (cross (dens h) (wave b N) m)
    (∑ j ∈ Finset.range m, h (c j) * (b * cos (t * (j + 1 / 2)) * J))
  have h6 : b / m ^ 2 ≤ 2 * (b / N ^ 2) := by
    calc _ ≤ b / (9 / 10 * N) ^ 2 := by gcongr
      _ = 100 / 81 * (b / N ^ 2) := by ring
      _ ≤ _ := by
        have : 0 ≤ b / (N:ℝ) ^ 2 := by positivity
        linarith
  calc _ ≤ (B + 2 * L) * (b / m ^ 2) := by
        have e : (B + 2 * L) * (b / (m:ℝ) ^ 2) = L * b / m ^ 2 +
          (2 * B + L) * (b * (1 / (2 * m ^ 2))) + L / 2 * (b / m ^ 2) := by ring
        have : 0 ≤ L / 2 * (b / (m:ℝ) ^ 2) := by positivity
        rw [e]; linarith
    _ ≤ (B + 2 * L) * (2 * (b / N ^ 2)) := by gcongr
    _ ≤ _ := by
      have : 0 ≤ b / (N:ℝ) ^ 2 := by positivity
      linarith

end OracleCount.RegularSecond.Values
